import OMAReductions.R_oeis_a063535_R2

-- Step oeis-a063535.R2.H1: hypothesis H1 of reduction oeis-a063535.R2
-- Credit: @camellia2026
-- H1 := {q | ∃ k, q = nth Prime k ∧ nth Prime (k+1)^2 < nth Prime k * nth Prime (k+2)} ⊆
--       {q | ∃ k, q = nth Prime k ∧ 0 < (c : ℤ) - 2*(b : ℤ) + (a : ℤ)}
--
-- AM-GM with the parity-free algebraic identity
--   a*c ≤ a*(2b - a) = b^2 - (b - a)^2 < b^2   whenever a + c ≤ 2b,
-- so b^2 < a*c forces a + c > 2b. No prime gap bound is needed in this direction.

open Nat

theorem OMA.solution : OMA.R_oeis_a063535_R2.H1 := by
  rintro q ⟨k, rfl, hk⟩
  refine ⟨k, rfl, ?_⟩
  have mono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  set a : ℕ := Nat.nth Nat.Prime k with ha
  set b : ℕ := Nat.nth Nat.Prime (k + 1) with hb
  set c : ℕ := Nat.nth Nat.Prime (k + 2) with hc
  have hab : a < b := by
    rw [ha, hb]; exact mono (Nat.lt_succ_self k)
  have hbc : b < c := by
    rw [hb, hc]; exact mono (Nat.lt_succ_self (k + 1))
  have hsq : (b : ℤ) ^ 2 < (a : ℤ) * (c : ℤ) := by
    have : b ^ 2 < a * c := hk
    exact_mod_cast this
  have ha0 : (0 : ℤ) ≤ (a : ℤ) := by positivity
  by_contra hcon
  push Not at hcon
  -- hcon : (c : ℤ) + (a : ℤ) ≤ 2 * (b : ℤ)
  have hle : (a : ℤ) * (c : ℤ) ≤ (a : ℤ) * (2 * (b : ℤ) - (a : ℤ)) := by
    apply mul_le_mul_of_nonneg_left _ ha0
    linarith
  have hgap : (1 : ℤ) ≤ (b : ℤ) - (a : ℤ) := by
    have : (a : ℤ) < (b : ℤ) := by exact_mod_cast hab
    linarith
  nlinarith [sq_nonneg ((b : ℤ) - (a : ℤ)), hsq, hle]
