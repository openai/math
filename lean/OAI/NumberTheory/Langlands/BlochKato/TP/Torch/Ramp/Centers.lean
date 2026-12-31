module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp.Plank
import OAI.NumberTheory.Langlands.PlacesBasic

/-!
# Centers and denominator tolls
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp

open MvPolynomial MPoly Filter

variable {μ : Type} {u : Ultrafilter ℕ} {F : GField} {p q : Pin} {a : μ → ℝ}

variable {N : ℕ}

def root (j : Fin N) : K := j.val + 1

theorem root_ne (j : Fin N) : root j ≠ 0 := by
  simpa [root] using (Nat.cast_ne_zero (R:=K)).mpr (Nat.succ_ne_zero j.val)

theorem root_inj : Function.Injective (root (N:=N)) :=
  fun _ _ h => Fin.ext (Nat.cast_injective (add_right_cancel h))

theorem root_mem (F : GField) (j : Fin N) : root j ∈ F.subfield :=
  F.subfield.add_mem (F.subfield.natCast_mem _) F.subfield.one_mem

open Classical in
theorem H_eq (v : PinPoint) :
    Pin.H v = if v.rational = noon then 1 else 0 := by simp [Pin.H,noon]

theorem H_le (v : PinPoint) : Pin.H v ≤ 1 := by rw [H_eq]; split <;> simp

theorem H_nonneg (v : PinPoint) : 0 ≤ Pin.H v := Pin.H_nonneg v

theorem root_abv (v : PinPoint) (j : Fin N) :
    v.abv (root j) ≤ Real.exp (N * Pin.H v) := by
  rw [H_eq,root,← Nat.cast_succ]
  split
  · have c (k : ℕ) : v.abv k ≤ k := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.cast_succ,Nat.cast_succ]
        exact (v.abv.add_le _ _).trans (add_le_add ih (by simp))
    rw [mul_one]
    exact (c _).trans ((Nat.cast_le.mpr j.isLt).trans (by linarith [Real.add_one_le_exp (N:ℝ)]))
  · rw [mul_zero,Real.exp_zero]
    exact (finite_nonarch ‹_›).apply_natCast_le_one (by simp) (by simp)

/-- Uniform pin absorbing rational denominators from center differences. -/
structure Toll (N : ℕ) (p : Pin) : Prop where
  nonneg : 0 ≤ p
  through (F : GField) : p.Through F
  pays (v : PinPoint) (i j : Fin N) :
    v.abv (root i - root j)⁻¹ ≤ Real.exp (p v)

theorem toll_exists (N : ℕ) : ∃ p, Toll N p := by
  let z (ij : Fin N × Fin N) : ℚ := ((ij.1.val : ℚ) - ij.2.val)⁻¹
  let c (v : Place ℚ) ij := max (Real.log (v.abv (z ij))) 0
  have finite : ∀ᶠ v in cofinite, ∀ ij, c v ij = 0 := by
    rw [eventually_all]
    intro ij
    by_cases h : z ij = 0
    · simp [c,h]
    filter_upwards [Place.eventually_abv_eq_one h] with v hv
    simp [c,hv]
  let f (v : PinPoint) := ∑ ij, c v.rational ij
  have ht (F : LField) : Function.FactorsThrough f (fun v => v.place F) := by
    intro v w e
    dsimp only [f]
    dsimp only at e
    rw [← v.rational_place F, ← w.rational_place F,e]
  have hg : Pin.Good f := by
    refine ⟨?_,Eventually.of_forall ht⟩
    filter_upwards [finite] with v h w e
    unfold f
    simp [e,h]
  refine ⟨⟨f,hg⟩, ?_,fun F => ht F,?_⟩
  · intro v
    exact Finset.sum_nonneg (fun _ _ => le_max_right ..)
  intro v i j
  rw [show (root i-root j)⁻¹ = algebraMap ℚ K (z (i,j)) by simp [z, root], PinPoint.abv_rat]
  exact (Real.le_exp_log _).trans (Real.exp_le_exp.mpr
    ((le_max_left ..).trans (Finset.single_le_sum (f:=c v.rational)
      (fun _ _ => le_max_right ..) (Finset.mem_univ (i,j)))))

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp
