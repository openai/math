module

public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberField
public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.Translation
public import OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.MarkedPrimes

/-!
# Marking primes

As in `OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.MarkedPrimes`, use a single auxiliary rational to mark
finite places where any of a finite number of tests fails. Here the
number of tests is external. Transfer a step adding one more test.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Transfer
open ManySortedModel

universe u
variable {C : Type u}

variable (N : Fam C) [∀ c, Field (N c)] [∀ c, NumberField (N c)]

/-- Existence of a rational marker for any finite family of tests,
of modest height provided all tests are of modest height. -/
def Markers (M : ManySortedModel C) [M.Basic] : Prop :=
  ∀ (H : M.R) {I : Type} [Finite I] (x : I → M.ty N), (∀ i, Modest H (M.height (x i))) →
  ∃ r : M.Q, Modest H (M.height (M.ratHom N r)) ∧
    ∀ (v : M.Place N), 0 < v.logP → ∀ i, M.logAbs (x i) v ≠ 0 →
      M.logAbs (M.ratHom N r) v = -v.logP

namespace Markers

def step : Event fun M : ManySortedModel C =>
    ∀ a b : M.ty N, ∃ r : M.Q,
      M.height (M.ratHom N r) ≤ M.ofNat (M.degree N) * (2 * (M.height a + M.height b)) ∧
      ∀ (v : M.Place N), 0 < v.logP →
        (M.logAbs a v ≠ 0 ∨ M.logAbs b v ≠ 0) →
        M.logAbs (M.ratHom N r) v = -v.logP := by
  transfer
  intro c a b
  obtain ⟨r, -, hr, hh⟩ := OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.exists_marker ![a, b]
  refine ⟨r, ?_⟩
  rw [map_natCast]
  refine ⟨by simpa [Fin.sum_univ_two] using hh, ?_⟩
  rintro (_ | v) hP h
  · change 0 < Real.log ((0 : ℕ) : ℝ) at hP
    simp at hP
  change Real.log (v.abv r) = -Real.log (v.resPrime.val : ℝ)
  rcases hr v with ⟨_, hunit⟩ | hm
  · have he (i) : Real.log (v.abv (![a, b] i)) = 0 := by
      by_cases hn : ![a, b] i = 0
      · rw [hn, map_zero, Real.log_zero]
      · rw [hunit i hn, Real.log_one]
    exact (h.elim (· (he 0)) (· (he 1))).elim
  · rw [hm, Real.log_inv]

end Markers

def markers : Event fun M : ManySortedModel C => ∀ [M.Basic] [M.NumberFieldTheory N],
    (∃ n : ℕ, M.degree N ≤ n) → Markers N M := by
  event_upwards [Markers.step N] with M hstep
  rintro _ _ ⟨n, hn⟩ H I _ x hx
  have hd : Limited (M.ofNat (M.degree N) : M.R) := by
    obtain ⟨k, hk⟩ := M.exists_natCast_of_le hn
    rw [hk, M.ofNat_natCast]
    exact Limited.natCast k

  suffices h : ∀ s : Finset I, ∃ r : M.Q, Modest H (M.height (M.ratHom N r)) ∧
      ∀ (v : M.Place N), 0 < v.logP → ∀ i ∈ s, M.logAbs (x i) v ≠ 0 →
        M.logAbs (M.ratHom N r) v = -v.logP by
    let := Fintype.ofFinite I
    simpa only [Finset.mem_univ, forall_true_left] using h Finset.univ
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, ?_, fun _ _ _ hi => (Finset.notMem_empty _ hi).elim⟩
    rw [M.ratHom_apply, M.ofRat_zero, M.height_zero]
    exact .zero
  | @insert i s _ ih =>
    obtain ⟨r, hr, hm⟩ := ih
    obtain ⟨r', hr', hm'⟩ := hstep (x i) (M.ratHom N r)
    refine ⟨r', (hd.mul_modest ((Limited.ofNat 2).mul_modest
      ((hx i).add hr))).of_le (M.height_nonneg _) hr', ?_⟩
    intro v hv j hj hj'
    apply hm' v hv
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact Or.inl hj'
    · right
      rw [hm v hv j hj hj']
      exact neg_ne_zero.mpr hv.ne'

end OAI.NumberTheory.EffectiveVojta.Transfer
