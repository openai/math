module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CoefficientLattice
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.BaseChange

/-!
# Constructing an extreme form
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

open Polynomial OAI.NumberTheory.Transcendence.MumfordTate.Spec LogLattice Coefficients

variable {n : Type} [DecidableEq n] [Fintype n]

lemma lower_of_upper {U : Hall} {L : Coeff U n} (g : L.Good)
    {u : ℤ} (hu : ∀ i, L.grade i ≤ u) (i : n) : L.w - u ≤ L.grade i := by
  obtain ⟨s⟩ := (inferInstance : Nonempty U.Mark)
  let e : n → ℂ := Pi.single i 1
  have hm : (L.P s).val *ᵥ e ∈ L.flag s (L.w - u) := by
    rw [show L.w - u = L.w - (u + 1) + 1 by ring, ← star_star ((L.P s).val *ᵥ e)]
    apply ((g.anti s).2 _ _).2
    rintro _ ⟨v,hv,rfl⟩
    have : v = 0 := funext fun j => hv j ((hu j).trans_lt (by omega))
    simp [this]
  obtain ⟨v,hv,h⟩ := hm
  have := mulVec_injective_of_isUnit (L.P s).isUnit h
  subst v
  by_contra! h
  simpa [e] using hv i h

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {ι : Type} [Finite ι] {P : Plain E ι} {s : P.Strip}

lemma CoefficientLattice.extremeForm_of_column (T : CoefficientLattice s n) (g : T.V.Good) (w : T.V.w = 0)
    (u : ℤ) (h : ∀ i, T.V.grade i ≤ u) (j : n) (hj : T.V.grade j = u)
    (k : ∀ i, Deg ((T.K.S)⁻¹.val i j) (T.K.δ i)) :
    T.ExtremeForm (-u) := by
  refine ⟨fun i => ⟨?_, by simpa using h i⟩, fun p => ?_⟩
  · simpa [w] using lower_of_upper g h i
  let A := (T.K.map p.toRingHom).S
  let a := A⁻¹.val *ᵥ Pi.single j 1
  have ha : A.val *ᵥ a = Pi.single j 1 := by unfold a; rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
  refine ⟨a, fun h => ?_, fun i => ?_, fun i hi => ?_⟩
  · simpa [h] using congrFun ha j
  · unfold a
    rw [mulVec_single_one]
    exact (k i).map p.toRingHom
  · rw [ha]
    exact Pi.single_eq_of_ne (by rintro rfl; omega) _
