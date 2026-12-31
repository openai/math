module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.MassLaws
public import OAI.NumberTheory.Langlands.URep.URep
public import OAI.NumberTheory.Langlands.URep.Class.UOpsDefs
import OAI.NumberTheory.Langlands.Curry
import OAI.NumberTheory.Langlands.ModeSpan
import OAI.NumberTheory.Langlands.UOpsOps

/-!
# Identification of flow multiplicities
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open FundamentalCurve Wave FlowRep ENNReal

namespace HilbRep

variable {G : Type*} [Group G] [TopologicalSpace G]
    (E : HilbRep G) [FiniteDimensional ℂ E] (h : E.Unitary)

/-- Unitary class of a finite-dimensional unitary Hilbert coefficient. -/
@[no_expose] def parameter : URep.Class G := E.flowRep.ucl h.flowRep

lemma parameter_toClass : (E.parameter h).toClass = E.flowRep.cl :=
  FRep.toClass_ucl _ h.flowRep

lemma parameter_iso : (E.parameter h).rep.Iso E.flowRep := FRep.ucl_iso ..

lemma parameter_dual_iso : (E.parameter h).dual.rep.Iso E.flowRep.dual := by
  apply FRep.cl_eq_iff.mp
  rw [URep.Class.rep_cl, URep.Class.toClass_dual, parameter_toClass, FRep.cl_dual]

lemma parameter_char (g : G) :
    (E.parameter h).char g = LinearMap.trace ℂ E (E.ρ g).toLinearMap :=
  congrFun (E.flowRep.char_ucl h.flowRep) g

lemma parameter_char_dual (g : G) :
    (E.parameter h).dual.char g = LinearMap.trace ℂ E (E.ρ g⁻¹).toLinearMap := by
  rw [URep.Class.char_dual]
  exact E.parameter_char ..

end HilbRep

namespace URep.Class

variable {G : Type*} [Group G] [TopologicalSpace G] (X : URep.Class G)

abbrev coefficient : HilbRep G := X.urep.toHilbRep

lemma coefficient_unitary : X.coefficient.Unitary := X.urep.unitary_toHilbRep

lemma parameter_coefficient :
    X.coefficient.parameter X.coefficient_unitary = X := by
  apply ext
  rw [HilbRep.parameter_toClass]
  exact X.rep_cl

end URep.Class

namespace Harmonic

variable {K : Type*} [Group K] [TopologicalSpace K] [MeasurableSpace K] [Wave K]
  (H : Harmonic K) [MassLaws H] (d : Fin 3) (B : OpenSubgroup K)
  (E : HilbRep (TimeGroup B)) [FiniteDimensional ℂ E] (hu : E.Unitary)

lemma lineMass (t : ℝ) : Mass ((H.flow d B E).lineSpace (weight d) t)
    (multiplicity d B (E.parameter hu).dual t) :=
  (MassLaws.formula (H := H) d B _ t).of_equiv
    (H.lineMultiplicity d B E t ≪≫ₗ pre (E.parameter_dual_iso hu).some.symm)

lemma lineDim (t : ℝ) :
    ↑((H.flow d B E).lineDim (weight d) t) = multiplicity d B (E.parameter hu).dual t :=
  (H.lineMass d B E hu t).eq_mass

lemma lineDim_one (t : ℝ) :
    ↑((H.flow 1 B E).lineDim (weight 1) t) = freqSub B (E.parameter hu).dual {t} :=
  H.lineDim 1 B E hu t

lemma lineDim_even (hd : d ≠ 1) (t : ℝ) :
    (H.flow d B E).lineDim (weight d) t = (E.parameter hu).dual.timeMult t := by
  have := H.lineDim d B E hu t
  rw [Wave.multiplicity, ite_eq_right hd] at this
  exact_mod_cast this

end Harmonic

end OAI.NumberTheory.Langlands
