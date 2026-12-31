module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.MassLaws
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Realizes
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Laws
public import OAI.NumberTheory.Langlands.URep.Class.UOpsDefs
public import OAI.NumberTheory.Langlands.Curry
import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.MassProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Add
public import OAI.NumberTheory.Langlands.UnitaryDualUnit
import OAI.NumberTheory.Langlands.UOpsOps

/-!
# Scalar multiplicities and nontriviality
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Analysis.Langlands

open Complex TimeGroup FlowRep

variable {K : Type*} [Group K] [TopologicalSpace K]

namespace HilbRep

variable (V : HilbRep (TimeGroup K))

lemma subexp_orbifold (s : ℂ) : V.subexp s = (V.timeTwist s).orbifold := by
  ext v
  unfold orbifold
  rw [mem_subexp, mem_subexp]
  apply forall_congr'
  intro z
  change _ ↔ timeExp s z.1⁻¹ • V.ρ z⁻¹ v = _
  have e : timeExp 0 z.1 = 1 := by simp [timeExp_apply]
  have ne : timeExp s z.1 ≠ 0 := by simp [timeExp_apply]
  rw [e, one_smul, show timeExp s z.1⁻¹ = (timeExp s z.1)⁻¹ by
    simp [timeExp_apply, exp_neg], inv_smul_eq_iff₀ ne]

def orbifoldHom : V.orbifold ≃ₗ[ℂ]
    (1 : FRep ℂ (TimeGroup K)).ρ.IntertwiningMap V.rep where
  toFun v := ⟨(LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight v.val, fun g => by
    apply LinearMap.ext
    intro c
    change ℂ at c
    change c • v.val = V.ρ g (c • v.val)
    rw [map_smul, V.mem_orbifold.mp v.2 g]⟩
  invFun f := ⟨f (1 : ℂ), V.mem_orbifold.mpr fun g => (f.isIntertwining _ _ g (1 : ℂ)).symm⟩
  left_inv v := Subtype.ext (one_smul ℂ _)
  right_inv f := by
    apply DFunLike.ext
    intro c
    change ℂ at c
    change c • f (1 : ℂ) = f c
    rw [← map_smul]
    exact congrArg f (mul_one c)

  map_add' v w := DFunLike.ext _ _ fun (c : ℂ) => smul_add c v.val w.val
  map_smul' z v := DFunLike.ext _ _ fun (c : ℂ) => smul_comm c z v.val

def scalarLine (t : ℝ) :
    V.flow.lineSpace 0 t ≃ₗ[ℂ]
      (1 : FRep ℂ (TimeGroup K)).ρ.IntertwiningMap (V.timeTwist (I*t)).rep :=
  V.subexpEquiv _ ≪≫ₗ
    LinearEquiv.ofEq _ _ (show V.subexp ((0 : ℝ) + I*t) = (V.timeTwist (I*t)).orbifold
      by rw [ofReal_zero, zero_add, subexp_orbifold]) ≪≫ₗ
    (V.timeTwist _).orbifoldHom

variable (B : OpenSubgroup K)

lemma orbifold_resTime (h : Function.Surjective (incl B)) :
    (V.resTime B).orbifold = V.orbifold := by
  ext v
  rw [mem_orbifold, mem_orbifold]
  symm; exact h.forall

def scalarLineSub (h : Function.Surjective (incl B)) (t : ℝ) :
    V.flow.lineSpace 0 t ≃ₗ[ℂ]
      (1 : FRep ℂ (TimeGroup B)).ρ.IntertwiningMap
        ((V.timeTwist (I*t)).resTime B).rep :=
  V.scalarLine t ≪≫ₗ (V.timeTwist _).orbifoldHom.symm ≪≫ₗ
    LinearEquiv.ofEq _ _ ((V.timeTwist _).orbifold_resTime B h).symm ≪≫ₗ
    ((V.timeTwist _).resTime B).orbifoldHom

end HilbRep

namespace FundamentalCurve.Wave

variable [MeasurableSpace K] [Wave K]

theorem scalarMass_sub (H : Harmonic K) [MassLaws H] (B : OpenSubgroup K)
    (h : Function.Surjective (incl B)) (t : ℝ) :
    Mass (H.toHilbRep.flow.lineSpace 0 t) (freqSub B 1 {t}) :=
  (MassLaws.formula (H := H) 1 B 1 t).of_equiv
    (H.toHilbRep.scalarLineSub B h t ≪≫ₗ pre URep.Class.rep_one.some.symm)

variable (V : HilbRep (TimeGroup K)) [Realizes V]

theorem scalarMass (t : ℝ) : Mass (V.flow.lineSpace 0 t) (freq (1 : UDual K) {t}) := by
  rw [← freqTime_snd, UDual.val_one, URep.Class.comp_one]
  exact (absolute_mass V 1 t).of_equiv
    (V.scalarLine t ≪≫ₗ pre URep.Class.rep_one.some.symm)

/-- An eigendirection in any realization; no character theorem needed. -/
theorem exists_eigenvector [Laws K] :
    ∃ v : V, v ≠ 0 ∧ ∀ z, ∃ c : ℂ, V.ρ z v = c • v := by
  obtain ⟨t,ht⟩ := MeasureTheory.Measure.nonempty_support (Laws.freq_ne_zero (K := K) 1)
  have h := (Laws.spectral (K := K) |>.bound 1).lower t ht
  rw [← (scalarMass V t).eq_mass] at h
  have : Nontrivial (V.flow.lineSpace 0 t) :=
    Module.nontrivial_of_finrank_pos (show 0 < Module.finrank ℂ _ by exact_mod_cast h)
  obtain ⟨v,hv⟩ := exists_ne (0 : V.flow.lineSpace 0 t)
  refine ⟨v.val.val, fun h0 => hv (Subtype.ext (Subtype.ext h0)), fun z => ⟨timeExp ((0 : ℝ) + I*t) (z⁻¹).1, ?_⟩⟩
  have he := congrArg Subtype.val (v.2 (z⁻¹).1)
  rw [V.flow_eq z⁻¹, inv_inv] at he
  exact he

end FundamentalCurve.Wave

end OAI.NumberTheory.Langlands
