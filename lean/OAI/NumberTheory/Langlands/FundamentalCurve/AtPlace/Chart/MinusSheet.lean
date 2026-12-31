module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace.Chart.MinusMarginal
public import OAI.ArithmeticGeometry.Langlands.ArchKernel.Sheets
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Rotation symmetry pins the negative sheet
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve.AtPlace

open _root_.NumberField _root_.MeasureTheory GlobalLanglandsGroup Set Function _root_.Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [HasPicard K] [Singles K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  {v : InfinitePlace F} {P : Prolong K ι v}

open TimeGroup ArithmeticGeometry.Langlands.ArchKernel LocalWeil
open scoped ENNReal

namespace Chart

open MeasureTheory.Langlands Langlands

variable (X : Chart P)

lemma polar_star (z : TimeGroup Circle) : star (polar z) = polar (z.1,z.2⁻¹) := by
  apply Units.ext
  change (starRingEnd ℂ) _ = _
  rw [polar_coe,polar_coe,map_mul, Complex.conj_ofReal, ← Circle.coe_inv_eq_conj]

private lemma rotate (rv : absDegree v.Comp = 1) (u : Circle) :
    ∃ k, ∀ z, X.neg ((1,u)*z) = k * X.neg z * k⁻¹ := by
  let t := Circle.exp (Complex.arg u / 2)
  have e : t * t = u := by
    rw [show t = _ from rfl, ← Circle.exp_add,add_halves,Circle.exp_arg]
  let a : TimeGroup Circle := (1,t)
  have ha : ((1,u) : TimeGroup Circle) = a*a := Prod.ext (one_mul _).symm e.symm
  have ja : j v.Comp * sheet _ a⁻¹ = sheet _ a * j v.Comp := by
    rw [sheet_apply,j_mul_ofComplex rv,polar_star,
        show ((a⁻¹).1,(a⁻¹).2⁻¹) = a from Prod.ext inv_one (inv_inv _)]
    rfl
  refine ⟨X.ρ (sheet _ a),fun z => ?_⟩
  rw [ha,neg,neg, ← map_inv, ← map_mul, ← map_mul, sheetJ,sheetJ, ← map_inv]
  congr 1
  rw [mul_assoc _ _ (sheet _ a⁻¹), mul_assoc _ (j _),ja,
    ← mul_assoc (sheet _ z), ← mul_assoc (sheet _ a),
    ← map_mul,← map_mul,mul_comm z a,mul_assoc]

private lemma determined (μ : Measure (TimeGroup Circle)) [SFinite μ]
    (rot : ∀ u, μ.map ((1,u)*·) = μ) :
    μ = (μ.map Prod.fst).prod (haarProb Circle) := by
  ext s hs
  let m := haarProb Circle
  let R := (fun a : Circle × TimeGroup Circle => (1,a.1)*a.2) ⁻¹' s
  have mr : MeasurableSet R := hs.preimage (by fun_prop)
  have h1 : (m.prod μ) R = μ s := by
    rw [Measure.prod_apply mr]
    refine (lintegral_congr (g := fun _ => μ s) (fun u => ?_)).trans (by simp [m])
    exact (Measure.map_apply (measurable_const_mul (1,u)) hs).symm.trans
      (congrArg (fun ν : Measure _ => ν s) (rot u))
  have hm : Measurable (fun t => m (Prod.mk t ⁻¹' s)) :=
    measurable_measure_prodMk_left hs
  rw [← h1,Measure.prod_apply_symm mr,Measure.prod_apply hs,
      lintegral_map hm measurable_fst]
  refine lintegral_congr fun z => ?_
  have e := measure_preimage_mul m z.2 (Prod.mk z.1 ⁻¹' s)
  refine Eq.trans ?_ e
  congr 1
  ext u
  change (1,u) * z ∈ s ↔ (z.1,z.2*u) ∈ s
  rw [show (1,u) * z = (z.1,z.2*u) from Prod.ext (one_mul _) (mul_comm _ _)]

variable [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

private lemma rot (rv : absDegree v.Comp = 1) (u : Circle) :
    ((symmWave P).comap X.neg).map ((1,u)*·) = (symmWave P).comap X.neg := by
  obtain ⟨k,h⟩ := X.rotate rv u
  let f := fun x => k*x*k⁻¹
  ext s hs
  let a : TimeGroup Circle := (1,u)
  have e : X.neg '' ((a * ·) ⁻¹' s) = f ⁻¹' (X.neg '' s) := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨_,hz,h z⟩
    · rintro ⟨z,hz,he⟩
      obtain ⟨w,rfl⟩ := (Group.mulLeft_bijective a).surjective z
      refine ⟨w,hz,?_⟩
      exact mul_left_cancel (mul_right_cancel ((h w).symm.trans he))
  rw [Measure.map_apply (measurable_const_mul _) hs, X.neg_emb.comap_apply,X.neg_emb.comap_apply,
      e, ← Measure.map_apply (show Measurable f from by unfold f; fun_prop)
        (X.neg_emb.measurableSet_image' hs), show _ = symmWave P from conj_symmWave P k]

lemma negative [SingledKernel K] (rv : absDegree v.Comp = 1) :
    (symmWave P).restrict (range X.neg) = (2:ℝ≥0∞)⁻¹ • minus.map X.neg := by
  have : SigmaFinite ((symmWave P).comap X.neg) :=
    SigmaFinite.of_map _ X.neg_emb.measurable.aemeasurable
    (by rw [X.neg_emb.map_comap]; infer_instance)
  rw [← X.neg_emb.map_comap, ← Measure.map_smul _ X.neg_emb.measurable.aemeasurable]
  congr 1
  rw [determined _ (X.rot rv), X.minus_marginal rv]
  refine (determined _ (fun u => ?_)).symm
  rw [Measure.map_smul _ (by fun_prop)]
  congr 1
  exact (preserving_minus (measurePreserving_mul_left _ _) (fun z => by simp)).map_eq

end Chart

end OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace
