module

public import OAI.NumberTheory.ABC.HeightPrice.Spec
import OAI.NumberTheory.ABC.HeightPrice.Menu
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.HeightProfile
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.Obstruction
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.TensorHeight
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Envelope.Close
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Descent
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Restrict
import Mathlib.Analysis.Complex.IsIntegral

/-!
# Price input over every number field

Use the ERH construction producing both PF comparison and
archimedean obstruction over subfields of ℂ containing i.
Descend, then apply our menu result.
-/

namespace OAI.NumberTheory.ABC.HeightPrice

open NumberField
open OAI.NumberTheory.Transcendence Tensor Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis Price Price.Height

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]

private theorem arch_restrict (i : K →+* F) {H : ColdPrice F} (ha : ArchOnly H) :
    ArchOnly (H.restrict i) := by
  intro X _ L T hT hi hall
  apply ha L (T := i ∘ T) (by simpa [funext_iff] using hT)
    (fun x => (hi x).map_of_comp_eq (.id ℤ) i (Subsingleton.elim ..))
  intro n
  obtain ⟨E, Z, he, hE, hZ⟩ := hall n
  refine ⟨i ∘ E, i ∘ Z, funext fun x => ?_, fun w => hE (w.comap i), hZ⟩
  have he' := congrArg i (congrFun he x)
  simpa [tpow_apply] using he'

private theorem pf_restrict (i : K →+* F) {H : ColdPrice F} (hp : H.ProductFormulaAt (.id F)) :
    (H.restrict i).ProductFormulaAt (.id K) := by
  intro X _ L T hT hi s t ht
  obtain ⟨P, hP, h⟩ := hp.from_subfield i L hT hi s ht
  let Q (v : s) : (H.restrict i).Sample (.id K) t v := {
    av := (P v).2.av.comp i.injective
    price := (P v).2.price.restrict i (fun _ => rfl)
    av_map := hP v
    upper := by
      intro X _ M T hi'
      exact (P v).2.upper (T := i ∘ T) M hi' }
  exact ⟨Q, h⟩

open IntermediateField in
public theorem exists_price : HasPrice := by
  intro K _ _
  -- Embed, then adjoin i.
  let f : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let F := f.fieldRange
  let G := ℚ⟮Complex.I⟯
  let B := F ⊔ G
  have : FiniteDimensional ℚ F := f.equivFieldRange.toLinearEquiv.finiteDimensional
  have : FiniteDimensional ℚ G := adjoin.finiteDimensional (Complex.isIntegral_I ℚ)
  have : FiniteDimensional ℚ B := by unfold B; infer_instance
  let C := B.toSubfield
  have : NumberField C := show NumberField B from .mk
  have hI : Complex.I ∈ C :=
    (show G ≤ B from le_sup_right) (mem_adjoin_simple_self ℚ Complex.I)
  let i : K →+* C :=
    ((inclusion (show F ≤ B from le_sup_left)).comp f.equivFieldRange.toAlgHom).toRingHom
  -- Both properties for one price.
  obtain ⟨H, ha, htp⟩ := exists_of_heightObstruction heightObstruction C hI
  have hp : H.ProductFormulaAt (.id C) := Envelope.thermalize H (archOnly_height ha) htp
  exact ⟨H.restrict i, menu (arch_restrict i ha), pf_restrict i hp⟩

end OAI.NumberTheory.ABC.HeightPrice
