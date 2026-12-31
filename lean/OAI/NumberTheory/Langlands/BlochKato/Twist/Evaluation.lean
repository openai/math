module

public import OAI.NumberTheory.Langlands.FRep.Artin
public import OAI.NumberTheory.Langlands.Representation.Stationary
public import OAI.NumberTheory.Langlands.BaseExtend

/-!
# Harmonic twists via evaluation over any finite extension

P9, lines 146–158. `comparison` over F,
`comparisonOver` over K. Both maps are induced by the
*same* equivalence e of towers. Compatibility with induction
is proved separately.

Use as for `levelComparison`: take the algebra structure
coming from ι. `τ` here is ℓ-adic (we use its complex
form by scalar extension). We write the twisted Selmer
coefficient as Hom(τ, X).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Twist

open Langlands

open scoped TensorProduct

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
  {Z H : Type*} [Group Z] [AddCommGroup H] [Module ℂ H]

section Push

variable (π : Z →* AbsGal F) (hπ : Function.Surjective π)
  (i : ClosureHom F K)

/-- Z_K. -/
abbrev level : Subgroup Z := i.range.comap π

/-- The induced projection Z_K → G_K. -/
def proj : level π i →* AbsGal K :=
  let e := MonoidHom.ofInjective (f := i.galMap.toMonoidHom)
    (i.isOpenEmbedding_galMap i.finite).injective
  e.symm.toMonoidHom.comp ((π.comp (level π i).subtype).codRestrict i.range fun z => z.prop)

lemma proj_spec (z) : i.galMap (proj π i z) = π z.val :=
  let e := MonoidHom.ofInjective (f := i.galMap.toMonoidHom)
    (i.isOpenEmbedding_galMap i.finite).injective
  congrArg Subtype.val (e.apply_symm_apply ⟨π z.val, z.prop⟩)

include hπ in
lemma proj_surjective : Function.Surjective (proj π i) := by
  intro g
  obtain ⟨z, hz⟩ := hπ (i.galMap g)
  refine ⟨⟨z, g, hz.symm⟩, (i.isOpenEmbedding_galMap i.finite).injective ?_⟩
  rw [proj_spec]
  exact hz

variable (ρ : Representation ℂ Z H) (τ : FRep ℂ (AbsGal K))

/-- Adjunction along π, on restriction to K. -/
def pushOver :
    τ.ρ.IntertwiningMap ((ρ.pushFixed π hπ).along i.galMap.toMonoidHom) ≃ₗ[ℂ]
      (τ.ρ.along (proj π i)).IntertwiningMap (ρ.along (level π i).subtype) where
  toFun f :=
    ⟨(ρ.fixed π.ker).subtype ∘ₗ f.toLinearMap, fun z => LinearMap.ext fun t => by
      change (f (τ.ρ (proj π i z) t)).val = _
      rw [f.isIntertwining]
      change (ρ.pushFixed π hπ (i.galMap _) _).val = _
      rw [proj_spec, Representation.pushFixed_apply]
      rfl⟩
  invFun f :=
    have hf (z) (t) : f (τ.ρ (proj π i z) t) = ρ z.val (f t) := f.isIntertwining _ _ _ _
    ⟨f.toLinearMap.codRestrict _ (fun t => (ρ.mem_fixed ..).mpr fun z hz => by
        let w : level π i := ⟨z, 1, (map_one i.galMap).trans (show π z = 1 from hz).symm⟩
        have eg : proj π i w = 1 := (i.isOpenEmbedding_galMap i.finite).injective (by
          rw [proj_spec, map_one]
          exact hz)
        change ρ w.val (f t) = f t
        rw [← hf, eg, map_one]
        rfl),
      fun g => LinearMap.ext fun t => Subtype.ext (by
        obtain ⟨z, rfl⟩ := proj_surjective π hπ i g
        change f (τ.ρ (proj π i z) t) = (ρ.pushFixed π hπ (i.galMap _) _).val
        rw [proj_spec, Representation.pushFixed_apply]
        exact hf z t)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

variable (R : FRep ℂ Z)

/-- Evaluation, over K. -/
def stationaryOver (hτ : τ.ρ.Smooth) :
    τ.ρ.IntertwiningMap ((R.ρ.stationary ρ π hπ).along i.galMap.toMonoidHom) ≃ₗ[ℂ]
      ((R.ρ.along (level π i).subtype).tprod (τ.ρ.along (proj π i))).IntertwiningMap
        (ρ.along (level π i).subtype) :=
  ((R.ρ.linHom ρ).pushFixed π hπ).smoothPartHom i.galMap.toMonoidHom
      (i.isOpenEmbedding_galMap i.finite).isOpenMap hτ ≪≫ₗ
  pushOver π hπ i (R.ρ.linHom ρ) τ ≪≫ₗ
  (R.ρ.along (level π i).subtype).twistEval (ρ.along (level π i).subtype) _

lemma stationaryOver_tmul (hτ : τ.ρ.Smooth) (f v t) :
    stationaryOver π hπ i ρ τ R hτ f (v ⊗ₜ[ℂ] t) =
      R.ρ.stationaryInc ρ π hπ (f t) v := rfl

end Push

variable [PeriodRings] {p : ℕ} [Fact p.Prime]
  [Algebra (QpBar p) ℂ]
  {π : Z →* AbsGal F} {hπ : Function.Surjective π}
  {σ : Representation ℂ Z H}
  {X : FRep (QpBar p) (AbsGal F)} {R : FRep ℂ Z}
  (e : ((X.selmerTower p ∅).extendScalars ℂ).Equiv (R.ρ.stationary σ π hπ))
  (i : ClosureHom F K)

omit [PeriodRings] in
private lemma lifted {G V : Type*} [Group G] (τ : FRep (QpBar p) G)
    [AddCommGroup V] [Module (QpBar p) V] (ρ : Representation (QpBar p) G V)
    (a : ℂ) (f : τ.ρ.IntertwiningMap ρ) (t) :
    τ.ρ.extendIntertwining ℂ ρ (a ⊗ₜ[QpBar p] f) (1 ⊗ₜ[QpBar p] t) =
      a ⊗ₜ[QpBar p] f t := by
  change (τ.ρ.extendIntertwining ℂ ρ _).toLinearMap _ = _
  rw [Representation.extendIntertwining_tmul, LinearMap.smul_apply]
  change a • (1 ⊗ₜ[QpBar p] f t) = _
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

section
variable {τ : FRep (QpBar p) (AbsGal F)} (hτ : τ.OpenKer)

/-- Harmonic twist over the base. -/
def comparison :
    ℂ ⊗[QpBar p] (τ.linHom X).selmer ∅ ≃ₗ[ℂ]
      (R.ρ.tprod ((τ.baseChange ℂ).ρ.along π)).IntertwiningMap σ :=
  (X.selmerEvalEquiv p ∅ hτ).baseChange _ _ _ _ ≪≫ₗ
    τ.ρ.extendIntertwining ℂ (X.selmerTower p ∅) ≪≫ₗ
    (τ.baseChange ℂ).ρ.homIntoCongr e ≪≫ₗ
    R.ρ.stationaryHom σ π hπ (hτ.smooth.extendScalars ℂ)

lemma comparison_tmul (a c v t) :
    comparison e hτ (a ⊗ₜ[QpBar p] c) (v ⊗ₜ[ℂ] ((1 : ℂ) ⊗ₜ[QpBar p] t)) =
      R.ρ.stationaryInc σ π hπ (e (a ⊗ₜ[QpBar p] X.selmerEvalEquiv p ∅ hτ c t)) v := by
  rw [← lifted]
  rfl

end

variable {τ : FRep (QpBar p) (AbsGal K)} (hτ : τ.OpenKer)

/-- Harmonic twist over K. -/
def comparisonOver :
    ℂ ⊗[QpBar p] (τ.linHom (X.galRes i)).selmer (FinPlace.above i.base ∅) ≃ₗ[ℂ]
      ((R.ρ.along (level π i).subtype).tprod
        ((τ.baseChange ℂ).ρ.along (proj π i))).IntertwiningMap
        (σ.along (level π i).subtype) :=
  let d : (((X.selmerTower p ∅).along i.galMap.toMonoidHom).extendScalars ℂ).Equiv
      ((R.ρ.stationary σ π hπ).along i.galMap.toMonoidHom) :=
    .mk e.toLinearEquiv (fun g => e.isIntertwining' (i.galMap g))
  (X.selmerEvalOver p ∅ i hτ).baseChange _ _ _ _ ≪≫ₗ
    τ.ρ.extendIntertwining ℂ ((X.selmerTower p ∅).along i.galMap.toMonoidHom) ≪≫ₗ
    (τ.baseChange ℂ).ρ.homIntoCongr d ≪≫ₗ
    stationaryOver π hπ i σ (τ.baseChange ℂ) R (hτ.smooth.extendScalars ℂ)

lemma comparisonOver_tmul (a c v t) :
    comparisonOver e i hτ (a ⊗ₜ[QpBar p] c) (v ⊗ₜ[ℂ] ((1 : ℂ) ⊗ₜ[QpBar p] t)) =
      R.ρ.stationaryInc σ π hπ (e (a ⊗ₜ[QpBar p] X.selmerEvalOver p ∅ i hτ c t)) v := by
  rw [← lifted]
  rfl

end OAI.NumberTheory.Langlands.BlochKato.Twist
