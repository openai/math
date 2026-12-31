module

public import OAI.NumberTheory.Langlands.BlochKato.Twist.Evaluation
public import OAI.NumberTheory.Langlands.FRep.Shapiro
public import OAI.NumberTheory.Langlands.FRep.FrobeniusMore
import OAI.NumberTheory.Langlands.FRep.InductionScalar
import OAI.NumberTheory.Langlands.FRep.OpenKer.IndOpenKer

/-!
# Harmonic twists and induction

P9, lines 162–174. See `comparison_ind`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Twist

open Langlands

open scoped TensorProduct

/-! ### The tensor identity on coefficients -/

section

variable {k G H : Type} [Field k] [Group G] [Group H]
  (X : FRep k G) (τ : FRep k H)
  {j : H →* G} [j.range.FiniteIndex] (hj : Function.Injective j)

/-- Precompose with inclusion of the identity coset. -/
def pre :
    (((τ.ind j).linHom X).comp j).Hom (τ.linHom (X.comp j)) where
  toFun (m : τ.ind j →ₗ[k] X) := m ∘ₗ (τ.indUnit hj).toLinearMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  isIntertwining' h := LinearMap.ext fun (m : τ.ind j →ₗ[k] X) => LinearMap.ext fun t => by
    change X.ρ _ (m ((τ.ind j).ρ (j h)⁻¹ _)) = X.ρ _ (m (τ.indUnit hj _))
    rw [(τ.indUnit hj).isIntertwining, FRep.ρ_comp, map_inv j]
    rfl

-- Pass "pre" through coinduction adjunction. Check dimensions and
-- injectivity. For the latter, evaluate at the inverse group element
-- to test on "indIn".
theorem coeff_bijective :
    Function.Bijective ((τ.linHom (X.comp j)).indAdj _ _ (pre X τ hj)) := by
  let u := (τ.linHom (X.comp j)).indAdj _ _ (pre X τ hj)
  have h {L : Type} [Group L] (A B : FRep k L) : (A.linHom B).dim = A.dim * B.dim :=
    Module.finrank_linearMap k k A B
  have d : ((τ.ind j).linHom X).dim = ((τ.linHom (X.comp j)).ind j).dim := by
    rw [h, τ.dim_ind hj, FRep.dim_ind _ hj, h, FRep.dim_comp, mul_assoc]
  suffices hi : Function.Injective u.toLinearMap from
    ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank d).mp hi⟩
  intro m n he
  apply τ.indIn_ext hj
  intro g t
  change (τ.linHom (X.comp j)).indAdj _ _ _ m = (τ.linHom (X.comp j)).indAdj _ _ _ n at he
  have hr := congrArg ((τ.linHom (X.comp j)).indEval j g⁻¹) he
  rw [FRep.indEval_adj, FRep.indEval_adj] at hr
  have := congrArg (fun z : τ →ₗ[k] X => X.ρ g (z t)) hr
  change τ.ind j →ₗ[k] X at m n
  change X.ρ g (X.ρ g⁻¹ (m ((τ.ind j).ρ g⁻¹⁻¹ _))) = X.ρ g (X.ρ g⁻¹ (n _)) at this
  simp only [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, inv_inv,
    map_one, Module.End.one_apply] at this
  exact this

def coeff :
    ((τ.ind j).linHom X).Equiv ((τ.linHom (X.comp j)).ind j) :=
  Representation.IntertwiningMap.ofBijective _ (coeff_bijective X τ hj)

lemma counit_coeff (m) :
    (τ.linHom (X.comp j)).indCounit j (coeff X τ hj m) = pre X τ hj m := by
  change (τ.linHom _).indEval j 1 ((τ.linHom _).indAdj _ _ _ m) = _
  rw [FRep.indEval_adj, map_one]
  rfl

end

/-! ### Shapiro and tower evaluation -/

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
  (i : ClosureHom F K)

lemma inj : Function.Injective i.galMap.toMonoidHom :=
  (i.isOpenEmbedding_galMap i.finite).injective

variable {p : ℕ} [Fact p.Prime]
  (X : FRep (QpBar p) (AbsGal F)) (τ : FRep (QpBar p) (AbsGal K))

lemma openKer_ind {τ : FRep (QpBar p) (AbsGal K)} (hτ : τ.OpenKer) :
    (τ.galInd i).OpenKer :=
  hτ.ind _ (i.isOpenEmbedding_galMap i.finite).isOpenMap

section

variable [PeriodRings]

/-- Shapiro via the coefficient identity. -/
def shap :
    ↥(((τ.galInd i).linHom X).selmer ∅) ≃ₗ[QpBar p]
      (τ.linHom (X.galRes i)).selmer (FinPlace.above i.base ∅) :=
  (FRep.selmer_functorial ∅).congr (coeff X τ (inj i)) ≪≫ₗ
    (τ.linHom (X.galRes i)).selmerShapiro p ∅ i

lemma shap_apply (c) :
    (shap i X τ c).val =
      (pre X τ (inj i)).pushH1 (((τ.galInd i).linHom X).galResH1 i c) := by
  rw [shap, LinearEquiv.trans_apply, FRep.selmerShapiro_apply, FRep.H1Functorial.congr_val]
  induction c.val using FRep.H1.inductionOn with
  | mk z =>
    apply congrArg (τ.linHom (X.galRes i)).mkH1
    ext g
    exact counit_coeff X τ (inj i) (z (i.galMap g))

variable {τ} (hτ : τ.OpenKer)

lemma evalOver_res (c t) :
    X.selmerTower_res p ∅ i (X.selmerEvalOver p ∅ i hτ c t) =
      (X.galRes i).selmerEvalEquiv p _ hτ c t :=
  (X.selmerTower_res p ∅ i).apply_symm_apply _

-- Compatibility with descent. Use that both sides are given
-- by restriction and evaluation on cochains.
lemma eval_shap (c t) :
    X.selmerEvalOver p ∅ i hτ (shap i X τ c) t =
      X.selmerEvalEquiv p ∅ (openKer_ind i hτ) c (τ.indUnit (inj i) t) := by
  apply (show Function.Injective (X.selmerTower_res p ∅ i) from
    (X.selmerTower_res p ∅ i).injective)
  rw [evalOver_res]
  apply Subtype.ext
  rw [FRep.selmerTower_res_apply, FRep.selmerEvalEquiv_apply, FRep.selmerEvalEquiv_apply,
    shap_apply]
  induction c.val using FRep.H1.inductionOn
  rfl

end

/-! ### Induction of the harmonic twist -/

variable [alg : Algebra (QpBar p) ℂ]

theorem exists_scalar :
    ∃ f : ((τ.galInd i).baseChange ℂ).Equiv ((τ.baseChange ℂ).galInd i), ∀ t g,
      (τ.baseChange ℂ).indEval _ g (f ((1 : ℂ) ⊗ₜ[QpBar p] t)) =
        (1 : ℂ) ⊗ₜ[QpBar p] τ.indEval _ g t := by
  let ι := algebraMap (QpBar p) ℂ
  rw [← show ι.toAlgebra = alg from Algebra.algebra_ext _ _ (fun _ => rfl)]
  exact ⟨τ.mapIndEquiv ι (inj i), τ.indEval_toMap ι (inj i)⟩

def scalar : ((τ.galInd i).baseChange ℂ).Equiv ((τ.baseChange ℂ).galInd i) :=
  (exists_scalar i τ).choose

lemma scalar_tmul (t g) :
    (τ.baseChange ℂ).indEval _ g (scalar i τ ((1 : ℂ) ⊗ₜ[QpBar p] t)) =
      (1 : ℂ) ⊗ₜ[QpBar p] τ.indEval _ g t :=
  (exists_scalar i τ).choose_spec ..

lemma scalar_unit (t) :
    scalar i τ ((1 : ℂ) ⊗ₜ[QpBar p] τ.indUnit (inj i) t) =
      (τ.baseChange ℂ).indUnit (inj i) ((1 : ℂ) ⊗ₜ[QpBar p] t) := by
  apply FRep.ind_ext
  intro g
  rw [scalar_tmul]
  by_cases h : g ∈ i.range
  · obtain ⟨a, rfl⟩ := h
    rw [FRep.indEval_unit_apply, FRep.indEval_unit_apply, FRep.ρ_baseChange_tmul]
  · rw [FRep.indEval_unit_of_notMem _ _ h, FRep.indEval_unit_of_notMem _ _ h,
      TensorProduct.tmul_zero]

variable {Z H : Type*} [Group Z] [AddCommGroup H] [Module ℂ H]
  (π : Z →* AbsGal F) (hπ : Function.Surjective π)
  (σ : Representation ℂ Z H) (R : FRep ℂ Z)
  {τ} (hτ : τ.OpenKer)

/-- Frobenius reciprocity. Pull back along stationary evaluation
on both sides to use ordinary reciprocity "indHomEquiv" into
the stationary tower (translate between cosets). -/
def frob :
    (R.ρ.tprod (((τ.galInd i).baseChange ℂ).ρ.along π)).IntertwiningMap σ ≃ₗ[ℂ]
      ((R.ρ.along (level π i).subtype).tprod
        ((τ.baseChange ℂ).ρ.along (proj π i))).IntertwiningMap
        (σ.along (level π i).subtype) :=
  (R.ρ.stationaryHom σ π hπ ((openKer_ind i hτ).smooth.extendScalars ℂ)).symm ≪≫ₗ
    (R.ρ.stationary σ π hπ).homFromCongr (scalar i τ) ≪≫ₗ
    (τ.baseChange ℂ).indHomEquiv (R.ρ.stationary σ π hπ) (inj i) ≪≫ₗ
    stationaryOver π hπ i σ (τ.baseChange ℂ) R (hτ.smooth.extendScalars ℂ)

lemma frob_tmul (f v t) :
    frob i π hπ σ R hτ f (v ⊗ₜ[ℂ] t) =
      f (v ⊗ₜ[ℂ] (scalar i τ).symm ((τ.baseChange ℂ).indUnit (inj i) t)) :=
  DFunLike.congr_fun
    ((R.ρ.stationaryHom σ π hπ ((openKer_ind i hτ).smooth.extendScalars ℂ)).apply_symm_apply f)
    (v ⊗ₜ[ℂ] (scalar i τ).symm ((τ.baseChange ℂ).indUnit (inj i) t))

private lemma tensor_ext {U : Type*} [AddCommGroup U] [Module (QpBar p) U]
    {f g : ℂ ⊗[QpBar p] U →ₗ[ℂ] H}
    (h : ∀ u, f (1 ⊗ₜ[QpBar p] u) = g (1 ⊗ₜ[QpBar p] u)) : f = g := by
  ext x
  induction x with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul a u =>
    rw [← mul_one a, ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul, map_smul, h]

variable {π hπ σ X R} [PeriodRings]
  (e : ((X.selmerTower p ∅).extendScalars ℂ).Equiv (R.ρ.stationary σ π hπ))

/-- Compatibility with induction. -/
theorem comparison_ind :
    comparison e (openKer_ind i hτ) ≪≫ₗ frob i π hπ σ R hτ =
      (shap i X τ).baseChange _ _ _ _ ≪≫ₗ comparisonOver e i hτ := by
  apply LinearEquiv.toLinearMap_injective
  apply tensor_ext
  intro c
  apply Representation.IntertwiningMap.ext
  apply TensorProduct.ext
  apply LinearMap.ext
  intro v
  apply tensor_ext
  intro t
  change frob i π hπ σ R hτ (comparison e (openKer_ind i hτ) (1 ⊗ₜ[QpBar p] c))
    (v ⊗ₜ[ℂ] (1 ⊗ₜ[QpBar p] t)) =
    comparisonOver e i hτ (1 ⊗ₜ[QpBar p] shap i X τ c)
      (v ⊗ₜ[ℂ] (1 ⊗ₜ[QpBar p] t))
  rw [frob_tmul, ← scalar_unit, Representation.Equiv.symm_apply_apply,
    comparison_tmul, comparisonOver_tmul, eval_shap]

end OAI.NumberTheory.Langlands.BlochKato.Twist
