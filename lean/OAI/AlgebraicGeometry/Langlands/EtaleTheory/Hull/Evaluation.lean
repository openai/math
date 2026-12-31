module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Compare
public import OAI.NumberTheory.Langlands.DeRhamPeriodDimensions

/-!
# Evaluation of period tensors

For étale representations we extend coefficients from Qp to QpBar
before taking periods, for consistency with geometric-representation
and local WD definitions. Compare these tensors with ordinary
`BdR ⊗ V`: inclusion from those, evaluation (semilinear for a chosen
coefficient embedding) to those.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Hull

open NumberTheory.Langlands

open TensorProduct

set_option autoImplicit false

variable [PeriodRings] (p : ℕ) [Fact p.Prime]
    (V : Type) [AddCommGroup V] [Module ℚ_[p] V]

abbrev Board := PT ℚ_[p] (QpBar p) (QpBar p ⊗[ℚ_[p]] V) (BdR p)

variable {p}

def shorten :
    Board p V ≃ₗ[QpBar p] ((QpBar p ⊗[ℚ_[p]] BdR p) ⊗[ℚ_[p]] V) :=
  AlgebraTensorModule.cancelBaseChange ..

def put : Hull p V →ₗ[ℚ_[p]] Board p V :=
  ((shorten V).symm.restrictScalars ℚ_[p]).toLinearMap ∘ₗ
    (mk ℚ_[p] (QpBar p) (BdR p) 1).rTensor _

def raw (σ : Gp p) : Board p V →ₗ[ℚ_[p]] Hull p V :=
  (barEval (BdR p) σ).toLinearMap.rTensor V ∘ₗ
    ((shorten V).restrictScalars ℚ_[p]).toLinearMap

lemma put_tmul (b : BdR p) (x : V) :
    put V (b ⊗ₜ[ℚ_[p]] x) = PT.tmul _ _ (1 ⊗ₜ[ℚ_[p]] x) b := rfl

def read (σ : Gp p) : Board p V →ₛₗ[σ.toRingHom] Hull p V where
  toFun := raw V σ
  map_add' := map_add _
  map_smul' c z := by
    change LinearMap.rTensor V _ (shorten V (c • z)) =
      σ c • LinearMap.rTensor V _ (shorten V z)
    rw [map_smul]
    induction shorten V z with
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]
    | tmul a x =>
      rw [smul_tmul', LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, smul_tmul']
      exact congrArg (· ⊗ₜ[ℚ_[p]] x) ((barEval_smul σ c a).trans (Algebra.smul_def ..).symm)

lemma read_put (σ : Gp p) (z : Hull p V) : read V σ (put V z) = z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b x =>
    change LinearMap.rTensor V _ (shorten V ((shorten V).symm (_ ⊗ₜ[ℚ_[p]] x))) = _
    rw [LinearEquiv.apply_symm_apply, LinearMap.rTensor_tmul]
    simp

lemma span_put :
    Submodule.span (QpBar p) (Set.range (put V (p := p))) = ⊤ := by
  let S := Submodule.span (QpBar p) (Set.range (put V (p := p)))
  apply top_unique
  rintro z -
  induction z using PT.induction_on with
  | zero => exact S.zero_mem
  | add _ _ hx hy => exact S.add_mem hx hy
  | tmul v b =>
    induction v with
    | add _ _ hx hy =>
      rw [map_add, LinearMap.add_apply]
      exact S.add_mem hx hy
    | tmul c x =>
      rw [← mul_one c, ← smul_eq_mul, ← smul_tmul', map_smul, LinearMap.smul_apply]
      exact S.smul_mem _ (Submodule.subset_span ⟨_,put_tmul ..⟩)

@[elab_as_elim] lemma induct {P : Board p V → Prop} (z)
    (base : ∀ x, P (put V x))
    (add : ∀ x y, P x → P y → P (x+y))
    (smul : ∀ (c : QpBar p) x, P x → P (c • x)) : P z := by
  induction show z ∈ _ from (span_put V).ge Submodule.mem_top using Submodule.span_induction with
  | zero => simpa using base 0
  | mem x hx => obtain ⟨x,rfl⟩ := hx; apply base
  | add _ _ _ _ hx hy => exact add _ _ hx hy
  | smul _ _ _ hx => exact smul _ _ hx

lemma put_smul (c : BdR p) (x : Hull p V) :
    put V (c • x) = PT.rmul _ _ _ c (put V x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,smul_add,hx,hy]
  | tmul b v => rw [smul_tmul',put_tmul,put_tmul,PT.rmul_tmul,smul_eq_mul]

lemma read_rmul (σ : Gp p) (c : BdR p) (x : Board p V) :
    read V σ (PT.rmul _ _ _ c x) = c • read V σ x := by
  induction x using induct V with
  | base x => rw [← put_smul, read_put, read_put]
  | add x y hx hy => simp only [map_add,smul_add,hx,hy]
  | smul u x hx => rw [map_smul,map_smulₛₗ,hx,map_smulₛₗ,smul_comm]

lemma put_map (u : Module.End ℚ_[p] V) (c : Module.End ℚ_[p] (BdR p)) (x : Hull p V) :
    PT.map (u.baseChange (QpBar p)) c (put V x) =
      put V (TensorProduct.map c u x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul _ _ => rfl

lemma read_map (σ : Gp p) (u : Module.End ℚ_[p] V) (x : Board p V) :
    read V σ (PT.map (u.baseChange (QpBar p)) LinearMap.id x) =
      u.baseChange (BdR p) (read V σ x) := by
  induction x using induct V with
  | base x =>
    rw [put_map,read_put,read_put]
    rfl
  | add x y hx hy => simp only [map_add,hx,hy]
  | smul c x hx =>
    rw [map_smul, map_smulₛₗ, hx, map_smulₛₗ, LinearMap.map_smul_of_tower]

lemma put_mem [PeriodRingModel] {x : Hull p V} {a} (hx : x ∈ fil p V a) :
    put V x ∈ PT.fil _ _ _ a := by
  induction hx using Submodule.span_induction with
  | zero => simp
  | mem x hx =>
    obtain ⟨_,hb,_,rfl⟩ := hx
    exact PT.tmul_mem_fil _ hb
  | add _ _ _ _ hx hy =>
    rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [← algebraMap_smul (BdR p) c, put_smul]
    simpa only [zero_add] using PT.rmul_mem_fil (BdR.bar_mem_fil c) hx

set_option backward.isDefEq.respectTransparency.types false in
lemma read_mem (σ : Gp p) {x : Board p V} {a} (hx : x ∈ PT.fil _ _ _ a) :
    read V σ x ∈ fil p V a := by
  refine PT.fil_induction ?_ ?_ ?_ x hx
  · simp
  · intro v b hb
    induction v with
    | add _ _ h k =>
      rw [map_add, LinearMap.add_apply, map_add]
      exact Submodule.add_mem _ h k
    | tmul c v =>
      rw [← mul_one c, ← smul_eq_mul, ← smul_tmul', map_smul, LinearMap.smul_apply,
        map_smulₛₗ, ← put_tmul, read_put]
      exact Submodule.smul_mem _ _ (tmul_mem hb v)
  · intro x _ y _ h k
    rw [map_add]
    exact Submodule.add_mem _ h k

/-- At a chosen coefficient evaluation, only one of the fibre
projections contributes. -/
lemma read_project {G : Type} [Group G] {i : G →* Gp p}
    [FiniteDimensional ℚ_[p] (fixedBase i)]
    (σ : Gp p) (τ : fixedBase i →ₐ[ℚ_[p]] QpBar p)
    (h : ∀ c, σ (τ c) = (c : QpBar p)) (x : Board p V) :
    read V σ (PT.project (BdR.base i) τ x) = read V σ x := by
  nth_rw 2 [← PT.sum_project (BdR.base i) x]
  rw [map_sum, Finset.sum_eq_single_of_mem τ (Finset.mem_univ _)]
  intro υ _ ne
  by_contra hy
  apply ne
  refine AlgHom.ext fun c => σ.injective ?_
  have r := congrArg (read V σ) (PT.project_mem (BdR.base i) υ x c)
  rw [read_rmul,map_smulₛₗ] at r
  rw [h]
  refine smul_left_injective (QpBar p) hy ?_
  dsimp only
  rw [← algebraMap_smul (BdR p) (c : QpBar p)]
  exact r.symm

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Hull
