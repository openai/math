module

public import OAI.NumberTheory.Langlands.HilbRep.HInd
public import OAI.NumberTheory.Langlands.HilbRep.HarmonicTransfer

/-!
# Induction and flow

Paper 02 fc:flow:induction. Evaluation identifies induced invariants: it is
isometric for the mean inner product, and surjective by transfer from a delta vector.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HilbRep.IndModel

open Function TimeGroup _root_.TensorProduct
open scoped InnerProductSpace

variable {K : Type*} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K]
    {A B : OpenSubgroup K} (V : HilbRep (TimeGroup A)) {h : B ≤ A}
    {E : HilbRep (TimeGroup B)} [FiniteDimensional ℂ E]
    {J : HilbRep (TimeGroup A)} [FiniteDimensional ℂ J]
    (D : IndModel E (subincl h).toMonoidHom J)

def eval (g : TimeGroup A) : V ⊗[ℂ] J →ₗ[ℂ] V ⊗[ℂ] E :=
  TensorProduct.map LinearMap.id (D.ev g)

lemma eval_tmul (g x y) :
    D.eval V g (x ⊗ₜ y) = x ⊗ₜ D.ev g y :=
  map_tmul ..

private theorem eval_one_sc (z : TimeGroup B) (u : V ⊗[ℂ] J) :
    D.eval V 1 ((V.tensorFin J).ρ (subincl h z) u) =
      ((V.fieldRes h).tensorFin E).ρ z (D.eval V 1 u) := by
  induction u with
  | add _ _ h h' => rw [map_add, map_add, map_add, map_add, h, h']
  | tmul x y =>
    rw [tensorFin_tmul, eval_tmul, eval_tmul, tensorFin_tmul,
      ev_ρ, one_mul, ← ev_mul, mul_one]
    rfl

def flowEval :
    (V.tensorFin J).flow →ₗ[ℂ] ((V.fieldRes h).tensorFin E).flow where
  toFun x := ⟨D.eval V 1 x.val, fun k => by
    rw [← eval_one_sc]
    exact congrArg (D.eval V 1) (x.prop (openIncl h k))⟩
  map_add' x y := Subtype.ext (map_add (D.eval V 1) x.val y.val)
  map_smul' a x := Subtype.ext (map_smul (D.eval V 1) a x.val)

lemma flowEval_sc (t) :
    Semiconj (D.flowEval V) ((V.tensorFin J).flow.ρ t)
      (((V.fieldRes h).tensorFin E).flow.ρ t) :=
  fun x => Subtype.ext (D.eval_one_sc V (t⁻¹,1) x.val)

section Inverse

private def push : V ⊗[ℂ] E →ₗ[ℂ] V ⊗[ℂ] J :=
  TensorProduct.map LinearMap.id (D.delta (openEmbedding_subincl h).injective)

private theorem push_sc (z : TimeGroup B) (u : V ⊗[ℂ] E) :
    D.push V (((V.fieldRes h).tensorFin E).ρ z u) =
      (V.tensorFin J).ρ (subincl h z) (D.push V u) := by
  induction u with
  | add _ _ h h' => rw [map_add, map_add, map_add, map_add, h, h']
  | tmul x y =>
    unfold push
    rw [tensorFin_tmul, map_tmul, map_tmul, tensorFin_tmul, delta_ρ]
    rfl

set_option backward.isDefEq.respectTransparency.types false in
private theorem pull_push (u : V ⊗[ℂ] E) :
    D.eval V 1 (D.push V u) = u := by
  induction u with
  | add _ _ h h' => rw [map_add, map_add, h, h']
  | tmul x y => simp [push, eval_tmul, ev_delta_one]

private theorem pull_push_k (u : V ⊗[ℂ] E) {k : A} (hk : k ∉ relGroup h) :
    D.eval V 1 ((V.tensorFin J).ρ (1,k) (D.push V u)) = 0 := by
  have hn : (1,k) ∉ (subincl h).toMonoidHom.range :=
    fun ⟨g,hg⟩ => hk ⟨g.2, congrArg Prod.snd hg⟩
  induction u with
  | add _ _ h h' => rw [map_add, map_add, map_add, h, h', add_zero]
  | tmul x y =>
    rw [push, map_tmul, tensorFin_tmul, eval_tmul, ev_ρ, one_mul,
      ev_delta_zero _ _ hn, tmul_zero]

attribute [local instance] relFintype in
theorem surjective : Surjective (D.flowEval V) := by
  intro y
  let u : ((V.tensorFin J).fieldRes h).flow := ⟨D.push V y.val, fun k =>
    (D.push_sc V (1,k) y.val).symm.trans (congrArg _ (y.prop k))⟩
  refine ⟨(V.tensorFin J).transfer h u, Subtype.ext ?_⟩
  change D.eval V 1 ((V.tensorFin J).transfer h u).val = y.val
  rw [transfer_apply, map_sum, Fintype.sum_eq_single (↑(1 : A) : A ⧸ relGroup h)]
  · rw [coset_eq, show ((1,1) : TimeGroup A) = 1 from rfl, map_one]
    exact D.pull_push V y.val
  · intro g
    induction g using QuotientGroup.induction_on with
    | _ k =>
      intro hne
      rw [coset_eq]
      exact D.pull_push_k V y.val (fun hk => hne (QuotientGroup.eq.mpr (by simpa using hk)).symm)

end Inverse

private abbrev I (h : B ≤ A) := TimeGroup A ⧸ (subincl h).toMonoidHom.range

set_option backward.isDefEq.respectTransparency.types false in
private theorem mean_eval [Fintype (I h)] (u v : V ⊗[ℂ] J) :
    ⟪u, v⟫_ℂ = (Fintype.card (I h) : ℂ)⁻¹ *
      ∑ i : I h, ⟪D.eval V (D.s i)⁻¹ u, D.eval V (D.s i)⁻¹ v⟫_ℂ := by
  induction u with
  | add _ _ h h' =>
    simp only [map_add, inner_add_left, h, h', Finset.sum_add_distrib, mul_add]
  | tmul x y =>
    induction v with
    | add _ _ h h' =>
      simp only [map_add, inner_add_right, h, h', Finset.sum_add_distrib, mul_add]
    | tmul x' y' =>
      simp only [eval_tmul, inner_tmul, ← Finset.mul_sum]
      rw [D.mean y y', mul_left_comm]

variable (hv : ∀ k x, ‖V.ρ (1,k) x‖ = ‖x‖) (hu : E.Unitary)
include hv hu

private theorem eval_inner (g : TimeGroup A) (u v : (V.tensorFin J).flow) :
    ⟪D.eval V g u.val, D.eval V g v.val⟫_ℂ = ⟪D.eval V 1 u.val, D.eval V 1 v.val⟫_ℂ := by
  let k := g.2
  let z : TimeGroup B := (g.1,1)
  let k' : TimeGroup A := (1,k)
  have hg : g = (subincl h).toMonoidHom z * k' := Prod.ext (mul_one _).symm (one_mul _).symm
  let U : V →ₗᵢ[ℂ] V := ⟨(V.ρ (1,k⁻¹)).toLinearMap, hv _⟩
  let P : E →ₗᵢ[ℂ] E := ⟨(E.ρ z).toLinearMap, hu _⟩
  have hi (x) : U (V.ρ k' x) = x := by
    change V.ρ (1,k⁻¹) _ = _
    rw [← mul_apply_eq_comp, ← map_mul,
      show (1,k⁻¹) * k' = 1 from Prod.ext (one_mul _) (inv_mul_cancel _), map_one]
    rfl
  have he (w : V ⊗[ℂ] J) : D.eval V g w =
      mapIsometry U P (D.eval V 1 ((V.tensorFin J).ρ k' w)) := by
    induction w with
    | add _ _ h h' => rw [map_add, map_add, map_add, map_add, h, h']
    | tmul x y =>
      rw [tensorFin_tmul, eval_tmul, eval_tmul, ev_ρ, one_mul, hg, ev_mul]
      exact ((map_tmul (R := ℂ) U.toLinearMap P.toLinearMap _ _).trans
        (congrArg (· ⊗ₜ[ℂ] _) (hi x))).symm
  rw [he, he v.val, u.prop k, v.prop k, LinearIsometry.inner_map_map]

theorem eval_norm (u : (V.tensorFin J).flow) :
    ‖D.flowEval V u‖ = ‖u‖ := by
  let := Fintype.ofFinite (I h)
  have hn : (Fintype.card (I h) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have he : ⟪u.val, u.val⟫_ℂ = ⟪D.eval V 1 u.val, D.eval V 1 u.val⟫_ℂ := by
    rw [D.mean_eval V]
    rw [Finset.sum_congr rfl (fun i _ => D.eval_inner V hv hu (D.s i)⁻¹ u u),
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hn]
  change ‖D.eval V 1 u.val‖ = ‖u.val‖
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), ← he, ← norm_eq_sqrt_re_inner]

/-- Evaluation at the identity, as an isometric equivalence. -/
def flowIso : (V.tensorFin J).flow ≃ₗᵢ[ℂ] ((V.fieldRes h).tensorFin E).flow :=
  .ofSurjective ⟨D.flowEval V, D.eval_norm V hv hu⟩ (D.surjective V)

end OAI.NumberTheory.Langlands.HilbRep.IndModel

namespace OAI.NumberTheory.Langlands.Harmonic

open Analysis.Langlands

open Function HilbRep TimeGroup

variable {K : Type*} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K]
    (H : Harmonic K) (d : Fin 3)
    {A B : OpenSubgroup K} {h : B ≤ A}
    {E : HilbRep (TimeGroup B)} [FiniteDimensional ℂ E]
    {J : HilbRep (TimeGroup A)} [FiniteDimensional ℂ J]
    (D : IndModel E (subincl h).toMonoidHom J) (hu : E.Unitary)

theorem exists_ind_model (h : B ≤ A) (E : HilbRep (TimeGroup B)) [FiniteDimensional ℂ E] :
    ∃ (J : HilbRep (TimeGroup A)) (_ : FiniteDimensional ℂ J),
      Nonempty (IndModel E (subincl h).toMonoidHom J) :=
  E.indModel_exists _ (openEmbedding_subincl h)

omit [IsTopologicalGroup K] [CompactSpace K] in
lemma grade_norm (k : A) (v) :
    ‖((H.grade d).resTime A).ρ (1,k) v‖ = ‖v‖ := by
  change ‖timeExp _ 1 • (H.base d).ρ _ v‖ = _
  rw [map_one, one_smul]
  exact H.base_unitary d _ _

def inductionIso : H.flow d A J ≃ₗᵢ[ℂ] H.flow d B E :=
  D.flowIso _ (H.grade_norm d) hu

lemma inductionIso_flow (t) :
    Semiconj (H.inductionIso d D hu) ((H.flow d A J).ρ t) ((H.flow d B E).ρ t) :=
  D.flowEval_sc ((H.grade d).resTime A) t

end OAI.NumberTheory.Langlands.Harmonic
