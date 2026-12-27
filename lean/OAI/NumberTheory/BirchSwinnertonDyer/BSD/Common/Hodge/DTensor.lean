module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Filtered
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.CRep

/-!
# Tensor products of periods
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Common.Hodge
open scoped TensorProduct BSD.ModuleTop

variable {p : Nat.Primes}

namespace Periods

section
variable {V W U : Type*} [AddCommGroup V] [AddCommGroup W] [AddCommGroup U]
  [Module ℚ_[p] V] [Module ℚ_[p] W] [Module ℚ_[p] U] [Module.Finite ℚ_[p] V]
  (f : V →ₗ[ℚ_[p]] W →ₗ[ℚ_[p]] U)

variable (p) in
def map₂ : Periods p V →ₗ[BDR p] Periods p W →ₗ[BDR p] Periods p U :=
  extend {
    toFun v := map p (f v)
    map_add' x y := LinearMap.ext fun z => by
      rw [map_add, map_add_left, LinearMap.add_apply]
    map_smul' a x := LinearMap.ext fun z => by
      rw [map_smul, map_smul_left]
      rfl
  }

lemma map₂_pure_left (v : V) : map₂ p f (pure p V v) = map p (f v) :=
  extend_pure ..

lemma map₂_pure (v : V) (w : W) :
    map₂ p f (pure p V v) (pure p W w) = pure p U (f v w) := by
  rw [map₂_pure_left, map_pure]

lemma map₂_pure_right (x : Periods p V) (w : W) :
    map₂ p f x (pure p W w) = map p (f.flip w) x := by
  induction x using induction with
  | add a b ha hb => rw [map_add, LinearMap.add_apply, ha, hb, map_add]
  | term c v =>
    rw [map_smul, LinearMap.smul_apply, map₂_pure, map_smul, map_pure]
    rfl

lemma map₂_mem_fil {x : Periods p V} {y : Periods p W} {i j : ℤ}
    (hx : x ∈ fil p V i) (hy : y ∈ fil p W j) :
    map₂ p f x y ∈ fil p U (i+j) := by
  refine fil_induction x hx ?_ ?_
  · intro a b ha hb
    rw [map_add, LinearMap.add_apply]
    exact Submodule.add_mem _ ha hb
  · intro c v hc
    rw [map_smul, LinearMap.smul_apply, map₂_pure_left]
    exact smul_mem_fil hc (map_mem_fil _ hy)

lemma map₂_coeff {x : Periods p V} {y : Periods p W}
    (S : Subalgebra ℚ_[p] (BDR p)) (hx : ∀ l, x l ∈ S) (hy : ∀ l, y l ∈ S) (l) :
    map₂ p f x y l ∈ S := by
  refine induction_on (· ∈ S) x hx ?_ ?_
  · intro a b ha hb
    rw [map_add, LinearMap.add_apply]
    exact S.add_mem ha hb
  · intro c v hc
    rw [map_smul, LinearMap.smul_apply, map₂_pure_left]
    exact S.mul_mem hc (hy (l.comp (f v)))

end
end Periods

section
variable {k : Kind} {K : Base p} {V W U : CRep ℚ_[p] (GalAbs K)}
    [Module.Finite ℚ_[p] V]
    (f : V →ₗ[ℚ_[p]] W →ₗ[ℚ_[p]] U)
    (hf : ∀ g v w, f (V.ρ g v) (W.ρ g w) = U.ρ g (f v w))
include hf

lemma Periods.map₂_gal (g : GalAbs K) (x : Periods p V) (y : Periods p W) :
    map₂ p f (gal K V g x) (gal K W g y) = gal K U g (map₂ p f x y) := by
  induction x using Periods.induction with
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | term c v =>
    simp only [gal_smul, gal_pure, map_smul, LinearMap.smul_apply, map₂_pure_left]
    congr 1
    rw [gal_def, gal_def, map_smul_gal, ← map_comp, ← map_comp,
      show (f (V.ρ g v)).comp (W.ρ g) = (U.ρ g).comp (f v) from LinearMap.ext (hf g v)]

lemma D.map₂_mem {x : Periods p V} {y : Periods p W}
    (hx : x ∈ space k K V) (hy : y ∈ space k K W) :
    Periods.map₂ p f x y ∈ space k K U :=
  ⟨fun g => by rw [← Periods.map₂_gal f hf, hx.1, hy.1],
    Periods.map₂_coeff f _ hx.2 hy.2⟩

variable (k K) in
def D.map₂ : D k K V →ₗ[k.coeff K] D k K W →ₗ[k.coeff K] D k K U where
  toFun x := {
    toFun y := ⟨Periods.map₂ p f x.val y.val, map₂_mem f hf x.property y.property⟩
    map_add' a b := D.ext (_root_.map_add (Periods.map₂ p f x.val) a.val b.val)
    map_smul' c a := D.ext ((Periods.map₂ p f x.val).map_smul_of_tower c a.val)
  }
  map_add' x y := LinearMap.ext fun z => D.ext (LinearMap.congr_fun
    (_root_.map_add (Periods.map₂ p f) x.val y.val) z.val)
  map_smul' c x := LinearMap.ext fun y => D.ext (LinearMap.congr_fun
    ((Periods.map₂ p f).map_smul_of_tower c x.val) y.val)

lemma D.val_map₂ (x : D k K V) (y : D k K W) :
    (map₂ k K f hf x y).val = Periods.map₂ p f x.val y.val := by rfl

lemma DR.map₂_fil {x : DR K V} {y : DR K W} {i j : ℤ}
    (hx : x ∈ fil K V i) (hy : y ∈ fil K W j) :
    D.map₂ .dr K f hf x y ∈ fil K U (i+j) :=
  Periods.map₂_mem_fil f (x := x.val) (y := y.val) hx hy

lemma D.map₂_gen
    {C₁ C₂ C : Submodule ℚ_[p] (BDR p)}
    (hc : ∀ a ∈ C₁, ∀ b ∈ C₂, a * b ∈ C)
    {S₁ : Submodule (k.coeff K) (D k K V)}
    {S₂ : Submodule (k.coeff K) (D k K W)}
    {S : Submodule (k.coeff K) (D k K U)}
    (hs : ∀ a ∈ S₁, ∀ b ∈ S₂, map₂ k K f hf a b ∈ S)
    {x y} (hx : x ∈ gen C₁ S₁) (hy : y ∈ gen C₂ S₂) :
    Periods.map₂ p f x y ∈ gen C S := by
  refine gen_induction x hx ?_ ?_
  · intro a b ha hb
    rw [_root_.map_add, LinearMap.add_apply]
    exact Submodule.add_mem _ ha hb
  intro c h₁ v hv
  refine gen_induction y hy ?_ ?_
  · intro a b ha hb
    rw [_root_.map_add]
    exact Submodule.add_mem _ ha hb
  intro d h₂ w hw
  rw [_root_.map_smul (Periods.map₂ p f) c, LinearMap.smul_apply, _root_.map_smul,
      ← mul_smul]
  exact mem_gen (hc c h₁ d h₂) (hs v hv w hw)

lemma D.map₂_span {x y} (hx : x ∈ span k K V) (hy : y ∈ span k K W) :
    Periods.map₂ p f x y ∈ span k K U := by
  rw [span_eq_gen] at *
  exact map₂_gen f hf (fun _ h _ => (k.ring p).mul_mem h) (S := ⊤)
    (fun _ _ _ _ => trivial) hx hy

lemma DR.map₂_block {i j i' j' : ℤ} {x y}
    (hx : x ∈ block K V i j) (hy : y ∈ block K W i' j') :
    Periods.map₂ p f x y ∈ block K U (i+i') (j+j') := by
  unfold block at *
  refine D.map₂_gen f hf (fun _ h _ h' => BDR.mul_mem_fil h h') ?_ hx hy
  intro v hv w hw
  rw [neg_add]
  exact DR.map₂_fil f hf hv hw

end

variable {k : Kind} {K : Base p}
  {V W : CRep ℚ_[p] (GalAbs K)}
  [Module.Finite ℚ_[p] V] [Module.Finite ℚ_[p] W]
  [IsModuleTopology ℚ_[p] V] [IsModuleTopology ℚ_[p] W]

variable (k K V W) in
/-- Tensor periods. -/
def D.tensor : D k K V →ₗ[k.coeff K] D k K W →ₗ[k.coeff K] D k K (V.tensor W) :=
  D.map₂ k K (TensorProduct.mk _ _ _) (fun _ _ _ => rfl)

lemma D.val_tensor (x : D k K V) (y : D k K W) :
    (tensor k K V W x y).val = Periods.map₂ p (TensorProduct.mk ℚ_[p] V W) x.val y.val := by
  rfl

lemma DR.tensor_fil {x : DR K V} {y : DR K W} {i j : ℤ}
    (hx : x ∈ fil K V i) (hy : y ∈ fil K W j) :
    D.tensor .dr K V W x y ∈ fil K (V.tensor W) (i+j) := by
  rw [DR.mem_fil, D.val_tensor]
  exact Periods.map₂_mem_fil _ (x := x.val) (y := y.val) hx hy

lemma IsAdm.tensor_adm (h : IsAdm k K V) (h' : IsAdm k K W) :
    IsAdm k K (V.tensor W) where
  finite := inferInstance
  spans t := by
    change V ⊗[ℚ_[p]] W at t
    induction t with
    | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | tmul v w =>
      exact Periods.map₂_pure (TensorProduct.mk ℚ_[p] V W) v w ▸
        D.map₂_span (U := V.tensor W) _ (fun _ _ _ => rfl) (h.spans v) (h'.spans w)

lemma Weights.tensor_weights {i j i' j' : ℤ}
    (hw : Weights K V i j) (hw' : Weights K W i' j')
    (h : IsDR K V) (h' : IsDR K W) :
    Weights K (V.tensor W) (i+i') (j+j') := by
  refine (of_block (fun t => ?_)).2
  change V ⊗[ℚ_[p]] W at t
  induction t with
  | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | tmul v w =>
    exact Periods.map₂_pure (TensorProduct.mk ℚ_[p] V W) v w ▸
      DR.map₂_block (U := V.tensor W) _ (fun _ _ _ => rfl)
        (hw.pure_mem h v) (hw'.pure_mem h' w)

namespace IsAdm

lemma tensor_top (h : IsAdm k K V) (h' : IsAdm k K W)
    {S : Submodule (k.coeff K) (D k K (V.tensor W))}
    (hs : ∀ x y, D.tensor k K V W x y ∈ S) : S = ⊤ := by
  refine (h.tensor_adm h').top_of_gen (C := (k.ring p).toSubmodule) (fun t => ?_)
  change V ⊗[ℚ_[p]] W at t
  induction t with
  | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | tmul v w =>
    have hv := h.spans v
    have hw := h'.spans w
    rw [D.span_eq_gen] at hv hw
    exact Periods.map₂_pure (TensorProduct.mk ℚ_[p] V W) v w ▸
      D.map₂_gen (U := V.tensor W) (TensorProduct.mk ℚ_[p] V W)
        (fun _ _ _ => rfl) (fun _ h₁ _ h₂ => (k.ring p).mul_mem h₁ h₂)
        (S := S) (fun x _ y _ => hs x y) hv hw

attribute [local instance] D.moduleFinite

lemma tensor_bijective (h : IsAdm k K V) (h' : IsAdm k K W) :
    Function.Bijective (TensorProduct.lift (D.tensor k K V W)) := by
  have hs : Function.Surjective (TensorProduct.lift (D.tensor k K V W)) :=
    LinearMap.range_eq_top.mp (h.tensor_top h' (fun x y => ⟨_, TensorProduct.lift.tmul x y⟩))
  refine ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mpr hs, hs⟩
  rw [Module.finrank_tensorProduct, (h.tensor_adm h').finrank_D, h.finrank_D, h'.finrank_D]
  exact Module.finrank_tensorProduct.symm

end IsAdm
end BSD.Common.Hodge

/-!
# Duals and subobjects

Given an admissible V, an embedding W^* → V yields periods for W:
take the coordinates in any period basis of V.
-/

namespace BSD.Common.Hodge
open CategoryTheory Function Module

variable {p : Nat.Primes} {k : Kind} {K : Base p}
    {V W : CRep ℚ_[p] (GalAbs K)}

attribute [local instance] D.moduleFinite D.drFinite

variable {ι : Type*}

lemma IsAdm.comparison_repr_gal (h : IsAdm k K V) (b : Basis ι (k.coeff K) (D k K V))
    (g : GalAbs K) (x : Periods p V) (i : ι) :
    (h.comparison b).repr (Periods.gal K V g x) i =
      K.iota g • (h.comparison b).repr x i := by
  classical
  have := h.finite
  have := b.linearIndependent.finite
  let := Fintype.ofFinite ι
  have he (j) : Periods.gal K V g (h.comparison b j) = h.comparison b j := by
    rw [h.comparison_apply]
    exact (b j).property.1 g
  conv_lhs => rw [← (h.comparison b).sum_repr x]
  simp only [map_sum, Periods.gal_smul, he, map_smul, Basis.repr_self]
  simp [Finsupp.single_apply]

namespace IsAdm

variable (h : IsAdm k K V) (b : Basis ι (k.coeff K) (D k K V))
    {f : Dual ℚ_[p] W →ₗ[ℚ_[p]] V}
    (hf : ∀ g l, f (W.ρ.dual g l) = V.ρ g (f l))
include h hf

/-- The i-th period coordinate on W^*, giving a period for W. -/
def dualPeriod (i : ι) : D k K W where
  val := Periods.ofLinearMap <|
    (((h.comparison b).coord i).restrictScalars ℚ_[p]).comp ((Periods.pure p V).comp f)
  property := by
    constructor
    · intro g
      rw [Periods.gal_eq_self_iff]
      intro l
      change K.iota g • (h.comparison b).repr (Periods.pure p V (f l)) i =
        (h.comparison b).repr (Periods.pure p V (f (W.ρ.dual g l))) i
      rw [← h.comparison_repr_gal, Periods.gal_pure, hf]
    · intro l
      exact h.comparison_repr_pure b (f l) i

lemma dualPeriod_apply (i : ι) (l) :
    (h.dualPeriod b hf i).val l = (h.comparison b).repr (Periods.pure p V (f l)) i := by
  rfl

lemma sum_dualPeriod [Fintype ι] (x : W) (m : Dual ℚ_[p] V)
    (hm : f.dualMap m = Dual.eval ℚ_[p] W x) :
    ∑ i, (b i).val m • (h.dualPeriod b hf i).val = Periods.pure p W x := by
  ext l
  have he : m (f l) = l x := LinearMap.congr_fun hm l
  rw [Periods.sum_apply, Periods.pure_apply, ← he, ← Periods.pure_apply]
  conv_rhs => rw [← (h.comparison b).sum_repr (Periods.pure p V (f l)), Periods.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Periods.smul_apply, dualPeriod_apply, comparison_apply, Periods.smul_apply,
      smul_eq_mul, smul_eq_mul, mul_comm]

lemma of_dual_inj [Module.Finite ℚ_[p] W] (hi : Injective f) :
    IsAdm k K W := by
  have := h.finite
  let b := finBasis (k.coeff K) (D k K V)
  refine ⟨inferInstance, fun x => ?_⟩
  obtain ⟨m,hm⟩ := LinearMap.dualMap_surjective_of_injective hi (Dual.eval ℚ_[p] W x)
  rw [← h.sum_dualPeriod b hf x m hm]
  exact Submodule.sum_mem _ fun i _ =>
    D.smul_mem_span _ _ _ (h.dualPeriod b hf i).property ((b i).property.2 m)

end IsAdm

lemma Weights.of_dual_inj [Module.Finite ℚ_[p] W]
    {lo hi : ℤ} (hw : Weights K V lo hi) (h : IsDR K V)
    (f : Dual ℚ_[p] W →ₗ[ℚ_[p]] V)
    (hf : ∀ g l, f (W.ρ.dual g l) = V.ρ g (f l)) (hinj : Injective f) :
    Weights K W (-hi) (-lo) := by
  have := h.finite
  obtain ⟨b,w,hb⟩ := DR.adapted_exists (K := K) (V := V) (Fintype.card_fin _).symm
  refine (of_block (fun x => ?_)).2
  obtain ⟨m,hm⟩ := LinearMap.dualMap_surjective_of_injective hinj (Dual.eval ℚ_[p] W x)
  rw [← h.sum_dualPeriod b hf x m hm]
  refine Submodule.sum_mem _ fun i _ => DR.mem_block ?_ ?_
  · have he : b i ∈ DR.fil K V (-hi) := by rw [hw.1]; trivial
    exact he m
  · rw [neg_neg]
    intro l
    rw [D.incl_apply, IsAdm.dualPeriod_apply]
    exact BDR.fil_anti p ((hb.weights_iff_bounds ..).mp hw i).1 (hb.comparison_pure h _ i)

private lemma bidual [Module.Finite ℚ_[p] W]
    (g : GalAbs K) (l : Dual ℚ_[p] (Dual ℚ_[p] W)) :
    (evalEquiv ℚ_[p] W).symm (W.ρ.dual.dual g l) =
      W.ρ g ((evalEquiv ℚ_[p] W).symm l) := by
  obtain ⟨x,rfl⟩ := (evalEquiv ℚ_[p] W).surjective l
  apply (evalEquiv ℚ_[p] W).injective
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]
  ext m
  change m (W.ρ (g⁻¹)⁻¹ x) = m (W.ρ g x)
  rw [inv_inv]

section
variable [Module.Finite ℚ_[p] V] [IsModuleTopology ℚ_[p] V]

lemma IsAdm.dual_adm (h : IsAdm k K V) : IsAdm k K V.dual :=
  h.of_dual_inj (f := (evalEquiv ℚ_[p] V).symm.toLinearMap)
    bidual (evalEquiv ℚ_[p] V).symm.injective

lemma Weights.dual_weights {lo hi : ℤ} (hw : Weights K V lo hi) (h : IsDR K V) :
    Weights K V.dual (-hi) (-lo) :=
  hw.of_dual_inj h (evalEquiv ℚ_[p] V).symm.toLinearMap
    bidual (evalEquiv ℚ_[p] V).symm.injective

end

lemma IsAdm.of_injective (h : IsAdm k K V) (f : W →ₗ[ℚ_[p]] V)
    (hf : ∀ g x, f (W.ρ g x) = V.ρ g (f x)) (hi : Injective f) :
    IsAdm k K W := by
  have := h.finite
  have := Module.Finite.of_injective f hi
  let : TopologicalSpace (Dual ℚ_[p] W) := ⊤
  let X : CRep ℚ_[p] (GalAbs K) := {
    V := Dual ℚ_[p] W
    top := ⊤
    topAdd := { continuous_add := continuous_top, continuous_neg := continuous_top }
    constSMul := ⟨fun _ => continuous_top⟩
    ρ := W.ρ.dual
    cont := continuous_top
  }
  have : Module.Finite ℚ_[p] X := inferInstanceAs (Module.Finite _ (Dual ℚ_[p] W))
  have hX : IsAdm k K X := by
    refine h.of_dual_inj (f := f.comp (evalEquiv ℚ_[p] W).symm.toLinearMap) ?_
      (hi.comp (evalEquiv ℚ_[p] W).symm.injective)
    intro g l
    exact (congrArg f (bidual g l)).trans (hf g _)
  exact hX.of_dual_inj (f := LinearMap.id) (fun _ _ => rfl) injective_id

lemma IsAdm.inj (h : IsAdm k K V) (f : W ⟶ V) (hi : Injective f.hom) : IsAdm k K W :=
  h.of_injective f.hom f.comm hi

lemma IsPotST.of_injective (h : IsPotST K V) (f : W →ₗ[ℚ_[p]] V)
    (hf : ∀ g x, f (W.ρ g x) = V.ρ g (f x)) (hi : Injective f) :
    IsPotST K W :=
  let ⟨L,hl,hv⟩ := h
  ⟨L,hl,hv.of_injective f (fun _ => hf _) hi⟩

lemma IsPotST.inj (h : IsPotST K V) (f : W ⟶ V) (hi : Injective f.hom) : IsPotST K W :=
  h.of_injective f.hom f.comm hi

lemma IsPotST.dual_pot [Module.Finite ℚ_[p] V] [IsModuleTopology ℚ_[p] V]
    (h : IsPotST K V) : IsPotST K V.dual := by
  obtain ⟨L,hl,hv⟩ := h
  refine ⟨L,hl,hv.dual_adm.of_surjective LinearMap.id ?_ surjective_id⟩
  intro g m
  exact LinearMap.ext fun x => by
    change m (V.ρ (K.res L hl g⁻¹) x) = m (V.ρ (K.res L hl g)⁻¹ x)
    rw [map_inv]

end BSD.Common.Hodge

end OAI.NumberTheory.BirchSwinnertonDyer
