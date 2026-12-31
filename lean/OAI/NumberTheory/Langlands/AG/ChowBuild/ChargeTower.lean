module

public import OAI.NumberTheory.Langlands.AG.ChowBuild.QSupport
public import OAI.NumberTheory.Langlands.AG.ChowBuild.Tower
public import OAI.NumberTheory.Langlands.AG.WK.Continuity
public import OAI.NumberTheory.Langlands.AG.Noetherian

/-!
# Stage descent of charge
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace ChowBuild
open Space

variable {k : Type} [Field k]
variable {X Y T U : Space k}
variable {s t : Set X.Pt}

section
variable [ChowField k] (r : Tower X)

lemma Tower.closed (hs : IsClosed s) (i) :
    ∃ t, IsClosed t ∧ ptMap (r.proj i) ⁻¹' t = s :=
  let h := (r.pe i).isHomeomorph
  ⟨_,h.isClosedMap _ hs,Set.preimage_image_eq _ h.injective⟩

variable [WK.ContinuityAPI k]

omit [ChowField k] in
lemma Tower.wk {i} {s : Set (r.sys.obj i).Pt} (hs : IsClosed s) :
    WK.Continuous r.proj s :=
  have : NoetherianScheme (pt k) := (OpenImm.of_isIso (ptIso k).hom).noetherian
  have := (QP.finiteType (r.sys.obj i)).noetherian
  WK.ContinuityAPI.continuous r.limit hs (isCompact_iff_compactSpace.mpr inferInstance)

lemma Tower.wk_lift (hs : IsClosed s) (x : WK s) :
    ∃ i t, ∃ _ : IsClosed t, ∃ e : ptMap (r.proj i) ⁻¹' t = s,
      ∃ y : WK t, WK.pull _ e.subset y = x := by
  obtain ⟨i⟩ := r.ne
  obtain ⟨t,ht,e⟩ := r.closed hs i
  obtain ⟨j,h,y,_,hy⟩ := (r.wk ht).lift e x
  refine ⟨j,_,ht.preimage (continuous_ptMap (r.sys.map h)),?_,y,hy⟩
  rw [← e]
  ext
  simp only [Set.mem_preimage,← ptMap_comp,r.limit.comm]

end

variable [ChowBM k] [Biv (Space k)] [BMLaws (Space k)]
variable [QSupport k]
variable {x : WK s} {a : SupOp s}

def ChargeSource [QP Y] (f : X ⟶ Y) (x : WK s) (a : SupOp s) : Prop :=
  ∃ t, ∃ ht : IsClosed t, ∃ e : ptMap f ⁻¹' t = s, ∃ y : WK t,
    WK.pull f e.subset y = x ∧ SupOp.pull f e (QSupport.cls ht y) = a

def ChargeModel (x : WK s) (a : SupOp s) : Prop :=
  ∃ Y : Space k, ∃ _ : QP Y, ∃ f : X ⟶ Y, ChargeSource f x a

lemma ChargeModel.qp [QP X] (hs : IsClosed s) (x : WK s) :
    ChargeModel x (QSupport.cls hs x) :=
  ⟨X, inferInstance, 𝟙 _, s, hs, locus.identity s, x, WK.pull_id .., SupOp.pull_id _⟩

lemma ChargeModel.pull (h : ChargeModel x a) (g : T ⟶ X) {v}
    (e : ptMap g ⁻¹' s = v) :
    ChargeModel (WK.pull g e.subset x) (SupOp.pull g e a) := by
  obtain ⟨Y,_,f,t,ht,rfl,y,rfl,rfl⟩ := h
  have e' : ptMap (g ≫ f) ⁻¹' t = v := by
    subst v; ext; simp only [Set.mem_preimage,ptMap_comp]
  exact ⟨Y,inferInstance,g ≫ f,t,ht,e',y,
    (WK.pull_pull ..).symm, (SupOp.pull_pull _ _ rfl e e' _).symm⟩

lemma ChargeSource.refine [QP Y] [QP T] {f : X ⟶ Y}
    (h : ChargeSource f x a) {g : X ⟶ T} {u : T ⟶ Y} (d : g ≫ u = f) :
    ChargeSource g x a := by
  subst f
  obtain ⟨t,ht,e,y,rfl,rfl⟩ := h
  have e' : ptMap g ⁻¹' (ptMap u ⁻¹' t) = s := by
    subst s; ext; simp only [Set.mem_preimage, ptMap_comp]
  have ht' := ht.preimage (continuous_ptMap u)
  refine ⟨_,ht',e',WK.pull u .rfl y,WK.pull_pull ..,?_⟩
  rw [← QSupport.base u ht ht' rfl]
  exact SupOp.pull_pull u g rfl e' e _

namespace ChargeModel

variable [ChowField k] [TowerAPI k] (r : Tower X)
variable {x' : WK s} {a' : SupOp s} {y : WK t} {b : SupOp t}

lemma source (h : ChargeModel x a) :
    ∃ i, ChargeSource (r.proj i) x a := by
  obtain ⟨_,_,f,h⟩ := h
  obtain ⟨i,u,d⟩ := TowerAPI.factor r f
  exact ⟨i,h.refine d⟩

lemma pair (h : ChargeModel x a) (g : ChargeModel y b) :
    ∃ i, ChargeSource (r.proj i) x a ∧ ChargeSource (r.proj i) y b := by
  obtain ⟨i,h⟩ := h.source r
  obtain ⟨j,g⟩ := g.source r
  obtain ⟨k,d,e⟩ := exists_ge_ge i j
  exact ⟨k,h.refine (r.limit.comm d),g.refine (r.limit.comm e)⟩

include r in
lemma add (h : ChargeModel x a) (g : ChargeModel x' a') :
    ChargeModel (x + x') (a + a') := by
  obtain ⟨i,⟨t,ht,e,y,rfl,rfl⟩,t',_,d,y',rfl,rfl⟩ := pair r h g
  have : t = t' := (r.pe i).isHomeomorph.surjective.preimage_injective (e.trans d.symm)
  subst t'
  exact ⟨_,inferInstance,r.proj i,t,ht,e,y + y',by rw [map_add],by rw [map_add,map_add]⟩

omit [ChowField k] [TowerAPI k] in
lemma smul (h : ChargeModel x a) (d : ℚ) : ChargeModel (d • x) (d • a) := by
  obtain ⟨_,_,f,t,ht,e,y,rfl,rfl⟩ := h
  exact ⟨_,inferInstance,f,t,ht,e,d • y,by rw [map_smul],by rw [map_smul,map_smul]⟩

include r

section
variable [WK.ContinuityAPI k]

omit [TowerAPI k] in
lemma exists_op (hs : IsClosed s) (x : WK s) :
    ∃ a, ChargeModel x a := by
  obtain ⟨i,t,ht,e,y,rfl⟩ := r.wk_lift hs x
  exact ⟨_,_,inferInstance,r.proj i,t,ht,e,y,rfl,rfl⟩

lemma zero (h : ChargeModel (0 : WK s) a) : a = 0 := by
  obtain ⟨i,t,ht,e,y,hy,rfl⟩ := source r h
  obtain ⟨j,d,hk⟩ := (r.wk ht).kernel e y hy
  have e' : ptMap (r.proj j) ⁻¹' (ptMap (r.sys.map d) ⁻¹' t) = s := by
    rw [← e]
    ext; simp only [Set.mem_preimage,← ptMap_comp,r.limit.comm]
  have m := r.limit.comm d
  suffices SupOp.pull (r.proj j) e' (SupOp.pull (r.sys.map d) rfl (QSupport.cls ht y)) = 0 by
    simpa only [SupOp.pull_pull _ _ _ _ (show ptMap (r.proj j ≫ r.sys.map d) ⁻¹' t = s by
      rw [m,e]),m] using this
  rw [QSupport.base _ _ (ht.preimage (continuous_ptMap (r.sys.map d))),hk,map_zero,map_zero]

lemma unique (h : ChargeModel x a) (g : ChargeModel x a') : a = a' := by
  have := add r h (g.smul (-1))
  rw [neg_one_smul,neg_one_smul,add_neg_cancel,← sub_eq_add_neg] at this
  exact sub_eq_zero.mp (zero r this)

end

variable [CycleAPI k]

lemma enlarge (h : ChargeModel x a) (ht : IsClosed t) (d : s ⊆ t) :
    ChargeModel (WK.enlarge d x) (SupOp.enlarge d a) := by
  obtain ⟨i,s',hs',rfl,y,rfl,rfl⟩ := source r h
  obtain ⟨t',ht',rfl⟩ := r.closed ht i
  have d' : s' ⊆ t' := (r.pe i).isHomeomorph.surjective.preimage_subset_preimage_iff.mp d
  refine ⟨_,inferInstance,r.proj i,t',ht',rfl,WK.enlarge d' y,
    pull_enlarge _ .rfl _ d' d y,?_⟩
  rw [QSupport.enlarge hs',SupOp.pull_enlarge hs' ht' d' _ rfl _ d]

lemma mult (h : ChargeModel x a) (g : ChargeModel y b) :
    ChargeModel (WK.mul .rfl x y) (SupOp.mult .rfl a b) := by
  obtain ⟨i,⟨s,hs,rfl,x,rfl,rfl⟩,t,ht,rfl,y,rfl,rfl⟩ := pair r h g
  refine ⟨_,inferInstance,r.proj i,s ∩ t,hs.inter ht,rfl,WK.mul .rfl x y,
    WK.pull_mul _ .rfl .rfl .rfl .rfl .rfl _ _,?_⟩
  rw [QSupport.mult hs ht]
  exact SupOp.pull_mult hs ht (hs.inter ht) _ _ rfl rfl rfl .rfl _ _

end ChargeModel
end ChowBuild
end OAI.NumberTheory.Langlands.AG
