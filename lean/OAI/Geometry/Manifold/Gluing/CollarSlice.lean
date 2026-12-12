import OAI.Geometry.ExoticSphere.EasternExterior

/-!
A closed slice of a collar is a cylinder with two collared ends. Splitting its boundary gives a
corner structure on the slice.
-/

namespace OAI.Geometry.Manifold.Gluing.CollarSlice

open Set Function TopologicalSpace _root_.Topology Filter _root_.Manifold
open scoped ContDiff
noncomputable section
open QuarterCollar

abbrev target := (⟨1/2, by norm_num, by norm_num⟩ : OpenUnit)

abbrev Interval : Set ℝ := Icc (0 : ℝ) (target : ℝ)

def left (t : Half) : Interval :=
  ⟨compress
      t, by have e := (rescale t).prop; exact ⟨e.1, (le_trans (le_of_lt (show compress t < 1/4 from (compress_one ▸ mono t.prop.2))) (by norm_num [target]) )⟩⟩

abbrev width : ℝ := 1/2

def flip : (Interval : Type) ≃ₜ Interval where
 toFun x := ⟨width-x, by have a := x.prop; exact ⟨sub_nonneg.mpr a.2, sub_le_self _ a.1⟩⟩
 invFun x := ⟨width-x, by have a := x.prop; exact ⟨sub_nonneg.mpr a.2, sub_le_self _ a.1⟩⟩
 left_inv x := Subtype.ext (sub_sub_self _ _)
 right_inv x := Subtype.ext (sub_sub_self _ _)
 continuous_toFun := by fun_prop
 continuous_invFun := by fun_prop

def includeInterval (x : Interval) : Half := ⟨x, x.prop.1, (lt_of_le_of_lt x.prop.2 target.prop.2)⟩

lemma isEmbedding_include : IsEmbedding includeInterval := by
  change IsEmbedding (inclusion (show Interval ⊆ Half from fun x hx => ⟨hx.1, lt_of_le_of_lt hx.2 target.prop.2⟩)); exact IsEmbedding.inclusion _

lemma isOpenEmbedding_left : IsOpenEmbedding left := by
 refine ⟨(IsEmbedding.of_comp_iff isEmbedding_include).mp isOpenEmbedding_rescale.isEmbedding, ?_⟩
 erw [show range left = includeInterval ⁻¹' range rescale from ?x]; exact isOpenEmbedding_rescale.isOpen_range.preimage isEmbedding_include.continuous
 ext x; constructor; rintro ⟨y, rfl⟩; exact ⟨y, rfl⟩; rintro ⟨y, b⟩; exact ⟨y, isEmbedding_include.injective b⟩

lemma left_ne_right (x y) : left x ≠ flip (left y) := by
 intro h; have v := congrArg Subtype.val h; change compress x = width-compress y at v
 have e := (compress_one ▸ mono x.prop.2 : compress x < 1/4); have f := (compress_one ▸ mono y.prop.2 : compress y < 1/4); dsimp [width] at v; linarith

variable {n : ℕ}
variable (B : OpenManifold (n+1))

abbrev Cylinder := B.X × Interval

def collarMap (x : (B.X ⊕ B.X) × Half) : CollarSlice.Cylinder B :=
 Sum.elim (Prod.map id left) (Prod.map id (flip ∘ left)) (Homeomorph.sumProdDistrib x)

def collar : Collar (B.sum B).X (CollarSlice.Cylinder B) := by
  let f := Prod.map (id (α := B.X)) left
  let g := Prod.map (id (α := B.X)) (flip ∘ left)
  have a : IsOpenEmbedding f := IsOpenEmbedding.id.prodMap isOpenEmbedding_left
  have b : IsOpenEmbedding g :=
    IsOpenEmbedding.id.prodMap (flip.isOpenEmbedding.comp isOpenEmbedding_left)
  refine ⟨collarMap B, (IsOpenEmbedding.sumElim a b ?_).comp
      Homeomorph.sumProdDistrib.isOpenEmbedding, ?_⟩
  · rintro (p|p) (q|q) h
    exact congrArg Sum.inl (a.injective h); exact (left_ne_right _ _ (congrArg Prod.snd h)).elim
    exact (left_ne_right _ _ (congrArg Prod.snd h.symm)).elim; exact congrArg Sum.inr (b.injective h)
  erw [show range (collarMap B ∘ zeroSection) = Prod.snd ⁻¹' ({left 0, flip (left 0)} :
        Set Interval) from ?_]
  · exact Set.Finite.isClosed (((Set.finite_singleton (flip (left 0))).insert (left 0))) |>.preimage
      continuous_snd
  ext ⟨x,u⟩; constructor; rintro ⟨y|y,h⟩; exact Or.inl (congrArg Prod.snd h).symm; exact Or.inr (congrArg Prod.snd h).symm
  intro h
  change u = left 0 ∨ u = _ at h
  rcases h with (rfl|_)
  · exact ⟨Sum.inl x, rfl⟩
  have hh : u=flip (left 0) := by assumption
  exact ⟨Sum.inr x, Prod.ext rfl hh.symm⟩

abbrev intervalAtlas := Gluing.intervalAtlas 0 width

def includeInterior (x : Ioo (0 : ℝ) width) : Interval := inclusion Ioo_subset_Icc_self x

lemma isOpenEmbedding_includeInterior : IsOpenEmbedding includeInterior :=
  IsOpenEmbedding.inclusion Ioo_subset_Icc_self (isOpen_Ioo.preimage continuous_subtype_val)

lemma mem_interior (x : Interval) : x ∈ range includeInterior ↔ x ≠ left 0 ∧ x ≠ flip (left 0) := by
 constructor; rintro ⟨t, rfl⟩
 · refine ⟨fun h => ?_, fun h => ?_⟩
   all_goals have a := congrArg Subtype.val h; change ((t : ℝ) = _) at a
   · exact t.prop.1.ne' (a.trans compress_zero)
   · exact t.prop.2.ne (a.trans (congrArg (fun x => width-x) compress_zero) |>.trans (sub_zero _))
 rintro ⟨h, k⟩
 rcases x.prop.1.eq_or_lt with p|p
 · exact (h (Subtype.ext (p.symm.trans compress_zero.symm))).elim
 rcases x.prop.2.eq_or_lt with q|q
 · refine (k ?_).elim; apply Subtype.ext;change (_ : ℝ) = width - _; exact q.trans ((sub_zero width).symm.trans (congrArg (fun x => width-x) compress_zero.symm))
 exact ⟨⟨x, p, q⟩, rfl⟩

lemma mem_boundary (x u) : (x, u) ∈ range (collar B).boundary ↔ u = left 0 ∨ u = flip (left 0) := by
 constructor; rintro ⟨y|y,b⟩; exact Or.inl (congrArg Prod.snd b).symm; exact Or.inr (congrArg Prod.snd b).symm
 rintro (rfl|rfl); exact ⟨Sum.inl x,rfl⟩; exact ⟨Sum.inr x,rfl⟩

def innerLeft (x : OpenUnit) : Ioo (0 : ℝ) width := ⟨compress x, compress_zero ▸ mono x.prop.1,
 lt_trans ((compress_one ▸ mono x.prop.2) : compress x <1/4) (by norm_num [width])⟩

lemma local_innerLeft : unitIntervalAtlas.LocalDiffeo CollarSlice.intervalAtlas innerLeft :=
  localDiffeo_interval _ _ (SmoothStructure.LocalDiffeo.comp (localDiffeo_val _ _) localDiffeo)

def innerRight (x : OpenUnit) : Ioo (0 : ℝ) width :=
  ⟨width-compress x, sub_pos.mpr (innerLeft x).prop.2, sub_lt_self _ (innerLeft x).prop.1⟩

lemma local_innerRight : unitIntervalAtlas.LocalDiffeo CollarSlice.intervalAtlas innerRight := by
  apply localDiffeo_interval _
  rw [show (fun x : OpenUnit => (innerRight x).1) = (fun x : ℝ => -1*x+width) ∘ compress ∘
      Subtype.val from funext fun x => (show width-compress _ =
        _ by simp [sub_eq_add_neg, add_comm])]
  exact SmoothStructure.LocalDiffeo.comp (SmoothStructure.LocalDiffeo.comp
      (localDiffeo_val _ _) localDiffeo) (localDiffeo_affine (-1) width (by norm_num))

def cylinderManifold : CollaredManifold (CollarSlice.Cylinder B) (B.sum B) := by
  let I : Patch (CollarSlice.Cylinder B) (n+1+1) :=
    ⟨⟨B.X × Ioo (0 : ℝ) width, B.atlas.prod CollarSlice.intervalAtlas⟩, Prod.map id includeInterior,
        IsOpenEmbedding.id.prodMap isOpenEmbedding_includeInterior⟩
  have l (x) : x ∈ range I.f ↔ x ∉ range (collar B).boundary := by
    rcases x with ⟨x, u⟩; change _ ∈ range (Prod.map _ _) ↔ _; rw [range_prodMap, mem_boundary, not_or]
    exact (and_iff_right (mem_range_self (f := id) x)).trans (mem_interior u)
  let k := I.pull (collar B).inside (fun x => (l _).2 ((collar B).inside_away x))
  refine ⟨collar B, I, l, ?_⟩
  change ((B.atlas.sum B.atlas).prod unitIntervalAtlas).LocalDiffeo I.domain.atlas k
  apply SmoothStructure.localDiffeo_of_sum_prod
  · erw [show k ∘ Prod.map Sum.inl id = Prod.map id innerLeft by
        funext x; apply I.open_emb.injective; exact I.map_pull (f := (collar B).inside) (fun x => (l _).2 ((collar B).inside_away x)) (Sum.inl x.1, x.2)]
    exact SmoothStructure.LocalDiffeo.prod B.atlas.id_local local_innerLeft
  erw [show k ∘ Prod.map Sum.inr id = Prod.map id innerRight by
        funext x; apply I.open_emb.injective; exact I.map_pull (f := (collar B).inside) (fun x => (l _).2 ((collar B).inside_away x)) (Sum.inr x.1, x.2)]
  exact SmoothStructure.LocalDiffeo.prod B.atlas.id_local local_innerRight

end

end OAI.Geometry.Manifold.Gluing.CollarSlice

namespace OAI.Geometry.Manifold.Gluing.CollarSlice

open Set Function TopologicalSpace _root_.Topology Filter _root_.Manifold
open scoped ContDiff
noncomputable section
open QuarterCollar

variable {n : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
    {B : OpenManifold (n+1)} [CompactSpace B.X] (L : CollaredManifold M B)

abbrev Slice := ↥(L.collar.truncation (toHalf target))

/-- Height-L constant cap times. Orthogonal. -/
def cylinderMap (x : CollarSlice.Cylinder B) := L.collar.map (x.1, includeInterval x.2)

lemma isClosedEmbedding_cylinderMap : IsClosedEmbedding (cylinderMap L) :=
  (show Continuous (cylinderMap L) from L.collar.emb.continuous.comp
      (continuous_id.prodMap isEmbedding_include.continuous)).isClosedEmbedding
    (L.collar.emb.injective.comp (injective_id.prodMap isEmbedding_include.injective))

omit [T2Space M] [CompactSpace B.X] in
lemma range_cylinderMap : range (cylinderMap L) = L.collar.truncation (toHalf target) := by
 ext p; constructor
 · rintro ⟨⟨x, t⟩, rfl⟩; exact ⟨(x, includeInterval t), ⟨mem_univ _, t.prop.2⟩, rfl⟩
 rintro ⟨⟨x, t⟩, h, rfl⟩; exact ⟨(x, ⟨t, t.prop.1, h.2⟩), rfl⟩

def sliceHomeomorph : CollarSlice.Cylinder B ≃ₜ Slice L :=
  (isClosedEmbedding_cylinderMap L).isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr (range_cylinderMap L))

def sliceManifold := (cylinderManifold B).transfer (Diffeomorph.refl ..) (sliceHomeomorph L)

end

end OAI.Geometry.Manifold.Gluing.CollarSlice

namespace OAI.Geometry.Manifold.Gluing

namespace AdjoinClosed
open Set Function _root_.Topology Filter TopologicalSpace _root_.Manifold
open scoped ContDiff
noncomputable section
open Sum (inl inr)
variable {n : ℕ} {X V M Y Z : Type} [TopologicalSpace X] [TopologicalSpace V] [TopologicalSpace Y]
 [TopologicalSpace Z] {K : OpenManifold n} {B : CollaredManifold X K} (Q : CollaredManifold Y K)
variable (U : SmoothStructure Z (n+1))

def collar : Collar K.X (Y ⊕ Z) where
  map := inl ∘ Q.collar.map
  emb := IsOpenEmbedding.inl.comp Q.collar.emb
  closed := (IsClosedEmbedding.inl.comp Q.collar.isClosedEmbedding_boundary).isClosed_range

lemma mem_boundary_inl (y : Y) :
    inl y ∈ range (collar (Z := Z) Q).boundary ↔ y ∈ range Q.collar.boundary := by
  constructor; rintro ⟨x, b⟩; exact ⟨x, Sum.inl_injective b⟩; rintro ⟨x, rfl⟩; exact ⟨x, rfl⟩

lemma inr_not_boundary (z : Z) : inr z ∉ range (collar Q).boundary := by
 rintro ⟨y, r⟩; exact Sum.inl_ne_inr r

def manifold : CollaredManifold (Y ⊕ Z) K := by
 let I := Q.inner.sum (CollaredManifold.ofBoundaryless U).inner
 have h : ∀ x : Y ⊕ Z, x ∈ range I.f ↔ x ∉ range (collar Q).boundary := by
   rintro (x|x); exact Iff.trans Collar.inl_mem_range ((Q.mem_inner_iff _).trans (not_congr (mem_boundary_inl (Z:=Z) Q x).symm))
   exact iff_of_true (mem_range_self (f := I.f) (inr x)) (inr_not_boundary Q x)
 let k := I.pull (collar Q).inside fun x => (h _).2 ((collar Q).inside_away x)
 refine ⟨collar Q, I, h, ?_⟩
 change (K.atlas.prod unitIntervalAtlas).LocalDiffeo I.domain.atlas k
 rw [show k = Sum.inl ∘ Q.innerCollar by
   funext x; apply I.open_emb.injective; exact (I.map_pull (f := (collar Q).inside) (fun x => (h _).2 ((collar Q).inside_away x)) x).trans (congrArg Sum.inl (Q.map_innerCollar x)).symm]
 exact SmoothStructure.LocalDiffeo.comp Q.innerCollar_local
   (SmoothStructure.localDiffeo_inl Q.inner.domain.atlas U)

variable {Q} (S : CollarGluing B.collar Q.collar V) {R : SmoothStructure V (n+1)}

def gluing : CollarGluing B.collar (manifold Q U).collar (V ⊕ Z) where
 i := Sum.inl ∘ S.i
 j := Sum.map S.j id
 pushout := {
   closed_left := IsClosedEmbedding.inl.comp S.pushout.closed_left
   closed_right := by
     refine IsClosedEmbedding.of_continuous_injective_isClosedMap
       (S.pushout.closed_right.continuous.sumMap continuous_id) ?_
       (S.pushout.closed_right.isClosedMap.sumMap IsClosedEmbedding.id.isClosedMap)
     exact Sum.map_injective.mpr ⟨S.pushout.closed_right.injective, injective_id⟩
   eq_iff := by
     rintro x (y|y)
     · change inl (β := Z) (S.i x) = inl (S.j y) ↔ ∃ t, B.collar.boundary t = x ∧
         inl (β := Z) (Q.collar.boundary t) = inl y
       simp only [Sum.inl.injEq]; exact S.pushout.eq_iff x y
     change inl (S.i x) = inr y ↔ ∃ t, B.collar.boundary t = x ∧ inl (Q.collar.boundary t) = inr y
     simp
   onto := fun x => by
     rcases x with x|x
     · rcases S.pushout.onto x with ⟨x,rfl⟩|⟨x,rfl⟩
       exact Or.inl ⟨x, rfl⟩; exact Or.inr ⟨Sum.inl x, rfl⟩
     exact Or.inr ⟨Sum.inr x, rfl⟩ }

lemma gluing_tube (x t) : (gluing U S).tube (x, t) = Sum.inl (S.tube (x, t)) := by
 rcases Band.pos_or_neg t with ⟨u,rfl⟩|⟨u,rfl⟩
 · rw [ (gluing U S).tube_pos, S.tube_pos]; rfl
 rw [(gluing U S).tube_neg, S.tube_neg]; rfl

lemma smooth (D : S.Smooth R) : (gluing U S).Smooth (R.sum U) := by
 refine ⟨SmoothStructure.LocalDiffeo.comp D.red (SmoothStructure.localDiffeo_inl R U), ?_, ?_⟩
 · apply SmoothStructure.localDiffeo_of_sum Q.inner.domain.atlas U
   · exact SmoothStructure.LocalDiffeo.comp D.blue (SmoothStructure.localDiffeo_inl R U)
   exact SmoothStructure.localDiffeo_inr R U
 · rw [show (gluing U S).tube = inl ∘ S.tube from funext fun x => gluing_tube U S x.1 x.2]
   exact SmoothStructure.LocalDiffeo.comp D.tube_local (SmoothStructure.localDiffeo_inl R U)

end
end AdjoinClosed
namespace CollarSlice
open Set Function _root_.Topology Filter TopologicalSpace _root_.Manifold
open scoped ContDiff
noncomputable section
open Sum (inl inr)
open QuarterCollar
variable {n : ℕ} {X Y M V : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace M]
  [TopologicalSpace V]
  {K : OpenManifold n} {A : CollaredManifold X K} {Q : CollaredManifold Y K}
    (U : SmoothStructure V (n+1)) (S : CollarGluing A.collar Q.collar V)
variable [CompactSpace K.X] [CompactSpace V] [T2Space M] [T2Space X] [T2Space Y] [T2Space V]

variable {B : OpenManifold (n+1)} [CompactSpace B.X] (L : CollaredManifold M (OpenManifold.mk V U))
  (D : S.Smooth U)
local instance : CompactSpace ((OpenManifold.mk V U).X) := inferInstanceAs (CompactSpace V)

def splitSlice (T : Rounding.CornerMap) : Corner (Slice L) A (AdjoinClosed.manifold Q U) :=
   (AdjoinClosed.gluing U S).splitCorner T (sliceManifold L) (AdjoinClosed.smooth U S D)

end
end CollarSlice

end OAI.Geometry.Manifold.Gluing
