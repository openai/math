module

public import OAI.NumberTheory.Langlands.AG.Cut.Cut
public import OAI.NumberTheory.Langlands.AG.InvSystem.Cone

/-! # Restricting to the preimages of a subset -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AG.InvSystem

open _root_.CategoryTheory

variable {k : Type} [CommRing k] {ι : Type} [Preorder ι]

open Space

noncomputable section

variable {s : InvSystem k ι} {i : ι}

set_option backward.isDefEq.respectTransparency.types false in
lemma restrict_eq (U : Set (s.obj i).Pt) {j l : Set.Ici i} (e : j ≤ l) :
    ptMap (s.map l.property) ⁻¹' U =
      ptMap (s.map e) ⁻¹' (ptMap (s.map j.property) ⁻¹' U) := by
  rw [← Set.preimage_comp, ← ptMap_comp', s.map_trans]

set_option backward.isDefEq.respectTransparency.types false in
/-- Restrict a tail of the system to preimages of a subset. -/
abbrev restrict (s : InvSystem k ι) {i : ι} (U : Set (s.obj i).Pt) :
    InvSystem k (Set.Ici i) where
  obj j := Cut (ptMap (s.map j.property) ⁻¹' U)
  map e := Cut.map (s.map e) (restrict_eq U e).subset
  map_refl j := by
    refine (cancel_mono (Cut.ι (ptMap (s.map j.property) ⁻¹' U))).mp ?_
    rw [Cut.map_ι, s.map_refl, Category.comp_id, Category.id_comp]
  map_trans {j _ _} _ _ := by
    refine (cancel_mono (Cut.ι (ptMap (s.map j.property) ⁻¹' U))).mp ?_
    rw [Category.assoc, Cut.map_ι, ← Category.assoc, Cut.map_ι, Category.assoc,
      s.map_trans, Cut.map_ι]

lemma restrict_pb (U : Set (s.obj i).Pt) {j l : Set.Ici i} (e : j ≤ l) :
    IsPullback (Cut.ι (ptMap (s.map l.property) ⁻¹' U)) ((s.restrict U).map e)
      (s.map e) (Cut.ι (ptMap (s.map j.property) ⁻¹' U)) :=
  Cut.pb_map _ (restrict_eq U e).subset (restrict_eq U e)

set_option backward.isDefEq.respectTransparency.types false in
lemma restrict_pre (U : Set (s.obj i).Pt) {j l : Set.Ici i} (e : j ≤ l) :
    (s.restrict U).map e ≫ Cut.pre (s.map j.property) U =
      Cut.pre (s.map l.property) U := by
  refine (cancel_mono (Cut.ι U)).mp ?_
  rw [Category.assoc, Cut.pre_ι, ← Category.assoc, ← (restrict_pb U e).w,
    Category.assoc, s.map_trans, Cut.pre_ι]

namespace IsLimit

variable {X : Space k} {π : (j : ι) → X ⟶ s.obj j}

set_option backward.isDefEq.respectTransparency.types false in
lemma restrictProj_eq (h : s.IsLimit π) (U : Set (s.obj i).Pt) (j : Set.Ici i) :
    ptMap (π i) ⁻¹' U =
      ptMap (π j.val) ⁻¹' (ptMap (s.map j.property) ⁻¹' U) := by
  rw [← Set.preimage_comp, ← ptMap_comp', h.comm]

def restrictProj (h : s.IsLimit π) (U : Set (s.obj i).Pt) (j : Set.Ici i) :
    Cut (ptMap (π i) ⁻¹' U) ⟶ (s.restrict U).obj j :=
  Cut.map (π j.val) (h.restrictProj_eq U j).subset

set_option backward.isDefEq.respectTransparency.types false in
lemma restrictProj_pre (h : s.IsLimit π) (U : Set (s.obj i).Pt) (j : Set.Ici i) :
    h.restrictProj U j ≫ Cut.pre (s.map j.property) U = Cut.pre (π i) U := by
  refine (cancel_mono (Cut.ι U)).mp ?_
  rw [Category.assoc, Cut.pre_ι, ← Category.assoc, restrictProj, Cut.map_ι,
    Category.assoc, h.comm, Cut.pre_ι]

lemma restrict [IsDirectedOrder ι] (h : s.IsLimit π) (U : Set (s.obj i).Pt) :
    (s.restrict U).IsLimit (h.restrictProj U) where
  comm e := Space.hom_ext fun _ x => Subtype.ext (congrArg (·.app x.val) (h.comm e))
  lift x hx := by
    obtain ⟨y, hy⟩ := (h.tail i).lift (fun j => (x j).val)
      (fun e => congrArg Subtype.val (hx e))
    refine ⟨⟨y, fun p => ?_⟩, fun j => Subtype.ext (hy j)⟩
    let j : Set.Ici i := ⟨i, le_rfl⟩
    rw [h.restrictProj_eq U j]
    rw [Set.mem_preimage, ptMap_point, hy]
    exact (x j).property p
  uniq _ _ e := Subtype.ext ((h.tail i).uniq _ _ (fun j => congrArg Subtype.val (e j)))

end IsLimit
end
end OAI.NumberTheory.Langlands.AG.InvSystem
