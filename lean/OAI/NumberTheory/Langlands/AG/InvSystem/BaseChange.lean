module

public import OAI.NumberTheory.Langlands.AG.InvSystem.Cone
public import OAI.NumberTheory.Langlands.AG.Limits

/-! # Pulling a system back over a stage -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AG.InvSystem

open CategoryTheory

variable {k : Type} [CommRing k] {ι : Type} [Preorder ι]

variable (s : InvSystem k ι) {X Z : Space k} {π : (j : ι) → X ⟶ s.obj j}

/-- Base change the tail over `i`. -/
def baseChange {i : ι} (f : Z ⟶ s.obj i) : InvSystem k (Set.Ici i) where
  obj j := Space.pb (s.map j.property) f
  map {a b} e := Space.pb.lift (Space.pb.fst _ _ ≫ s.map e) (Space.pb.snd _ _)
    (by erw [Category.assoc, s.map_trans, Space.pb.condition])
  map_refl a := Space.pb.hom_ext (by simp) (by simp)
  map_trans e e' := Space.pb.hom_ext (by
    simp only [Category.assoc, Space.pb.lift_fst]
    rw [← Category.assoc, Space.pb.lift_fst, Category.assoc, s.map_trans]) (by simp)

variable {s} [IsDirectedOrder ι] {i : ι}

namespace IsLimit

set_option backward.isDefEq.respectTransparency.types false in
/-- Projections from the base-changed limit. -/
def baseChangeProj (h : s.IsLimit π) (f : Z ⟶ s.obj i) (a : Set.Ici i) :
    Space.pb (π i) f ⟶ (s.baseChange f).obj a :=
  Space.pb.lift (Space.pb.fst _ _ ≫ π a.val) (Space.pb.snd _ _)
    (by rw [Category.assoc, h.comm, Space.pb.condition])

set_option backward.isDefEq.respectTransparency.types false in
lemma baseChange (h : s.IsLimit π) (f : Z ⟶ s.obj i) :
    (s.baseChange f).IsLimit (h.baseChangeProj f) where
  comm e := Space.hom_ext fun _ x => Subtype.ext (Prod.ext
    (congrArg (·.app x.val.1) (h.comm e)) rfl)
  lift x hx := by
    obtain ⟨y, hy⟩ := (h.tail i).lift (fun j => (x j).val.1)
      (fun e => congrArg (·.val.1) (hx e))
    let a : Set.Ici i := ⟨i, le_rfl⟩
    have compat : (π i).app y = f.app (x a).val.2 := by
      rw [← (x a).property, ← hy, ← Space.comp_app, h.comm]
    refine ⟨⟨⟨y, (x a).val.2⟩, compat⟩, fun j => Subtype.ext (Prod.ext (hy j) ?_)⟩
    exact (congrArg (·.val.2) (hx (show a ≤ j from j.property))).symm
  uniq x y e := Subtype.ext (Prod.ext
    ((h.tail i).uniq _ _ fun j => congrArg (·.val.1) (e j))
    (congrArg (·.val.2) (e ⟨i, le_rfl⟩)))

end IsLimit
end OAI.NumberTheory.Langlands.AG.InvSystem
