module

public import OAI.NumberTheory.Langlands.AG.InvSystem.System

/-! # The universal property and cofinality -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AG.InvSystem

open CategoryTheory

variable {k : Type} [CommRing k] {ι : Type} [Preorder ι]

variable {s : InvSystem k ι} {X : Space k} {π : (i : ι) → X ⟶ s.obj i}

namespace IsLimit

lemma hom_ext (h : s.IsLimit π) {Y : Space k} {f g : Y ⟶ X}
    (e : ∀ i, f ≫ π i = g ≫ π i) : f = g :=
  Space.hom_ext fun _ y => h.uniq _ _ (fun i => congrArg (·.app y) (e i))

lemma lift_hom (h : s.IsLimit π) {Y : Space k} (g : (i : ι) → Y ⟶ s.obj i)
    (hg : ∀ {i j} (e : i ≤ j), g j ≫ s.map e = g i) :
    ∃ f : Y ⟶ X, ∀ i, f ≫ π i = g i := by
  choose f hf using fun (A : _) (y : Y A) =>
    h.lift (fun i => (g i).app y) (fun e => congrArg (·.app y) (hg e))
  exact ⟨⟨fun y => f _ y, fun φ y => h.uniq _ _ (fun i => by simp [hf])⟩,
    fun i => Space.hom_ext fun _ y => hf _ y i⟩

lemma exists_iso (h : s.IsLimit π) {Y : Space k} {q : (i : ι) → Y ⟶ s.obj i}
    (hq : s.IsLimit q) : ∃ e : X ≅ Y, ∀ i, e.hom ≫ q i = π i := by
  obtain ⟨f, hf⟩ := hq.lift_hom π h.comm
  obtain ⟨g, hg⟩ := h.lift_hom q hq.comm
  exact ⟨⟨f, g, h.hom_ext (by simp [hf, hg]), hq.hom_ext (by simp [hf, hg])⟩, hf⟩

set_option backward.isDefEq.respectTransparency.types false in
lemma reindex (h : s.IsLimit π) {J : Type} [Preorder J] [IsDirectedOrder J]
    {f : J → ι} (hf : Monotone f) (cof : ∀ i, ∃ j, i ≤ f j) :
    (s.reindex hf).IsLimit (fun j => π (f j)) where
  comm e := h.comm (hf e)
  lift x hx := by
    choose j hj using cof
    let y i := (s.map (hj i)).app (x (j i))
    have aux (i b) (hib : i ≤ f b) : (s.map hib).app (x b) = y i := by
      obtain ⟨a, hb, ha⟩ := exists_ge_ge b (j i)
      have hx' {b} (e : b ≤ a) : (s.map (hf e)).app (x a) = x b := hx e
      unfold y
      rw [← hx' hb, ← hx' ha, ← Space.comp_app, ← Space.comp_app, s.map_trans, s.map_trans]
    have hy {i i'} (e : i ≤ i') : (s.map e).app (y i') = y i := by
      rw [← aux i' (j i') (hj _), ← Space.comp_app, s.map_trans, aux]
    obtain ⟨z, hz⟩ := h.lift y hy
    exact ⟨z, fun b => by rw [hz, ← aux (f b) b le_rfl, s.map_refl]; rfl⟩
  uniq x y e := h.uniq _ _ fun i => by
    obtain ⟨j, hij⟩ := cof i
    rw [← h.comm hij, Space.comp_app, Space.comp_app, e]

end IsLimit

/-- Restrict to indices above `i`. -/
abbrev tail (s : InvSystem k ι) (i : ι) : InvSystem k (Set.Ici i) :=
  s.reindex (f := Subtype.val) fun _ _ e => e

scoped instance [IsDirectedOrder ι] (i : ι) : IsDirectedOrder (Set.Ici i) :=
  ⟨fun a b => by
    obtain ⟨c, ha, hb⟩ := exists_ge_ge a.val b.val
    exact ⟨⟨c, le_trans a.property ha⟩, ha, hb⟩⟩

lemma IsLimit.tail [IsDirectedOrder ι] (h : s.IsLimit π) (i : ι) :
    (s.tail i).IsLimit (fun j => π j.val) := by
  apply h.reindex
  intro a
  obtain ⟨j, hj, hj'⟩ := exists_ge_ge i a
  exact ⟨⟨j, hj⟩, hj'⟩

end OAI.NumberTheory.Langlands.AG.InvSystem
