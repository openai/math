module
public import OAI.NumberTheory.BSD.RADCOM.C05.Post.Active
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Restrict

/-!
# Extra room for faces

When testing mixed differences we enlarge the set of fresh faces:
each carrier extends to this larger grid (though matrices needn't).
In particular we can cut along a wall whose direction isn't on fresh
axes, as long as it is independent modulo base axes.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05.World

open scoped Classical

variable {T : Tower} {C : Sheet} (W : World T C)

/-- Compatibility with all faces on base axes. -/
structure Room (s t : Finset ℕ) (F : Face) : Prop where
  union {G} : W.IsFace s G → W.IsFace t (G ∪ F)
  disjoint {G} : W.IsFace s G → Disjoint G F

/-- Larger domain than fresh faces. -/
abbrev room (s t : Finset ℕ) : GridDom :=
  { W.dom t with Node := W.Room s t }

theorem room_closed (s t) : (W.room s t).Closed where
  wall := (W.dom_closed t).wall
  zero := (W.dom_closed t).zero
  add := (W.dom_closed t).add
  valid_add := (W.dom_closed t).valid_add


variable {W} {s t : Finset ℕ} {F G : Face} {A : HMat ℕ} {p : Wall ℤ}

theorem Room.face (h : W.Room s t F) : W.IsFace t F := by
  simpa using h.union (WallDom.isFace_empty _)

theorem Room.of_fresh (le : s ⊆ t) (hf : W.IsFace (t \ s) F) :
    W.Room s t F :=
  ⟨fun hg => hg.kplug hf le, fun hg => hg.kdisjoint hf Finset.disjoint_sdiff⟩

theorem Room.empty (le : s ⊆ t) : W.Room s t ∅ :=
  of_fresh le (WallDom.isFace_empty _)

theorem fresh_le_room (W : World T C) (le : s ⊆ t) :
    W.fresh s t ≤ W.room s t :=
  ⟨le_refl (W.k.dom t true), id, Room.of_fresh le⟩

theorem On.room (h : W.Test s t F A) : W.Room s t F :=
  Room.of_fresh h.above.sub h.face

theorem On.freeze_room (h : W.At s F A) (le : s ⊆ t) :
    (W.room s t).Freeze F A (W.dom t) where
  node g := g.union h.face
  valid b := (h.valid.mono le).add b
  step := id
  allows := id

/-- Base rows. -/
abbrev rows (s : Finset ℕ) : Submodule ℝ (QRow ℕ) :=
  (HMat.diagId s).mat.rowSpace

theorem Room.space (h : W.Room s t F) (hg : W.IsFace s G) :
    (Face.cost (G ∪ F)).mat.rowSpace ≤ rows s ⊔ F.cost.mat.rowSpace := by
  rw [(h.union hg).rowSpace_cost, Finset.sup_union, ← hg.rowSpace_cost, ← h.face.rowSpace_cost]
  exact sup_le_sup (QMat.rowLE_iff_space_le.mp hg.kvalid.rowLE_diagId) le_rfl


theorem Room.insert (h : W.Room s t F) (hp : W.Step t p) (ht : 0 < p.t)
    (hv : p.v ∉ rows s ⊔ F.cost.mat.rowSpace) :
    W.Room s t (insert p F) ∧ p ∉ F := by
  have e {G} (hg : W.IsFace s G) :
      ¬ p.v.RowLE (Face.cost (G ∪ F)).mat :=
    fun r => hv (h.space hg (QMat.rowLE_iff_mem.mp r))
  refine ⟨⟨?_, ?_⟩, h.face.notMem (by simpa using e (WallDom.isFace_empty _))⟩
  · intro G hg
    rw [Finset.union_insert]
    exact (h.union hg).addWall hp ht (e hg)
  · intro G hg
    have ne := (h.union hg).notMem (e hg)
    exact Finset.disjoint_insert_right.mpr
      ⟨fun x => ne (Finset.mem_union_left _ x), h.disjoint hg⟩

theorem Room.one (le : s ⊆ t) (hp : W.Step t p) (ht : 0 < p.t)
    (hv : p.v ∉ rows s) : W.Room s t ({p}) :=
  ((Room.empty le).insert hp ht (by simpa)).1

theorem Room.second (h : W.Room s t ({p})) {q} (hq : W.Step t q) (ht : 0 < q.t)
    (hv : q.v ∉ rows s ⊔ p.v.rowSpace) :
    W.Room s t ({q,p}) ∧ q ∉ ({p} : Face) :=
  h.insert hq ht (by rw [h.face.rowSpace_cost, Finset.sup_singleton]; exact hv)

end OAI.NumberTheory.BSD.RADCOM.C05.World
