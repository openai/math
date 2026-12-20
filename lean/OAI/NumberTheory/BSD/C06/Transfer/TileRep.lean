module
public import OAI.NumberTheory.BSD.C06.Transfer.Tile
public import OAI.NumberTheory.BSD.C04.Wall.Defs

/-!
# Raw tile representations

A representation gives in particular a wall action at each set of axes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD
open ShaFiniteness ShaFiniteness.Stage
open scoped GOp

structure TileRep (R : Type) [CommRing R] [StarRing R] [TrivialStar R]
    [Preorder R] [IsOrderedAddMonoid R] (C : Stage) where
  obj : Tile R → C.Obj
  map {a b : Tile R} : a.Edge b → (obj a ⟶ₒ obj b)
  map_id (a) : map a.id = (obj a).id
  map_comp {a b c : Tile R} (g : b.Edge c) (f : a.Edge b) :
    map (g.comp f) = map g ∘ₒ map f

namespace TileRep
variable {R : Type} {C : Stage}

section
variable [CommRing R] [StarRing R] [TrivialStar R] [Preorder R] [IsOrderedAddMonoid R]
variable (F : TileRep R C) {ι κ : Type} [Finite ι] [Finite κ]

attribute [simp] map_id map_comp

def perm (a b : Tile R) (e : a.ι ≃ b.ι) (h : a.A.reindex e = b.A) : F.obj a ≅ₒ F.obj b where
  hom := F.map (Tile.perm a b e h)
  bijective := by
    let g := F.map (Tile.perm b a e.symm (Tile.reindex_symm h))
    have l : g ∘ₒ F.map (Tile.perm a b e h) = (F.obj a).id := by
      rw [← F.map_comp, Tile.perm_symm_perm, F.map_id]
    have r : F.map (Tile.perm a b e h) ∘ₒ g = (F.obj b).id := by
      rw [← F.map_comp, Tile.perm_perm_symm, F.map_id]
    have hl : Function.LeftInverse g (F.map (Tile.perm a b e h)) := DFunLike.congr_fun l
    exact ⟨hl.injective, fun x => ⟨g x, DFunLike.congr_fun r x⟩⟩

theorem perm_hom (a b : Tile R) (e h) :
    (F.perm a b e h).hom = F.map (Tile.perm a b e h) := rfl

def reindex (e : ι ≃ κ) {A : Herm ι R} {B : Herm κ R} (h : A.reindex e = B) :
    F.obj A.tile ≅ₒ F.obj B.tile :=
  F.perm _ _ e h

theorem reindex_hom (e : ι ≃ κ) {A : Herm ι R} {B : Herm κ R} (h : A.reindex e = B) :
    (F.reindex e h).hom = F.map (Tile.reindex e h) := rfl

@[implicit_reducible] def atWidth (A : Herm ι R) : C.Obj := F.obj A.tile

def op (p : WallPos ι R) : GOp (F.atWidth (ι := ι)) F.atWidth :=
  GOp.create (WallPos.weight p) fun _ _ h => F.map (Tile.wall p h)

@[simp] theorem op_deg (p : WallPos ι R) : (F.op p).deg = WallPos.weight p := rfl

theorem op_run (p : WallPos ι R) {A B} (h : A + WallPos.weight p = B) :
    (F.op p).run A B = F.map (Tile.wall p h) :=
  GOp.run_create _ _ h

def wall (ι : Type) [Finite ι] :
    WallAct WallPos.weight (F.atWidth (ι := ι)) where
  op := F.op
  deg := F.op_deg
  zero := by
    apply GOp.ext_on (by simp)
    intro A B h
    rw [op_deg] at h
    have hAB : A = B := by simpa using h
    subst hAB
    rw [F.op_run _ h, GOp.run_one]
    exact F.map_id _
  add p q := by
    rw [add_comm]
    apply GOp.ext_on (by simp)
    intro A B h
    rw [op_deg] at h
    have hq : A + (F.op q).deg = A + WallPos.weight q := rfl
    have hp : A + WallPos.weight q + WallPos.weight p = B := by
      rwa [add_assoc, ← map_add]
    rw [GOp.run_mul_right _ _ hq, F.op_run _ h, F.op_run _ hp, F.op_run _ rfl,
      ← F.map_comp, Tile.wall_add q p _ _ h]

theorem wall_run (p : WallPos ι R) {A B} (h : A + WallPos.weight p = B) :
    (F.wall ι p).run A B = F.map (Tile.wall p h) :=
  F.op_run p h


theorem reindex_wall (e : ι ≃ κ) {A B : Herm ι R} {A' B' : Herm κ R}
    (hA : A.reindex e = A') (hB : B.reindex e = B') (p : WallPos ι R) :
    (F.reindex e hB).hom ∘ₒ (F.wall ι p).run A B =
      (F.wall κ (WallPos.pad e.toEmbedding p)).run A' B' ∘ₒ (F.reindex e hA).hom := by
  have h : A' + WallPos.weight (WallPos.pad e.toEmbedding p) = B' ↔
      A + WallPos.weight p = B := by
    rw [WallPos.weight_pad, ← hA, ← hB, ← Herm.pad_equiv, ← Herm.pad_equiv, ← Herm.pad_add]
    exact (Herm.pad_injective _).eq_iff
  by_cases hab : A + WallPos.weight p = B
  · rw [F.wall_run _ hab, F.wall_run _ (h.mpr hab), F.reindex_hom, F.reindex_hom,
      ← F.map_comp, ← F.map_comp]
    refine congrArg F.map (Tile.Edge.ext rfl ?_)
    rw [Tile.Edge.comp_w, Tile.Edge.comp_w, Tile.reindex_w, Tile.reindex_w, map_zero, add_zero,
      zero_add]
    rfl
  · rw [GOp.off _ (by rw [WallAct.deg]; exact hab),
        GOp.off _ (by rw [WallAct.deg]; exact h.not.mpr hab)]
    ext; simp

end


variable [Field R] [LinearOrder R] [IsStrictOrderedRing R] [StarRing R] [TrivialStar R]

def Triangle (F : TileRep R C) : Prop :=
  ∀ (ι : Type) [Finite ι], (F.wall ι).Triangle

variable [Algebra R ℝ]

/-- A functor of tiles defining a wall system. -/
structure Valid (F : TileRep R C) (c : ℝ) : Prop where
  vol (a : Tile R) : (F.obj a).vol = c * algebraMap R ℝ a.A.delta
  cover (ι : Type) [Finite ι] : (F.wall ι).Cover

@[implicit_reducible] def Valid.sys {F : TileRep R C} {c : ℝ} (h : F.Valid c)
    (ι : Type) [Finite ι] : WallSys ι R C c where
  obj := F.atWidth
  D := F.wall ι
  vol A := h.vol A.tile
  cover := h.cover ι

end TileRep
end OAI.NumberTheory.BSD
