module
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Defs
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Kinds

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05

/-- Raw data of a two-kind real tensor grid on all faces. -/
structure World (T : Tower) (C : Sheet) extends PadGrid T C where
  k : Kinds
  pool : Set ℕ

namespace World

variable {T : Tower} {C : Sheet} (W : World T C)

/-- Object at axes, face and width. -/
abbrev X (s : Finset ℕ) : Face → HMat ℕ → C.Ob := (W.grid s).X

/-- Axes in the pool. -/
abbrev Has (s : Finset ℕ) : Prop := ↑s ⊆ W.pool

/-- Axes in the pool, containing the base axes s. -/
structure Above (s t : Finset ℕ) : Prop where
  has : W.Has t
  sub : s ⊆ t

abbrev Valid (s : Finset ℕ) : HMat ℕ → Prop := W.k.Valid s true

abbrev Step (s : Finset ℕ) : Wall ℤ → Prop := (W.k.dom s true).Step

abbrev IsFace (s : Finset ℕ) : Face → Prop := (W.k.dom s true).IsFace

/-- Range of tests: which axes, and within these axes which fresh part.
Test all faces supported on the fresh part, at all widths.
See `all` and `over`. -/
structure Scope where
  axes : Finset ℕ → Prop
  tail : Finset ℕ → Finset ℕ

/-- All axes in pool; all faces there (including real thicknesses). -/
abbrev all : Scope where
  axes := W.Has
  tail t := t

/-- Axes above s; all faces on the fresh part. -/
abbrev over (s : Finset ℕ) : Scope where
  axes := W.Above s
  tail t := t \ s

/-- An evaluation within scope. -/
structure On (r : Scope) (t : Finset ℕ) (F : Face) (A : HMat ℕ) : Prop where
  axes : r.axes t
  face : W.IsFace (r.tail t) F
  valid : W.Valid t A

/-- An evaluation on axes in pool. -/
abbrev At := W.On W.all

/-- An evaluation over s. -/
abbrev Test (s : Finset ℕ) := W.On (W.over s)

/-- Grid domain at level t of the scope.
Laws only required when `r.axes t`. -/
abbrev domain (r : Scope) (t : Finset ℕ) : GridDom where
  toWallDom := W.k.dom t true
  Allows := W.k.Allows t
  Node := W.IsFace (r.tail t)

/-- Domain with all faces. -/
abbrev dom := W.domain W.all

/-- Domain with faces only on axes fresh over s. -/
abbrev fresh (s : Finset ℕ) := W.domain (W.over s)

variable {W} {s t : Finset ℕ} {F : Face} {A : HMat ℕ}

theorem On.above (h : W.Test s t F A) : W.Above s t := h.axes

theorem Has.refl (h : W.Has s) : W.Above s s := ⟨h, le_rfl⟩

@[simp] theorem has_empty : W.Has ∅ := by simp [Has]

@[simp] theorem has_union : W.Has (s ∪ t) ↔ W.Has s ∧ W.Has t := by simp [Has]

theorem Has.union (h : W.Has s) (h' : W.Has t) : W.Has (s ∪ t) :=
  has_union.mpr ⟨h, h'⟩

theorem Has.subset (h : W.Has t) (hs : s ⊆ t) : W.Has s :=
  Set.Subset.trans (by simpa using hs) h

theorem Above.base (h : W.Above s t) : W.Has s := h.has.subset h.sub

variable {u : Finset ℕ}

theorem Above.weaken (h : W.Above t u) (hs : s ⊆ t) : W.Above s u :=
  ⟨h.has, hs.trans h.sub⟩

theorem Above.trans (h : W.Above s t) (g : W.Above t u) : W.Above s u :=
  g.weaken h.sub

theorem Above.union (h : W.Above s t) (g : W.Has u) : W.Above s (t ∪ u) :=
  ⟨h.has.union g, h.sub.trans Finset.subset_union_left⟩

@[simp] theorem axes_all : W.all.axes = W.Has := rfl
@[simp] theorem tail_all : W.all.tail t = t := rfl
@[simp] theorem axes_over : (W.over s).axes = W.Above s := rfl
@[simp] theorem tail_over : (W.over s).tail t = t \ s := rfl

theorem over_empty (W : World T C) : W.over ∅ = W.all := by
  unfold over all
  congr 1
  · funext t
    exact propext ⟨Above.has, fun h => ⟨h, Finset.empty_subset _⟩⟩
  · simp

end World

end OAI.NumberTheory.BSD.RADCOM.C05
