module
public import OAI.NumberTheory.BSD.RADCOM.C05.Post.WorldBasic
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Restrict

/-! Real two-kind domains, all faces or just empty. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05.Generation

open Sheet
open scoped Classical

/-- Wall domain. -/
abbrev wd (k : Kinds) (s : Finset ℕ) := k.dom s true

/-- Grid domain. -/
abbrev gd (k : Kinds) (s : Finset ℕ) : GridDom where
  toWallDom := wd k s
  Allows := k.Allows s
  Node := (wd k s).IsFace

/-- Empty-face restriction. -/
abbrev floorD (k : Kinds) (s : Finset ℕ) : GridDom :=
  { gd k s with Node := (· = ∅) }

variable {k : Kinds} {s t : Finset ℕ}

theorem wd_closed : (wd k s).Closed := k.dom_closed s true

theorem marked : (wd k s).MarkClosed (k.Allows s) where
  zero := .zero
  add := Kinds.Allows.add
  valid := Kinds.Valid.add_mark

theorem closed : (gd k s).Closed :=
  ⟨wd_closed, Kinds.Allows.zero, Kinds.Allows.add, Kinds.Valid.add_mark⟩

theorem floor_closed : (floorD k s).Closed :=
  ⟨wd_closed, Kinds.Allows.zero, Kinds.Allows.add, Kinds.Valid.add_mark⟩

theorem empty : (wd k s).IsFace ∅ := (wd k s).isFace_empty

theorem floor_le : floorD k s ≤ gd k s :=
  ⟨show wd k s ≤ wd k s from le_rfl, fun a => a,
    fun (e : _ = ∅) => e.symm ▸ empty⟩

theorem gd_mono (h : s ⊆ t) : gd k s ≤ gd k t :=
  ⟨k.dom_mono true h, fun a => a.mono h, fun a => a.kmono h⟩

end OAI.NumberTheory.BSD.RADCOM.C05.Generation
