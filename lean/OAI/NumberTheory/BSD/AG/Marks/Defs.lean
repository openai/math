module

public import OAI.NumberTheory.BSD.AG.Marks.Encode
public import OAI.NumberTheory.BSD.AG.Grade.Defs

noncomputable section

namespace OAI.NumberTheory.BSD

-- For performance of `Module Kalg` synthesis: trying restriction of
-- scalars from ℂ first can cause large failed searches.
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

open RankCircuits.EC (Geo)
open AG

public section

/-- The subspace of sections. We take it to be zero outside the width group
`RawWidth t`. This convention simplifies the algebra, e.g., we can multiply
sections without requiring the arguments carry validity proofs. -/
def sections (E : Geo) (t : Bool) (W : Width) : Submodule Kalg MarkVal := by
  classical
  exact if RawWidth t W then
    realized (stage.line E Kalg.I t W.exists_in.choose W) else ⊥

theorem sections_seed (E : Geo) {t : Bool} {W : Width} (h : RawWidth t W) :
    ∃ J, W.In J ∧ realized (stage.line E Kalg.I t J W) = sections E t W :=
  ⟨_, W.exists_in.choose_spec, by simp [sections, h]⟩

theorem sections_of_not_raw (E : Geo) {t : Bool} {W : Width} (h : ¬RawWidth t W) :
    sections E t W = ⊥ := by simp [sections, h]

theorem raw_of_mem_sections {E : Geo} {t : Bool} {W : Width} {s : MarkVal}
    (hs : s ∈ sections E t W) (hne : s ≠ 0) : RawWidth t W := by
  by_contra h
  rw [sections_of_not_raw E h] at hs
  exact hne (Submodule.mem_bot _ |>.mp hs)

abbrev marks (E : Geo) := sections E true

@[expose] def AG.MarkConstruction.rowAxis (c : Color) : Axis := ⟨c, false, 0⟩

open AG.MarkConstruction

/-- A unary section read along a row. Used in construction of `rowZ` etc.;
for API see the `rowZ`, `rowX`, `rowY` lemmas in `API` and `Bridge`. -/
@[expose] def AG.MarkConstruction.onRow (E : Geo) (c : Color) (x : MarkRow)
    (L : Line (Curve (c.geo E))) (s : Val (Curve (c.geo E))) : MarkVal :=
  let i := rowAxis c
  let f := stage.coord E Kalg false {i} i
  pullM (FMat.rowAt i x) (encode (L.pull f) (f.val s))

/-- The weighted-coordinate Z-section read on a row. -/
def rowZ (E : Geo) (c : Color) (x : MarkRow) : MarkVal :=
  onRow E c x (Curve.θ (c.geo E)) (Curve.Z _)

/-- The weighted-coordinate X-section read on a row. -/
def rowX (E : Geo) (c : Color) (x : MarkRow) : MarkVal :=
  onRow E c x (2 • Curve.θ (c.geo E)) (Curve.X _)

/-- The weighted-coordinate Y-section read on a row. -/
def rowY (E : Geo) (c : Color) (x : MarkRow) : MarkVal :=
  onRow E c x (3 • Curve.θ (c.geo E)) (Curve.Y _)

theorem rowZ_seed (E : Geo) (c : Color) (x : MarkRow) :
    rowZ E c x = onRow E c x (Curve.θ (c.geo E)) (Curve.Z _) := by rfl

theorem rowX_seed (E : Geo) (c : Color) (x : MarkRow) :
    rowX E c x = onRow E c x (2 • Curve.θ (c.geo E)) (Curve.X _) := by rfl

theorem rowY_seed (E : Geo) (c : Color) (x : MarkRow) :
    rowY E c x = onRow E c x (3 • Curve.θ (c.geo E)) (Curve.Y _) := by rfl

@[expose] def markZ (E : Geo) (i : Axis) : MarkVal := rowZ E i.color i.row
@[expose] def markX (E : Geo) (i : Axis) : MarkVal := rowX E i.color i.row
@[expose] def markY (E : Geo) (i : Axis) : MarkVal := rowY E i.color i.row

end
end OAI.NumberTheory.BSD
