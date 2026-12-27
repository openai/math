module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TCell.Raw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CellGauge

/-!
# Dressed cells

A cell with context, support set, and concrete gauge. The gauge may be chosen
for quantitative control in a family. The default gauge is arbitrary; comparison
of gauges canonical via the chosen isomorphisms to the default presentation.

`support` is a set of test axes. For valid dressed cells it's finite, contained
in the model's axis supply, and contains the cell's geometry. Presentation support
is in the palette `C.R.palette.live` at the **spread** of this set.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 SharedCat

open Log _root_.CategoryTheory CategoryTheory

/-- Ring support associated to the set of test axes (using model spread). -/
abbrev Context.inBlock (C : Context) (s : Set ℝ) : Subring C.R.A :=
  C.R.palette.live (C.model.spread s)

theorem Context.inBlock_mono (C : Context) {s t : Set ℝ} (h : s ⊆ t) :
    C.inBlock s ≤ C.inBlock t :=
  C.R.palette.live.mono (C.model.spread_mono h)

/-- Good cell on the indicated axes. -/
structure TCell.Good (x : TCell) (C : Context) (s : Set ℝ) : Prop where
  block : C.Block s
  fits : x.Fits C.R.ref s
  ready : x.Ready C s
  over : (x.raw C s).over (C.inBlock s)

@[ext]
structure Dress (C : Context) where
  cell : TCell
  support : Set ℝ
  basis : Gauge (cell.raw C support)

namespace Dress

variable {C : Context} (X : Dress C)

/-- Underlying projective in the chosen gauge. -/
abbrev raw := X.basis.raw

/-- Test for validity. -/
structure Valid : Prop where
  good : X.cell.Good C X.support
  basis : X.basis.Over (C.inBlock X.support)

/-- Change the gauge. -/
@[instance_reducible] def regauge (g : Gauge X.raw) : Dress C :=
  { X with basis := X.basis.trans g }


@[simp] lemma regauge_cell (g : Gauge X.raw) : (X.regauge g).cell = X.cell := rfl

@[simp] lemma regauge_support (g : Gauge X.raw) : (X.regauge g).support = X.support := rfl

@[simp] lemma regauge_raw (g : Gauge X.raw) : (X.regauge g).raw = g.raw := rfl

variable {X}

lemma Valid.regauge (h : X.Valid) {g : Gauge X.raw} (hg : g.Over (C.inBlock X.support)) :
    (X.regauge g).Valid :=
  ⟨h.good, h.basis.trans hg⟩

lemma Valid.over (h : X.Valid) : X.raw.over (C.inBlock X.support) := h.basis.raw

lemma Valid.block (h : X.Valid) : C.Block X.support := h.good.block

end Dress

namespace TCell

variable (x : TCell) (C : Context) (s : Set ℝ)

/-- Default arbitrary gauge. -/
@[instance_reducible] def dress : Dress C := ⟨x,s,Gauge.id _⟩

@[simp] lemma dress_cell : (x.dress C s).cell = x := rfl

@[simp] lemma dress_support : (x.dress C s).support = s := rfl

@[simp] lemma dress_raw : (x.dress C s).raw = x.raw C s := rfl

lemma Good.valid {x : TCell} {C : Context} {s : Set ℝ} (h : x.Good C s) :
    (x.dress C s).Valid :=
  ⟨h, Gauge.over_id h.over⟩

@[simp] lemma valid_dress_iff : (x.dress C s).Valid ↔ x.Good C s :=
  ⟨fun h => h.good, Good.valid⟩

end TCell
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
