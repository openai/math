module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Presentation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Box.Physical
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Box.Fast
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Box.Glue
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CellDress
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Certificate

/-!
# Scalar rectangles on test axes

Underlying raw functor of the scalar frame for plain rectangle cells.
By construction from physical rectangles it already has the strict
gauge estimates, physical support even before spreading, and precise
entry formulas for external products.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P2.Box
open Log

variable {I J : Type} {P : Type*} {r : P} {D E F : Box I r}

theorem Glue.onAxes (h : Glue D E F) (e : I ↪ J) :
    Glue (D.onAxes e) (E.onAxes e) (F.onAxes e) := by
  intro j
  by_cases hj : j ∈ Set.range e
  · obtain ⟨i,rfl⟩ := hj
    simpa using h i
  · simp [onAxes_off _ _ hj]

theorem Glue.physical {D E F : Box ℝ r} (h : Glue D E F) :
    Glue D.physical E.physical F.physical := h.onAxes _

variable [AddCommGroup P] [Lattice P] [Mass P ℝ]
variable {α : Type} {b : Budget α}

theorem Fast.onAxes {D : α → Box I r} (h : Fast b D) (e : α → I ↪ J) :
    Fast b (fun i => (D i).onAxes (e i)) where
  size := h.size.congr fun i => by simp [Set.ncard_image_of_injective _ (e i).injective]
  width := by
    obtain ⟨f,hf,le⟩ := h.width
    refine ⟨_,hf.max (.const _ _ (mass r)),fun i j => ?_⟩
    by_cases hj : j ∈ Set.range (e i)
    · obtain ⟨k,rfl⟩ := hj
      simpa using (le i k).trans (le_max_left _ (mass r))
    · rw [onAxes_off _ _ hj]; exact le_max_right ..

theorem Fast.physical {D : α → Box ℝ r} (h : Fast b D) :
    Fast b (fun i => (D i).physical) := h.onAxes _

end BSD.P2.Box

namespace BSD.P4.Context
open P2 Log
variable (C : Context)

/-- Plain rectangle projectives on test axes. -/
@[instance_reducible] def specs : C.R.Rect ⥤ Raw C.R.A where
  obj D := C.R.rectW.obj D.physical
  map f := Box.inc C.R.rectW (Box.physical_mono f.le)
  map_id _ := Box.inc_id ..
  map_comp f g := (Box.inc_trans _ (Box.physical_mono f.le) (Box.physical_mono g.le)).symm

variable {D E : C.R.Rect}

theorem specs_over (D : C.R.Rect) :
    (C.specs.obj D).over (C.R.palette.live D.live) :=
  C.R.supported.obj _ (Box.live_physical _).le

theorem specs_inc_over (h : D ≤ E) :
    (Box.inc C.specs h).over (C.R.palette.live (D.live ∪ E.live)) :=
  C.R.supported.map (Box.physical_mono h)
    ((Box.live_physical _).le.trans (physical_mono Set.subset_union_left))
    ((Box.live_physical _).le.trans (physical_mono Set.subset_union_right))

section
variable {α : Type} {b : Budget α} {D E : α → C.R.Rect}

theorem specs_good (hd : Box.Fast b D) :
    C.R.plot.Good b (fun i => (C.specs.obj (D i)).proj) :=
  C.R.quick.obj hd.physical

theorem specs_inc_good (hd : Box.Fast b D) (he : Box.Fast b E) (h : ∀ i, D i ≤ E i) :
    C.R.plot.Good b (fun i => (Box.inc C.specs (h i)).matrix) :=
  C.R.quick.map hd.physical he.physical (fun i => Box.physical_mono (h i))

end

theorem specs_isZero {i} (h : (D i).width ≤ 0) : Limits.IsZero (C.specs.obj D) :=
  C.R.rectW_isZero (D := D.physical) (i := realAxis i) (by simpa using h)

theorem specs_glue_proj {F} (h : D.Glue E F) (i j k l) :
    (C.specs.obj F).proj (h.physical.pair i j) (h.physical.pair k l) =
      (C.specs.obj D).proj i k * (C.specs.obj E).proj j l :=
  C.R.rep.entry_glue_obj ..


theorem specs_glue_inc {F D' E' F'} (h : D.Glue E F) (h' : Box.Glue D' E' F')
    (d : D ≤ D') (e : E ≤ E') (dis : Disjoint (D.live ∪ D'.live) (E.live ∪ E'.live))
    (i j k l) :
    (Box.inc C.specs (h.mono h' d e)).matrix (h'.physical.pair i j) (h.physical.pair k l) =
      (Box.inc C.specs d).matrix i k * (Box.inc C.specs e).matrix j l :=
  C.R.rep.entry_glue_inc h.physical h'.physical (Box.physical_mono d) (Box.physical_mono e)
    (by simp only [Box.live_physical, ← physical_union]; exact physical_disjoint dis) ..

@[instance_reducible] def specs_base_unique : Unique (C.specs.obj Box.base).shape := by
  change Unique (Box.Index ((Box.base : C.R.Rect).onAxes realAxis))
  rw [Box.onAxes_base]
  infer_instance

theorem specs_base_proj (i j) : (C.specs.obj Box.base).proj i j = 1 := by
  revert i j
  change ∀ i j, (C.R.rectW.obj (Box.base.onAxes realAxis)).proj i j = 1
  rw [Box.onAxes_base]
  exact C.R.rep.entry_base

/-- Nonnegative rectangle usable in a plain cell. -/
structure Plain (D : C.R.Rect) : Prop where
  live : D.live ⊆ C.model.axes
  width : ∀ i, 0 ≤ (D i).width

variable {C}
namespace Plain

theorem base : C.Plain Box.base :=
  ⟨by simp, fun _ => (Box.ref_pos C.R.ref).le⟩

theorem block (h : C.Plain D) : C.Block D.live := ⟨D.finite_live,h.live⟩

theorem glue {F} (hd : C.Plain D) (he : C.Plain E) (h : D.Glue E F) :
    C.Plain F where
  live := h.live.le.trans (Set.union_subset hd.live he.live)
  width i := by
    rcases h i with ⟨e,-⟩ | ⟨e,-⟩
    · rw [e]; exact hd.width i
    · rw [e]; exact he.width i

theorem of_glue_left {F} (hf : C.Plain F) (h : D.Glue E F) :
    C.Plain D where
  live := Set.subset_union_left.trans (h.live.ge.trans hf.live)
  width i := by
    rcases h i with ⟨e,-⟩ | ⟨-,e⟩
    · rw [← e]; exact hf.width i
    · rw [e]; exact (Box.ref_pos C.R.ref).le

end Plain

variable (C)

/-- The cell for a plain rectangle. -/
abbrev plainCell (D : C.R.Rect) : TCell :=
  ⟨1,0,LegTwist.rectangle D⟩

end BSD.P4.Context

namespace BSD.P4
open Log

variable {C : Context} {R : Type*} [Ring R]

/-- Gauge in a specified shape. -/
abbrev GaugeAs (X Y : Raw R) := (X ⟶ Y) × (Y ⟶ X)

abbrev Dress.as (x : TCell) (s : Set ℝ) {Y : Raw C.R.A}
    (g : GaugeAs (x.raw C s) Y) : Dress C :=
  ⟨x,s,⟨Y,g.1,g.2⟩⟩

variable (C)

abbrev Context.PlainGauge (D : C.R.Rect) :=
  GaugeAs ((C.plainCell D).raw C D.live) (C.specs.obj D)

end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
