module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Slots.Basic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.InterpolationLabel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.SharpDefs
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.PortProfile

/-!
# Slots of a labeled tape

`l.slots` is the slot system of a phase label in its ambient arithmetic.
`l.eval` the evaluation map from the tape at nonnegative width.
Correctness API under `l.HasSlots`.

The scope `l.SlotOK w f` is firm and (broad width or fitting in a box).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

open FundamentalCurve
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G] (l : t.Label G)

/-- Firm profile, at broad width or in a short box. -/
structure SlotOK (w : ℝ) (f : Profile G) : Prop extends Jet.Firm l f where
  fits : f.mass < w ∨ ∃ B : Box L, f ≤ B.profile

/-- Data to present the ambient slot system (ignore `raw.OK`, `raw.uses`, `raw.mult`). -/
structure SlotData (l : t.Label G) where
  raw : Slots R G
  eval (w : ℝ) (f) : Mor (t.T w).obj (raw.slot w f).obj
  boxMap (B : Box L) (w : ℝ) (f) : Mor (t.S B w).obj (raw.slot w f).obj

/-- Correctness of the slot system of a label. Apply when
`S.OK` agrees with `SlotOK`, `S.mult` and `S.uses` with those of `t`. -/
structure SlotValid (S : Slots R G)
    (ev : ∀ w f, Mor (t.T w).obj (S.slot w f).obj)
    (boxMap : ∀ B w f, Mor (t.S B w).obj (S.slot w f).obj) : Prop
    extends S.Valid where
  eval_ker {w f} : S.OK w f → 0 ≤ w → (ev w f).ker = (t.T w).sat (l.kernel w f)
  eval_epic {w f} : S.OK w f → f.mass < w → (ev w f).Epic
  eval_res {w a b} : S.GOK w a b → 0 ≤ w → ev w b ≫ₐ S.res w b a = ev w a
  eval_rad {p u w f} : p ∈ t.uses → S.OK u f → 0 ≤ u → u ≤ w →
    ev u f ≫ₐ S.rad p u w f = t.radT p u w ≫ₐ ev w f
  sharp {p u w f} : p ∈ t.uses → S.OK u f → u ≤ w →
    (P.place p).Sharp (S.rad p u w f)
  ok_box (B : Box L) (w) : S.OK w (Box.profile B)
  boxMap_ker (B : Box L) {w f} : S.OK w f → f ≤ B.profile →
    (boxMap B w f).ker = (t.S B w).sat (l.slotK B w f)
  boxMap_epic (B : Box L) {w f} : S.OK w f → f ≤ B.profile → (boxMap B w f).Epic
  boxMap_iso (B : Box L) (w) : (boxMap B w B.profile).IsIso
  ev_boxMap (B : Box L) {w f} : S.OK w f → f ≤ B.profile → 0 ≤ w →
    t.ev B w ≫ₐ boxMap B w f = ev w f
  boxMap_res (B : Box L) {w a b} : S.GOK w a b → b ≤ B.profile →
    boxMap B w b ≫ₐ S.res w b a = boxMap B w a
  res_boxMap {B C : Box L} {w f} : S.OK w f → C ≤ B → f ≤ C.profile →
    t.res B C w ≫ₐ boxMap C w f = boxMap B w f
  boxMap_rad {p} (B : Box L) {u w f} : p ∈ t.uses → S.OK u f → f ≤ B.profile → u ≤ w →
    boxMap B u f ≫ₐ S.rad p u w f = t.radS p B u w ≫ₐ boxMap B w f

@[instance_reducible] def SlotData.slots {l : t.Label G} (D : l.SlotData) : Slots R G :=
  { D.raw with mult := t.mult, uses := t.uses, OK := l.SlotOK }

def SlotData.Valid {l : t.Label G} (D : l.SlotData) : Prop :=
  l.SlotValid D.slots D.eval D.boxMap

/-- Existence of valid ambient slots. -/
def HasSlots : Prop := ∃ D : l.SlotData, D.Valid

/-- Fix canonical data. -/
@[no_expose] def slotData : l.SlotData :=
  open Classical in if h : l.HasSlots then h.choose else
    ⟨⟨fun _ _ => False, 0, ∅, fun _ _ => 0, fun _ _ _ => 0, fun _ _ _ _ => 0⟩,
      fun _ _ => 0, fun _ _ _ => 0⟩

/-- Ambient slot system. -/
@[instance_reducible] def slots : Slots R G := l.slotData.slots

@[simp] theorem slots_uses : l.slots.uses = t.uses := rfl
@[simp] theorem slots_mult : l.slots.mult = t.mult := rfl
theorem slots_OK : l.slots.OK = l.SlotOK := rfl

/-- Evaluation from the tape, nonnegative width. -/
def eval (w : ℝ) (f) : Mor (t.T w).obj (l.slots.slot w f).obj :=
  l.slotData.eval w f

/-- Quotient from a box slot, for profile contained in that box. -/
def boxMap (B : Box L) (w : ℝ) (f) : Mor (t.S B w).obj (l.slots.slot w f).obj :=
  l.slotData.boxMap B w f

theorem HasSlots.valid {l : t.Label G} (h : l.HasSlots) :
    l.SlotValid l.slots l.eval l.boxMap := by
  change l.slotData.Valid
  rw [slotData, dite_eq_left h]
  exact h.choose_spec

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label
