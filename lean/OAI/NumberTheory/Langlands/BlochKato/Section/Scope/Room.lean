module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Scope
public import OAI.NumberTheory.Langlands.Prism.Prism
public import OAI.NumberTheory.Langlands.CAT0Defs

/-!
# Local rooms

Chosen completion of a valid specialization scope. Defined by universal
description, to facilitate modular use and to also have a default (trivial)
room for invalid scopes.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

namespace Scope

/-- An ambient BT space for a specialization of `L`, with points indexed
by `W`. -/
structure Hall (L W : Type) where
  X : Type
  [order : Lattice X]
  [rank : Ranked X]
  [cc : RankCC X]
  [bt : BT X]
  [zero : Zero X]
  [metric : MetricSpace X]
  [compat : BTMetric X]
  [complete : CompleteSpace X]
  [cat : CAT0 X]
  pt : W → X
  color : (w : PosReal) → L → BTWin (0 : X) w

namespace Hall

attribute [instance] order rank cc bt zero metric compat complete cat

private theorem cc_of_finite (X : Type*) [Lattice X] [Ranked X] [Finite X] :
    RankCC X := by
  let := Ranked.metricSpace X
  exact ⟨fun _ _ => (Set.toFinite _).isCompact.isComplete⟩

instance (L W) : Nonempty (Hall L W) := by
  let : Ranked Unit :=
    ⟨fun _ => 0, fun _ _ h => (ne_of_lt h (Subsingleton.elim ..)).elim, fun _ _ => rfl⟩
  let : BT Unit := {
    mass := 0
    mass_nonneg := le_rfl
    shift := fun _ _ => ()
    shift_zero := fun _ => rfl
    shift_shift := fun _ _ _ => rfl
    shift_mono := fun _ _ => le_rfl
    rk_shift := fun _ _ => by simp
    integrable_gap := fun _ _ => by
      change MeasureTheory.IntegrableOn (fun _ : ℝ => gap () ()) _
      simp
  }
  exact ⟨{
    X := Unit
    cc := cc_of_finite _
    compat := ⟨fun _ _ => by simp [d₂]⟩
    cat := ⟨fun _ _ _ _ _ => ⟨(), by simp [IsComparisonPoint]⟩⟩
    pt := fun _ => ()
    color := fun _ _ => ⊥
  }⟩

end Hall

variable {L W : Type} [CompleteLattice L] [Ranked L] [Lattice W]
variable (R : Scope L W)

/-- Room specification; enough to identify it from scope. -/
structure FitsHall {X : Type} [Lattice X] [Ranked X] [BT X] [Zero X] [MetricSpace X]
    (p : W → X) (c : (w : PosReal) → L → BTWin (0 : X) w) : Prop where
  pt_base (t) : p (R.base t) = shift 0 t
  pt_slide {u} (hu : R.Sees u) {t} (ht : 0 ≤ t) :
    p (R.slide u t) = shift (p u) t
  pt_inf {u v} (hu : R.Sees u) (hv : R.Sees v) :
    p (u ⊓ v) = p u ⊓ p v
  pt_sup {u v} (hu : R.Sees u) (hv : R.Sees v) :
    p (u ⊔ v) = p u ⊔ p v
  rk_pt {u} (hu : R.Sees u) : rk (p u) = R.height u
  dense_pt : Dense (p '' {u | R.Sees u})
  pt_else {u} (hu : ¬ R.Sees u) : p u = 0
  mass : BT.mass X = 1
  color_mono (w) : Monotone (c w)
  rk_color (w x) : rk (c w x) = rk x
  layer_color {w a v} (h : Fits w a v) (x) :
    BTWin.layer a v (c w x) = c v x
  pt_strip (w : PosReal) (a) {x} (hx : R.Good x) :
    p (R.strip a (a+w) x) = shift (c w x).val.val a

/-- A model for specialization. -/
def HasHall : Prop := ∃ H : Hall L W, R.FitsHall H.pt H.color

def hall : Hall L W :=
  Classical.epsilon (fun H : Hall L W => R.FitsHall H.pt H.color)

/-- The BT completion as observed from this scope.
Defined even on invalid data. -/
def Room : Type := R.hall.X

instance : Lattice R.Room := R.hall.order
instance : Ranked R.Room := R.hall.rank
instance : RankCC R.Room := R.hall.cc
instance : BT R.Room := R.hall.bt
instance : Zero R.Room := R.hall.zero
instance : MetricSpace R.Room := R.hall.metric
instance : BTMetric R.Room := R.hall.compat
instance : CompleteSpace R.Room := R.hall.complete
instance : CAT0 R.Room := R.hall.cat

/-- The local point (default zero for unseen inputs in a valid scope). -/
def pt : W → R.Room := R.hall.pt

/-- Normalized scalar window. -/
abbrev Win (w : PosReal) := BTWin (0 : R.Room) w

/-- Rectangle map extending raw strips. -/
def color : (w : PosReal) → L → R.Win w := R.hall.color

theorem fits_hall (h : R.HasHall) : R.FitsHall R.pt R.color :=
  Classical.epsilon_spec h

/-- Room construction API. -/
class RoomAPI : Prop where
  hasHall {A B : Type} [CompleteLattice A] [Ranked A] [Lattice B] {S : Scope A B} :
    S.Valid → S.HasHall

variable {R}

theorem Valid.fm [RoomAPI] (h : R.Valid) : R.FitsHall R.pt R.color :=
  R.fits_hall (RoomAPI.hasHall h)

/-- Local specialization prism. -/
def Valid.prism [RoomAPI] (h : R.Valid) : Prism L (0 : R.Room) where
  rect := R.color
  rect_mono := h.fm.color_mono
  rk_rect := h.fm.rk_color
  layer_rect := h.fm.layer_color
  mass := h.fm.mass.trans h.rk_top.symm

@[simp] theorem Valid.rect_prism [RoomAPI] (h : R.Valid) :
    h.prism.rect = R.color := rfl

variable [RoomAPI]

theorem Valid.gap_pt (h : R.Valid) {u v} (hu : R.Sees u) (hv : R.Sees v) :
    gap (R.pt u) (R.pt v) = R.gapAt u v := by
  rw [gap, ← h.fm.pt_inf hu hv, h.fm.rk_pt hu, h.fm.rk_pt (h.sees_inf hu hv)]
  rfl

theorem Valid.pt_le_iff (h : R.Valid) {u v} (hu : R.Sees u) (hv : R.Sees v) :
    R.pt u ≤ R.pt v ↔ R.gapAt u v = 0 := by
  rw [← h.gap_pt hu hv, gap_eq_zero]

theorem Valid.pt_mono (h : R.Valid) {u v} (hu : R.Sees u) (hv : R.Sees v) (le : u ≤ v) :
    R.pt u ≤ R.pt v := by
  rw [h.pt_le_iff hu hv,gapAt,inf_eq_left.mpr le, sub_self]

theorem Valid.pt_eq_iff (h : R.Valid) {u v} (hu : R.Sees u) (hv : R.Sees v) :
    R.pt u = R.pt v ↔ R.Same u v := by
  rw [le_antisymm_iff, h.pt_le_iff hu hv, h.pt_le_iff hv hu]
  rfl

theorem Valid.rk_zero (h : R.Valid) : rk (0 : R.Room) = 0 := by
  simpa [h.fm.pt_base,h.height_base] using h.fm.rk_pt (h.sees_base 0)

end Scope

end OAI.NumberTheory.Langlands.BlochKato.Section
