module
public import OAI.NumberTheory.EllipticRank.Rebase.Tablet

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096
open ScaleSeq

open HX.Obj
namespace Span
attribute [local implicit_reducible] sheets
variable {z : Plates true} [Rooted z] (b : Span z)

open Classical

def allot (z : Plates true) (q : ℕˢ) (m : Mode) : ℕˢ :=
  if z.Board m ∧ z.Sit q then q else 0

@[legal] theorem legal_allot (z : Plates true) : Legal (allot z) := by unfold allot; legal

theorem allot_seat (q m) : z.Seat (allot z q m) := by
  unfold allot
  split
  · exact z.seat ‹_ ∧ _›.2
  · exact z.zero_seat

theorem allot_eq {q m} (hq : b.sheets.Seat q) (hm : b.sheets.Valid m) :
    allot z q m = q :=
  ite_eq_left ⟨b.board hm,b.sit hq⟩

theorem drip_allot {s p U} (u : Sync z U) (hs : z.Live s) (hp : z.Has p) (q m) :
    drip (z.pour s p (allot z q m) m) (z.knot₂ U s p) = z.knot U s p m := by
  unfold allot
  by_cases h : z.Board m ∧ z.Sit q
  · rw [ite_eq_left h]; exact u.drip_pour hs hp (z.seat h.2) (z.valid h.1)
  · rw [ite_eq_right h]; rfl

/-- Rebased tray. `allot` resets shift parameter to zero off-domain. -/
def basin (s p q m) :=
  (b.ry₂ s p).down (z.tray s p (allot z q m) m)

/-- Rebased pour. -/
def spill (s p q m) : (b.basin s p q m).obj ⟶ₕ b.hot s p m :=
  etch ((b.ry₂ s p).on (z.tray s p (allot z q m) m) _) (b.ry s p m)
    (z.pour s p (allot z q m) m) (z.Live s ∧ z.Has p) (by
      rintro ⟨hs,hp⟩
      exact Preserves.between ((b.fy₂ hs hp).on_frames rfl) (b.fy hs hp m)
        (drip_allot b.syncL hs hp q m).le (drip_allot b.syncU hs hp q m).le)

/-- Cost defined via centered tray dimension. -/
def flood (s p m) :=
  if z.Live s ∧ z.Has p then
    (b.basin s p 0 m).dim - (3/4) * (b.hot₂ s p).dim
  else 0

set_option linter.unusedSectionVars false
@[legal] theorem legal_basin : Legal b.basin := by unfold basin; legal
@[legal] theorem legal_spill : Legal b.spill := by unfold spill; legal
@[legal] theorem legal_flood : Legal b.flood := by unfold flood; legal

theorem pour_port {s p} (hs : z.Live s) (hp : z.Has p) (q m) :
    Ported (b.ry₂ s p) (b.ry s p m) (z.pour s p (allot z q m) m) (b.spill s p q m) :=
  ⟨rfl,etch_spec ⟨hs,hp⟩⟩

end Span

end OAI.NumberTheory.RankCircuits.Square
