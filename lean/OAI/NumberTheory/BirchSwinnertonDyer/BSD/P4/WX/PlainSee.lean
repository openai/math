module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.SpectatorPlain
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.RectRep
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.PlainAccess

/-!
# Plain fixtures and frame rectangles

A family of plain rectangles seen in a test window (`W.PlotsRect d D`)
is always captured, strictly (`captures`, `strict`). Moreover:

* `calibrated`: the rectangle comparison via `W.scalar` and
  `frectIso` with the frame rectangle VP gives a calibrated
  representative, so induces the chosen gauges.
  See `vec_rep`, `vec_of_pt` for point formulas.
* `calibrated_board`: same after postcomposition by object
  equality with the literal family of global specs.

For the base rectangle see `PlainUnit`.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
open P2 Log _root_.CategoryTheory CategoryTheory

variable {C : Context} {W : WX C} {d : W.I → W.P} {D : W.α → C.R.Rect}

namespace PlotsRect

variable (h : W.PlotsRect d D)
include h

lemma sees (i) : (W.rectBox d).Sees i (C.plain (D i)) :=
  ⟨h.sound.blank, (h.plain i).valid, h.live i, h.addr i⟩

lemma captures : (W.rectBox d).Captures (fun i => C.plain (D i)) :=
  ⟨h.sound,h.sees⟩

lemma calibrated_board : h.captures.Calibrated h.boardRep :=
  (h.captures.calibrated_iff (fun _ => rfl)).mpr fun i =>
    Context.PlainBasis.cmp h (C.plainGauge_eq _) (h.sees i)

lemma strict : h.captures.Strict :=
  h.captures.strict_of_calibrated h.calibrated_board h.board_concrete

lemma vec_board (i) (v : Vec h.board) :
    (h.sees i).vec (h.boardRep.liftVec v) = Vec.push (VP.eval i) v := by
  rw [show h.sees i = h.captures.sees i from rfl, ← h.calibrated_board.eval_vec,
      RepBy.vec_liftVec]
  exact Vec.ap_id _

lemma see_board (i) :
    (h.sees i).see = h.boardRep.change (VP.eval i) :=
  (RepBy.ray_inj _).mp
    ((h.calibrated_board.ray i).trans (RepBy.ray_change ..).symm)

lemma vec_rep (i) (v : Vec (W.rectVP d)) :
    (h.sees i).vec (h.rep.liftVec v) =
      (Vec.push (VP.eval i) v).ap (eqToHom (h.raw i)) := by
  obtain ⟨w,rfl⟩ := h.deck_surjective v
  rw [← h.liftVec, h.vec_board, h.eval_deck]
  exact (Vec.ap_hom_ap_inv (eqToIso (h.raw i)) _).symm

lemma calibrated : h.captures.Calibrated (W.rectRep h.width) := by
  refine (Box.CapturesG.calibrated_iff_vec h.raw).mpr fun i v => ?_
  have t := h.vec_rep i (h.rep.vec v)
  rw [RepBy.liftVec_vec] at t
  exact t

lemma vec_of_pt (i) {v : Vec (W.rectBox d).sec} {w : Vec (W.rectVP d)}
    (e : (W.rectBox d).pt v = W.ofScalar (W.scalarRectPt h.width w)) :
    (h.sees i).vec v = (Vec.push (VP.eval i) w).ap (eqToHom (h.raw i)) := by
  rw [← W.pt_rect] at e
  rw [(W.rectBox d).pt_injective e]
  exact h.vec_rep i w

end PlotsRect

namespace Box.CapturesG

variable {g : Glass C.R} {x : W.Box}

lemma strict_empty [IsEmpty W.α] {X} (h : x.CapturesG g X) : h.Strict := by
  obtain ⟨p,hp⟩ := h.vp.has
  rw [show p = _ from Subsingleton.elim p (fun i => Presentation.taut _)] at hp
  exact hp

lemma strict_plain (h : x.CapturesG g (fun i => C.plain (D i))) (p : ∀ i, C.Plain (D i)) :
    h.Strict := by
  cases isEmpty_or_nonempty W.α
  · exact h.strict_empty
  obtain ⟨d,k,rfl⟩ := rectBox_of_addr p (fun i => (h.sees i).addr)
  exact k.captures.strict_push k.strict g

end Box.CapturesG
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
