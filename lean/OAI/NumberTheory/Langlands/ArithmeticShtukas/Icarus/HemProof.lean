module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Cache
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Pin

/-!
# Hem normalization of annual signs

Peg and numerator of a parcel are bent by the passive wire constraint.
In particular the lift is also bent, by an entry supported by the ink of
the old parcel. Camera conjugation cancels this before specialization.
-/

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus

open LatticeModifications Supply PIT
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {E : Costumer K} {S : Script}
variable {x : Costume E S} {r : S.Record} {T : Tray}
variable {g h : Grade} {l : Lapel K} (w : l.Wear x)

lemma tied {G : Graded x.B.N Grade}
    (f : Ent G x.B.A (x.atom (pearl K g)) (x.atom (pearl K h))) :
    Pinned (w.atWire g) (w.atOne g) (w.atWire h) (w.atOne h)
      (w.wrap f) (w.wrapOne (Hem.tie x f)) := by
  suffices k : Pinned (G := G) (.wire x (pearl K g)) (.single (.one x))
    (.wire x (pearl K h)) (.single (.one x))
    (fun _ _ => f) (fun _ _ => Hem.tie x f) from
    (k.wl w.lft).wr w.rgt
  intro i j
  change Hem.tie x f = bend ((Tab.one x).pin (.pure x _))
    ((Tab.pure x _).pin (.one x)) f
  rw [Tab.pin_unit, Tab.pin_unit_inv]
  exact bent (h := h) (g := g) _ _ f

public lemma annualOne (a : Camera x r T)
    {n : ParcelNote x r T (pearl K g) (pearl K h)}
    (s : n.Sound a.jacket a.ink) : OneSigns a n w where
  peg := Masks.pinned a (s.peg_masks (D := a.pen) w)
    (tied w n.pin) (tied w n.pegLift)
  num := Masks.pinned a (s.num_masks (D := a.pen) a.still w)
    (tied w n.num) (tied w n.numLift)
  knot {_ c i _} k := Eq.trans
    (congrArg₂ (fun u v => icon c (i.print u) (i.print v))
      (a.pinned (tied w n.pegLift)) (a.pinned (tied w n.numLift)))
    (k.knot w)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus
