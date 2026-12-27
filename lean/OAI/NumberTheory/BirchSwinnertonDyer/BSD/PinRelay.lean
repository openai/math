module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pin.Perform
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Track
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.UVSwitch

/-!
# Performing on bands

Transfer the marked viewer Ferry predicate to actual arrows
on bands of frozen ribbons.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P4.Ribbon
open Pin

abbrev freezeLocal {C : Context} {X Y : Ribbon} {v} (p n)
    (m : (X.wide C).band v ⟶ (Y.wide C).band v) :
    (X.freeze C p n).band v ⟶ (Y.freeze C p n).band v :=
  m.push _ ((X.canFreeze C p n).band v) ((Y.canFreeze C p n).band v)

end BSD.P4.Ribbon

namespace BSD.P4.WX.Pose.Lays
open Pin

variable {C : Context} {W : WX C} {p q : W.Pose} {X Y : W.α → Ribbon}
variable (hx : p.Lays X) (hy : q.Lays Y) (s : W.Probe)
variable (v : W.Plc) {a b : W.Cap} {k k' : W.Depth} (l l' : W.Depth)
variable (ha : v.get a = -k) (hb : v.get b = -k')

private abbrev roughR :=
  Tape.basic (X := (s.sense.slot (p.word X s.i) (hx.bCuts s v k l)).obj (hx.sTop s a))
    (hx.markChart s v l ha)

variable {hx hy s v l l' ha hb}

private lemma Ferry.performs {m f} (h : hx.Ferry hy s v l l' ha hb m f) :
    (hx.roughR s v l ha).Performs (hy.roughR s v l' hb)
      f ((listensAt s).map (m.app h.start h.stop)) :=
  Tape.basic_performs (hx.markChart s v l ha) (hy.markChart s v l' hb) f _
    h.restr h.admits h.fee h.peer

end BSD.P4.WX.Pose.Lays

namespace BSD.P3.Raw.Cabin.Covers
open P4 Pin

variable {C : Context} {b : Cabin C} {D E : Sheet C} {a a' : Spokes}
variable (h : b.Covers D a) (j : b.Covers E a') (x y : Wrd Unit)
variable (p : Nat.Primes) (n : ℕ)
variable {v : Place ℚ} {c d : Ceiling} {k k' : ℝ} (l l' : ℝ)
variable (ec : c v = -k) (ed : d v = -k')

structure Relay
    (m : (D.music a x p n).band v ⟶ (E.music a' y p n).band v)
    (f : WOp (b.timbre a.root x) (b.timbre a'.root y)) : Prop where
  start : m.Allows k k'
  stop : m.Allows l l'
  performs : (h.tapeR x p n l ec).Performs (j.tapeR y p n l' ed) f (m.app start stop)

private lemma relay_mk
    {m : (D.song a x).band v ⟶ (E.song a' y).band v}
    {f : WOp (b.timbre a.root x) (b.timbre a'.root y)}
    (hk : m.Allows k k') (hl : m.Allows l l')
    (hh : (h.tapeR x p n l ec).Performs (j.tapeR y p n l' ed) f
      ((channel C p n).map (m.app hk hl))) :
    h.Relay j x y p n l l' ec ed (Ribbon.freezeLocal p n m) f := by
  let i := ((D.tune a x).canFreeze C p n).band v
  let j' := ((E.tune a' y).canFreeze C p n).band v
  refine ⟨hk.push _ i j', hl.push _ i j', ?_⟩
  change (h.tapeR x p n l ec).Performs (j.tapeR y p n l' ed) f
    ((m.push _ i j').app _ _)
  rw [m.push_app _ i j' hk hl]
  exact hh

lemma relay_of_ferry
    {m : (D.song a x).band v ⟶ (E.song a' y).band v}
    {f : WOp (b.timbre a.root x) (b.timbre a'.root y)}
    (hf : (h.lays x).Ferry (j.lays y) (b.micProbe p n)
      (b.plc0 v) (b.dp0 l) (b.dp0 l') (b.get0 ec) (b.get0 ed) m f) :
    h.Relay j x y p n l l' ec ed (Ribbon.freezeLocal p n m) f := by
  exact h.relay_mk j x y p n l l' ec ed (m := m) (f := f) hf.start hf.stop <|
    (h.albumR x p l ec).performs_of_rough (j.albumR y p l' ed) n f hf.performs

end BSD.P3.Raw.Cabin.Covers

end OAI.NumberTheory.BirchSwinnertonDyer
