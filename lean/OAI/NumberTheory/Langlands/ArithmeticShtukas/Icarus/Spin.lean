module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Chrome
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Zoom

/-!
# Whiskering paired mail

Compute positive update formulas on pairs through the carriage calculus,
including execution.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus

open Filter LatticeModifications
open scoped Ac

open Supply PIT

variable {K : Ac.{0}} [Tensor K] {E : Costumer K} {S : Script}
variable {x : Costume E S} {r : S.Record} {T : Tray}
variable {X Y Z : K} {g h k : Grade}

abbrev waste (E : Costumer K) (T : Tray) (g : Grade) (X Y : K) :=
  bip X (Y ⊗ₒ (sky E T).v g)

namespace Zoom
variable (E T g X Y)

abbrev yard (e : g=k) : Zoom (waste E T g X Y) (waste E T k X Y) :=
  e ▸ Zoom.same

abbrev spinL (Z : K) : Zoom (waste E T g X Y)
    (waste E T g (Z ⊗ₒ X) (Z ⊗ₒ Y)) :=
  (Flash.left Z).thru (.push (aid _) (tAssoc ..).inv)

abbrev spinR (Z : K) : Zoom (waste E T g X Y)
    (waste E T g (X ⊗ₒ Z) (Y ⊗ₒ Z)) :=
  (spinL ..).thru (.push (tBraid ..).inv ((tBraid ..).inv ▷ₐ _))

abbrev spend (e : h+g=k) : Zoom (waste E T g X Y)
    (bip (X ⊗ₒ (sky E T).v h) (Y ⊗ₒ (sky E T).v k)) :=
  (turn _).thru (.push (aid _) ((sky E T).join Y e))

end Zoom

variable {v : x.View} {d : ink x} {c : Canvas K}

abbrev Seen (i : Image v d c) (a : Tab x X) (b : Tab x Y)
    (p : a.Arr a) (m : a.Cart b T g) (u : c.sys.pred (waste E T g X Y)) :=
  Flash i a a (b.bed T g) p m.arr u

namespace Seen
variable {a : Tab x X} {b : Tab x Y} {p : a.Arr a} {m : a.Cart b T g}
variable {u : c.sys.pred (waste E T g X Y)}
variable {i : Image v d c} (s : Still x d) (j : Seen i a b p m u)

include j
lemma regrade (e : g=k) :
    Seen i a b p (m.regrade e) ((Zoom.yard _ _ _ _ _ e).eval c.sys u) := by
  subst k
  rw [Zoom.yard]
  change Seen i a b p m (Zoom.same.eval c.sys u)
  rw [Zoom.eval]
  exact j

include s

lemma left (t : Tab x Z) :
    Seen i (t.pair a) (t.pair b) (x.B.A.wl t.aux p) (m.whiskL t.aux)
      ((Zoom.spinL _ _ _ _ _ _).eval c.sys u) := by
  rw [Zoom.spinL, Zoom.chain]
  exact (j.wl s t).step s (t.assoc b _).inv

lemma right (t : Tab x Z) :
    Seen i (a.pair t) (b.pair t) (x.B.A.wr p t.aux) (m.whiskR t.aux)
      ((Zoom.spinR _ _ _ _ _ _).eval c.sys u) := by
  rw [Zoom.spinR, Zoom.chain]
  have h := ((j.left s t).post s (a.braid t).inv
    ((b.braid t).inv.wr (leaf x T g))).back s (a.braid t)
  rw [← Mor.seq_assoc, ← x.B.A.wr_braid, Mor.seq_assoc, ← x.B.F.map_seq,
    (tBraid ..).hom_inv, x.B.F.map_aid, Mor.seq_aid] at h
  exact h

lemma act (e : h+g=k) :
    Flash i (a.bed T h) (a.bed T h) (b.bed T k)
      (x.B.A.wr p _) (m.act e) ((Zoom.spend _ _ _ _ _ e).eval c.sys u) := by
  rw [Zoom.spend, Zoom.chain]
  exact (j.wr s (leaf x T h)).step s (b.gradeJoin T e)

end Seen

/-- Initial car in ambient grade for the cargo. -/
abbrev boat (x : Costume E S) {g} (m : x.Msg X (Y ⊗ₒ (sky E T).v g)) :
    (Tab.pure x X).Cart (Tab.pure x Y) T g :=
  .mk (m ≫ₐ x.B.F.map (x.wire.mul ..).inv)

lemma boat_peel (m : x.Msg X (Y ⊗ₒ (sky E T).v g)) :
    (Tab.pure x X).peel ((Tab.pure x Y).bed T g) (boat x m).arr = m := by
  change x.B.F.map (aid _) ≫ₐ (m ≫ₐ _) ≫ₐ x.B.F.map ((aid _ ⊗ₐ aid _) ≫ₐ _) = _
  erw [x.B.F.map_aid, Mor.aid_seq, Mor.seq_assoc, ← x.B.F.map_seq]
  erw [tMap_aid, Mor.aid_seq, (x.wire.mul ..).inv_hom, x.B.F.map_aid, Mor.seq_aid]

lemma sees_boat (s : Still x d) (i : Image v d c)
    (p : x.Msg X X) (m : x.Msg X (Y ⊗ₒ (sky E T).v g))
    (hp : d.ok p) (hm : d.ok m) :
    Seen i (Tab.pure x X) (Tab.pure x Y) p (boat x m)
      (i.print (duo x p m)).range := by
  refine ⟨hp,d.seq hm (s.join ..).2,?_⟩
  erw [gloss, gloss, Tab.peel_pure, boat_peel, i.duo_print s hp hm]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus
