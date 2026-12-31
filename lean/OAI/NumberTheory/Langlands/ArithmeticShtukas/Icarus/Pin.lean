module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Reel
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Paper

/-!
# Pinning a parcel to a new label
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications

namespace Icarus

open scoped Ac
open Supply PIT

variable {K : Ac.{0}} [Tensor K] {E : Costumer K} {S : Script}
    {x : Costume E S} {r : S.Record} {T : Tray} {X Y : K}

namespace Tab

abbrev pin (a b : Tab x X) := a.trace b (aid _)

lemma pin_eq {a b : Tab x X} {f} (h : a.Pull b (aid _) f) : a.pin b = f :=
  ((a.traced b (aid _))).unique h

lemma pin_wl (c : Tab x Y) (a b : Tab x X) :
    (c.pair a).pin (c.pair b) = c.aux ◁ₐ a.pin b :=
  pin_eq (by simpa using Pull.wl c (a.traced b (aid _)))

lemma pin_wr (c : Tab x Y) (a b : Tab x X) :
    (a.pair c).pin (b.pair c) = a.pin b ▷ₐ c.aux :=
  pin_eq (by simpa using Pull.wr c (a.traced b (aid _)))

lemma pin_unit :
    (one x).pin (pure x _) = x.wire.unit.hom :=
  pin_eq (unit x)

lemma pin_unit_inv :
    (pure x _).pin (one x) = x.wire.unit.inv :=
  pin_eq (Pull.inv (e := IsoA.refl _) (unit x))

lemma pin_admits {d : ink x} (s : Still x d) (a b : Tab x X) : admits x d (a.pin b) :=
  Pull.admits s (a.traced b (aid _))

lemma pin_peel (a b : Tab x X) :
    a.peel b (x.B.F.map (a.pin b)) = aid _ :=
  (Pull.unpeel (a.traced b (aid _))).trans ((letter x).map_aid _)

variable {g h : Grade}

lemma pin_eval (a a' : Tab x X) (b b' : Tab x Y)
    (m : Ent (x.backdrop T) x.B.A (a.face g) (b.face h)) :
    (a'.bed T g).peel (b'.bed T h) (Ent.eval (x := a'.face g) (y := b'.face h)
      (bend (a'.pin a) (b.pin b') m)) =
    (a.bed T g).peel (b.bed T h) (Ent.eval m) := by
  have pin₁ : (a'.bed T g).pin (a.bed T g) = (a'.pin a) ▷ₐ ((x.backdrop T).v g) :=
    pin_wr _ _ _
  have pin₂ : (b.bed T h).pin (b'.bed T h) = (b.pin b') ▷ₐ ((x.backdrop T).v h) :=
    pin_wr _ _ _
  erw [Ent.eval, bend_act, ← pin₁, ← pin₂, peel_seq _ (a.bed T g), peel_seq _ (b.bed T h),
    pin_peel, pin_peel, Mor.aid_seq, Mor.seq_aid]
  rfl

end Tab

variable {P Q R : Pattern K} {G : Graded x.B.N Grade}

abbrev Pinned (p p' : Ticket x P) (q q' : Ticket x Q)
    (m : Mat G x.B.A p.pkt q.pkt)
    (m' : Mat G x.B.A p'.pkt q'.pkt) :=
  ∀ i j, m'.at i j = bend ((p'.tab i).pin (p.tab i)) ((q.tab j).pin (q'.tab j)) (m.at i j)

variable {p p' : Ticket x P} {q q' : Ticket x Q}

lemma Camera.pinned (a : Camera x r T) {m : p.belt q T} {m' : p'.belt q' T}
    (h : Pinned p p' q q' m m') :
    a.packed p' q' m' = a.packed p q m := by
  apply ((letter x).mapBipro (biproData (tiles E T P))).ext_out
  intro i
  apply ((letter x).mapBipro (biproData (tiles E T Q))).ext_in
  intro j
  erw [Mor.seq_assoc, Mor.seq_assoc _ (a.packed p q m)]
  refine (a.packed_cell _ _ _ i j).trans (Eq.trans ?_ (a.packed_cell _ _ _ i j).symm)
  erw [h i j]
  exact Tab.pin_eval ..

lemma Masks.pinned (a : Camera x r T)
    {l : p.line q r} {l' : p'.line q' r}
    {m : p.belt q T} {m' : p'.belt q' T}
    (h : Masks a.jacket a.ink p q l m)
    (lo : Pinned p p' q q' l l') (hi : Pinned p p' q q' m m') :
    Masks a.jacket a.ink p' q' l' m' := by
  intro i j
  erw [lo i j, hi i j]
  exact ⟨bend_rep _ _ (h i j).1,
    bend_ok _ _ a.pen (Tab.pin_admits a.still ..) (Tab.pin_admits a.still ..) (h i j).2⟩

namespace Pinned

variable {m : Mat G x.B.A p.pkt q.pkt} {m' : Mat G x.B.A p'.pkt q'.pkt}

lemma wl (h : Pinned p p' q q' m m') (l : Ticket x R) :
    Pinned (l.pair p) (l.pair p') (l.pair q) (l.pair q') (m.wl l.pkt) (m'.wl l.pkt) := by
  rintro ⟨i,a⟩ ⟨j,b⟩
  by_cases e : i = j
  · subst j
    erw [Mat.wl_same, Mat.wl_same, h a b, wl_bend]
    erw [Tab.pin_wl, Tab.pin_wl]
  erw [Mat.wl_ne _ l.pkt _ _ e, Mat.wl_ne _ l.pkt _ _ e, bend_zero]

lemma wr (h : Pinned p p' q q' m m') (l : Ticket x R) :
    Pinned (p.pair l) (p'.pair l) (q.pair l) (q'.pair l) (m.wr l.pkt) (m'.wr l.pkt) := by
  rintro ⟨a,i⟩ ⟨b,j⟩
  by_cases e : i = j
  · subst j
    erw [Mat.wr_same, Mat.wr_same, h a b, wr_bend]
    erw [Tab.pin_wr, Tab.pin_wr]
  erw [Mat.wr_ne _ l.pkt _ _ e, Mat.wr_ne _ l.pkt _ _ e, bend_zero]

end Pinned
end Icarus
end OAI.NumberTheory.Langlands.ArithmeticShtukas
