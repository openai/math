module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Carrier
import OAI.NumberTheory.Langlands.AcProjectors

/-!
# Chest, high cell and compression proposal

Chest = biproduct of source with ambient target through spectator.
Proposal is a graph tag `flag` with a spare complement (`send`).
Receiver's `pick`: through ν, intersect with high cell. Given a
compressed generator of this pick we get an activated pair (with
K ambient coordinate) after trimming through the coat. Tag laws
after reading are handled separately.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus

open Filter LatticeModifications
open scoped Ac

open Supply PIT

namespace Carrier

variable {K : Ac.{0}} [Tensor K] {E : Costumer K} {S : Script}
  {x : Costume E S} {a : S.Record} {H : Grade → K}
  {u w : Atom K Grade} {v : x.View}

abbrev safe (x : Costume E S) (v : x.View) {X : K} (p : (tags x v).pred X) :=
  (x.a.ctrl v).Supports (X := x.wire X) x.seed p

abbrev bank (x : Costume E S) {Y Z} (p : x.B.Arr Y Z) :=
  x.B.s.Supports x.seed p

private theorem safe_ker {X : K} {Z} (f : Mor (x.wire X) Z) :
    safe x v ((tagPort x v).tag (((x.eye v).eval.map f).ker)) := by
  rw [← Mor.pull_bot]
  intro i j _
  change ((x.a.ctrl v).run i).wireSb (((x.eye v).eval.map f).pull ⊥) =
    ((x.a.ctrl v).run j).wireSb (((x.eye v).eval.map f).pull ⊥)
  rw [RawPP.Hom.wireSb_map_pull, RawPP.Hom.wireSb_map_pull,
    RawPP.Hom.wireSb_bot, RawPP.Hom.wireSb_bot]

private theorem safe_range {X : K} {Z} {p : x.B.Arr Z (x.wire X)} (h : bank x p) :
    safe x v ((tagPort x v).tag (((x.eye v).map p).range)) := by
  rw [← Mor.push_top]
  intro i j e
  change ((x.a.ctrl v).run i).wireSb (((x.eye v).map p).push ⊤) =
    ((x.a.ctrl v).run j).wireSb (((x.eye v).map p).push ⊤)
  rw [RawPP.Hom.wireSb_push, RawPP.Hom.wireSb_push,
    RawPP.Hom.wireSb_top, RawPP.Hom.wireSb_top]
  congr 1
  exact ((x.socket v).fit.move i _).trans
    (((x.eye v).supports_map h e).trans ((x.socket v).fit.move j _).symm)

private theorem safe_inf {X : K} {p q : (tags x v).pred X}
    (hp : safe x v p) (hq : safe x v q) : safe x v (p ⊓ q) := by
  intro i j e
  exact (RawPP.Hom.wireSb_inf _ _ _).trans
    ((congrArg₂ _ (hp e) (hq e)).trans (RawPP.Hom.wireSb_inf _ _ _).symm)

private theorem safe_sup {X : K} {p q : (tags x v).pred X}
    (hp : safe x v p) (hq : safe x v q) : safe x v (p ⊔ q) := by
  intro i j e
  exact (RawPP.Hom.wireSb_sup _ _ _).trans
    ((congrArg₂ _ (hp e) (hq e)).trans (RawPP.Hom.wireSb_sup _ _ _).symm)

private theorem complement {X : K} {Z} (f : Mor (x.wire X) Z)
    (g : Mor Z (x.wire X)) (h : f ≫ₐ g ≫ₐ f = f) :
    IsCompl (((x.eye v).eval.map f).ker) (((x.eye v).eval.map (f ≫ₐ g)).range) := by
  let F := (x.eye v).eval
  have hh : (F.map (f ≫ₐ g) ≫ₐ F.map f) = F.map f := by rw [← F.map_seq, Mor.seq_assoc, h]
  have e : (F.map f).ker = (F.map (f ≫ₐ g)).ker := le_antisymm
    (by rw [F.map_seq]; exact Mor.ker_le_seq ..)
    (by rw [← hh]; exact Mor.ker_le_seq ..)
  have t : (F.map (f ≫ₐ g)).Idem := by
    unfold Mor.Idem
    nth_rw 2 [F.map_seq]
    rw [← Mor.seq_assoc, hh, F.map_seq]
  rw [e]
  exact t.isCompl.symm

abbrev chest (H : Grade → K) (u w : Atom K Grade) := bip u.aux (bin H u w)

variable (c : Carrier x a H)

abbrev note (f : x.entry a u w) : x.Msg u.aux (chest H u w) :=
  x.pair (aid _) (c.echo f)

abbrev cash (f : x.Msg u.aux (chest H u w)) : x.Msg u.aux u.aux :=
  f ≫ₐ x.B.F.map (x.wire.map bip.fst)

abbrev bud (f : x.Msg u.aux (chest H u w)) : Msg x H u w :=
  f ≫ₐ x.B.F.map (x.wire.map bip.snd)

theorem cash_pair (p : x.Msg u.aux u.aux) (q : Msg x H u w) :
    cash (u := u) (w := w) (x.pair p q) = p := by
  rw [cash, Costume.pair, Mor.add_seq, Mor.seq_assoc, Mor.seq_assoc q, ← x.B.F.map_seq,
    ← x.wire.map_seq, ← x.B.F.map_seq, ← x.wire.map_seq]
  simp

theorem bud_pair (p : x.Msg u.aux u.aux) (q : Msg x H u w) :
    bud (u := u) (w := w) (x.pair p q) = q := by
  rw [bud, Costume.pair, Mor.add_seq, Mor.seq_assoc, Mor.seq_assoc q, ← x.B.F.map_seq,
    ← x.wire.map_seq, ← x.B.F.map_seq, ← x.wire.map_seq]
  simp

theorem pair_bud (f : x.Msg u.aux (chest H u w)) :
    x.pair (cash f) (bud f) = f := by
  rw [Costume.pair, cash, bud, Mor.seq_assoc, Mor.seq_assoc,
    ← x.B.F.map_seq, ← x.wire.map_seq, ← x.B.F.map_seq, ← x.wire.map_seq, ← Mor.seq_add,
    ← x.B.F.map_add, ← x.wire.map_add]
  simp

abbrev stop (u w) :=
  (x.wire.map (show Mor (chest H u w) _ from bip.snd)) ≫ₐ (c.slot _ _).stop

abbrev way (u w) :=
  (c.slot w.aux (gain u w)).σ ≫ₐ x.wire.map (show Mor _ (chest H u w) from bip.inr)

variable (v)

def roof (u w) : (tags x v).pred (chest H u w) :=
  (tags x v).pre bip.snd ((tags x v).ten.lcyl _ (c.hi v _))

private theorem roof_eq :
    c.roof v u w = ((x.eye v).eval.map (x.wire.map bip.snd)).pull (c.floor v _ _).hi := by
  rw [roof, ← c.floor_hi]
  rfl

private theorem roof_ker :
    c.roof v u w = ((x.eye v).eval.map (c.stop u w)).ker := by
  rw [c.roof_eq, stop, (x.eye v).eval.map_seq, Leg.map_stop, Mor.ker_seq]

def spare (u w) : (tags x v).pred (chest H u w) :=
  ((x.eye v).eval.map (c.stop u w ≫ₐ c.way u w)).range

theorem compl : IsCompl (c.roof v u w) (c.spare v u w) := by
  rw [c.roof_ker]
  refine complement _ _ ?_
  rw [stop, way, Mor.seq_assoc, Mor.seq_assoc ((c.slot _ _).σ),
    ← Mor.seq_assoc (x.wire.map bip.inr), ← x.wire.map_seq]
  rw [bip.inr_snd, x.wire.map_aid, Mor.aid_seq, Leg.σ_stop]

abbrev flag (f : x.entry a u w) : (tags x v).pred (chest H u w) :=
  x.range v (c.note f)

private theorem receipt (f : x.entry a u w) :
    (x.eye v).map (c.note f) ≫ₐ (x.eye v).eval.map (x.wire.map bip.fst) = aid _ := by
  have h := congrArg (x.eye v).view.map (cash_pair (aid _) (c.echo f))
  rw [cash, (x.eye v).view.map_seq, (x.eye v).view.map_aid] at h
  exact h

theorem flag_top (f : x.entry a u w) :
    (tags x v).map bip.fst (c.flag v f) = ⊤ := by
  show ((x.eye v).eval.map _).push ((x.eye v).map (c.note f)).range = ⊤
  rw [← Mor.range_seq, c.receipt, Mor.range_aid]

theorem rk_flag (f : x.entry a u w) :
    rk ((tags x v).map bip.fst (c.flag v f)) = rk (c.flag v f) := by
  have h : ((x.eye v).map (c.note f)).Monic := Mor.Monic.of_seq
    (by rw [c.receipt v f]; exact (IsoA.refl _).hom_monic)
  let L := len (x.socket v).H.C
  rw [flag_top]
  show L.sb (⊤ : Sb ((x.eye v).eval (x.wire u.aux))) / _ =
    L.rk ((x.eye v).map (c.note f)) / _
  rw [L.rk_monic h, L.sb_top]

theorem roof_bound_iff (p : x.Msg u.aux (chest H u w)) :
    x.range v p ≤ c.roof v u w ↔ x.range v (bud p) ≤ (c.floor v _ _).hi := by
  rw [c.roof_eq]
  unfold Costume.range bud Bench.Eye.map
  rw [(x.eye v).view.map_seq, Mor.range_seq]
  exact Mor.push_le_iff.symm

theorem flag_le (f : x.entry a u w) :
    c.flag v f ≤ c.roof v u w := by
  rw [flag, c.roof_bound_iff, note, bud_pair]
  exact (c.echo_hood f).le v

def send (f : x.entry a u w) : (tags x v).pred (chest H u w) :=
  c.flag v f ⊔ c.spare v u w

theorem send_safe (f : x.entry a u w) (h : bank x f.arr) :
    safe x v (c.send v f) := by
  have he : bank x (c.echo f) := h.seq (x.B.s.supports_passive ..)
  have hn : bank x (c.note f) :=
    ((x.B.s.supports_aid _ _).seq (x.B.s.supports_passive ..)).add
      (he.seq (x.B.s.supports_passive ..))
  exact safe_sup (safe_range hn) (safe_range (x.B.s.supports_passive ..))

def pick (r : (tags x v).pred (chest H u w)) := r ⊓ c.roof v u w

theorem pick_safe {r} (h : safe x v r) :
    safe x v (c.pick (u := u) (w := w) v r) := by
  rw [pick, c.roof_ker]
  exact safe_inf h (safe_ker _)

abbrev Pair (x : Costume E S) (H : Grade → K) (u w : Atom K Grade) :=
  x.Msg u.aux (chest H u w)

abbrev claim (p : Pair x H u w) := c.reply (bud p)

abbrev Backed (p : Pair x H u w) :=
  c.Hood (c.claim p) (bud p)

/-- Change the integral claim to have an actual grade representative;
given roof bound, this does not change even ambient coordinates in the view. -/
def redeem (p : Pair x H u w) : Pair x H u w :=
  x.pair (cash p) (c.trim (bud p))

theorem reply_hood {p : Msg x H u w} {f} (h : c.Hood f p) :
    c.Hood (c.reply p) p := by
  have e : (c.reply p).arr = f.arr := by
    show p ≫ₐ x.B.F.map (_ ≫ₐ _) = _
    rw [x.B.F.map_seq, ← Mor.seq_assoc]
    change (p ≫ₐ (c.launch u w).π) ≫ₐ (c.launch u w).ρ = _
    rw [h, Mor.seq_assoc, Leg.iρ]
    simp
  unfold Hood
  rw [e, h]

theorem redeem_backed (p : Pair x H u w) : c.Backed (c.redeem p) := by
  unfold Backed redeem
  rw [claim, bud_pair]
  exact c.reply_hood (c.trim_hood _)

theorem redeem_seen {p : Pair x H u w} (h : x.range v p ≤ c.roof v u w) :
    (x.eye v).map (c.redeem p) = (x.eye v).map p := by
  have he := c.trim_seen v ((c.roof_bound_iff v _).mp h)
  unfold redeem
  refine Eq.trans ?_ (congrArg (x.eye v).map (pair_bud p))
  unfold Costume.pair
  unfold Bench.Eye.map at he ⊢
  rw [(x.eye v).view.map_add, (x.eye v).view.map_add]
  congr 1
  rw [(x.eye v).view.map_seq, he, ← (x.eye v).view.map_seq]

theorem redeem_bank {p : Pair x H u w} (h : bank x p) :
    bank x (c.redeem p) :=
  ((h.seq (x.B.s.supports_passive ..)).seq (x.B.s.supports_passive ..)).add
    (((h.seq (x.B.s.supports_passive ..)).seq (x.B.s.supports_passive ..)).seq
      (x.B.s.supports_passive ..))

theorem claim_bank {p : Pair x H u w} (h : bank x p) : bank x (c.claim p).arr :=
  (h.seq (x.B.s.supports_passive ..)).seq (x.B.s.supports_passive ..)

end Carrier

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus
