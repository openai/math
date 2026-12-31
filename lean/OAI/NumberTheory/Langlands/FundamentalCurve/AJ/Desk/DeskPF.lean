module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AJ.Lamp
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TensorPure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.FundamentalCurve.Seat.SeatBasic

/-! # Extension of the projection formula -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.AJ

open Filter ArithmeticIntersections Arith Tower Vertical
open scoped Ac Topology
variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {ι : Type} [Finite ι] {y : ι} {L : T.Level}
    {X Y : B.R.N}

-- Allow using both w.val (e.g. via w.property) and NNReal.toReal w
attribute [local implicit_reducible] NNReal.toReal


namespace Desk
variable {A : T.Atlas} [A.Valid]
    {S : Scene y L .bare} {w : NNReal} {a : Date A L w}
    (d : Desk S a)


abbrev I (S : Scene y L .bare) := S.seat.i.toAF
abbrev H (S : Scene y L .bare) (X) := S.seat.wire X

@[implicit_reducible]
def sheet {S : Scene y L .bare} (F G : AF S.R.C S.R.C) :
    Mat S.seat.H S.R.C S.R.C where
  row h := (F.seq (tLeft (I S h))).seq G
  map f := {
    app E := G.map ((I S).map f ▷ₐ F E)
    natural g := by
      change G.map (_ ◁ₐ _) ≫ₐ _ = _ ≫ₐ G.map (_ ◁ₐ _)
      rw [← G.map_seq, ← G.map_seq, wl_seq_wr,wr_seq_wl] }
  map_aid _ _ := by
    change G.map ((I S).map _ ▷ₐ _) = _
    rw [AF.map_aid,tMap_aid,G.map_aid]
    rfl
  map_seq _ _ _ := by
    change G.map ((I S).map _ ▷ₐ _) = G.map _ ≫ₐ G.map _
    rw [AF.map_seq, wr_seq,G.map_seq]
  map_add _ _ _ := by
    change G.map ((I S).map _ ▷ₐ _) = G.map _ + G.map _
    rw [AF.map_add,add_tMap,G.map_add]

abbrev joint := sheet (.id _) d.J.c
abbrev side := sheet d.J.c (.id _)

private theorem ex_left (h) : (tLeft (I S h)).Exact :=
  S.R.exact_left (S.seat.emb.bundle h).obj

private theorem ex_right (hs : S.Good) (E) :
    ((I S).seq (tRight E)).Exact := by
  intro _ _ Z _ _ h
  have : IsBundle (I S Z) := inferInstanceAs (IsBundle (S.seat.emb.bundle Z).obj)
  exact short_wr (hs.seat.exact h) E

private theorem sheet_exact (hs : S.Good) {F G : AF S.R.C S.R.C} (f : F.Exact) (g : G.Exact) :
    (sheet F G).Exact :=
  ⟨fun h => (f.seq (ex_left h)).seq g, fun d => (ex_right hs (F d)).seq g⟩

theorem ex_joint (hs : S.Good) : d.joint.Exact := sheet_exact hs (.id _) d.J.exactC

theorem ex_side (hs : S.Good) : d.side.Exact := sheet_exact hs d.J.exactC (.id _)

def tip (X Y) :
    IsoA (d.joint.row (H S X) (W S Y)) (d.side.row (H S X) (W S Y)) :=
  (d.J.c.iso ((S.seat.ciso X).tensor (.refl _))).trans <|
  (d.beta X Y).trans <|
  (S.seat.ciso X).symm.tensor (.refl _)

private theorem tip_row (X) {Y Y'} (g : Mor Y Y') :
    Rail ((d.joint.row (H S X)).map (S.cf g)) ((d.side.row (H S X)).map (S.cf g))
      (d.tip X Y) (d.tip X Y') := by
  have b := d.bnat (aid X) g
  have e : S.cf (aid X) = aid _ := (wire S).map_aid _
  rw [e] at b
  exact (((Rail.triv _).tensor (.id _)).map d.J.c).step
    (b.step ((Rail.triv _).tensor (.id _)))

private theorem tip_col {X X'} (f : Mor X X') (Y) :
    Rail ((d.joint.col (W S Y)).map (S.seat.wire.map f))
      ((d.side.col (W S Y)).map (S.seat.wire.map f))
      (d.tip X Y) (d.tip X' Y) := by
  have s : Rail ((I S).map (S.seat.wire.map f)) (S.cf f) (S.seat.ciso X) (S.seat.ciso X') :=
    S.seat.ci.natural f
  have b := d.bnat f (aid Y)
  have e : S.cf (aid Y) = aid _ := (wire S).map_aid _
  rw [e,AF.map_aid] at b
  exact ((s.tensor (.id _)).map d.J.c).step (b.step (s.back.tensor (.id _)))

private theorem co_tip (X Y) (p : Sb (I S (H S X))) (q : Sb (W S Y))
    (k :
      let t := (S.seat.ciso X).hom.push p
      (d.beta X Y).hom.push (d.J.c.sub (t.tensor q)) = t.tensor (d.J.c.sub q)) :
    (d.tip X Y).hom.push (d.J.c.sub (p.tensor q)) = p.tensor (d.J.c.sub q) := by
  change (d.J.c.map ((S.seat.ciso X).hom ▷ₐ _) ≫ₐ (d.beta X Y).hom ≫ₐ
    (S.seat.ciso X).inv ▷ₐ _).push _ = _
  rw [Mor.seq_push, ← d.J.exactC.sub_push,Sb.push_tensor,Mor.aid_push,Mor.seq_push,
    k,Sb.push_tensor,Mor.aid_push, ← Mor.seq_push,IsoA.hom_inv,Mor.aid_push]

variable (G : SeriesInput A S)
include G

private theorem sat_row (X) {p x} (hp : Tag S (X := Y) p x) :
    (d.tip X Y).hom.push ((d.joint.row (H S X)).sub p) = (d.side.row (H S X)).sub p := by
  change Mor.push _ (((tLeft _).seq d.J.c).sub _) = (d.J.c.seq (tLeft _)).sub _
  rw [(ex_left _).seq_sub, d.J.exactC.seq_sub, ← Sb.top_tensor, ← Sb.top_tensor]
  apply d.co_tip
  simp only [Mor.push_top,(S.seat.ciso X).hom_epic.range,Sb.top_tensor]
  exact d.beta_lcyl G X hp

private theorem all_row (l : Lamp S) (X) (p : Sb (W S Y)) :
    (d.tip X Y).hom.push ((d.joint.row (H S X)).sub p) = (d.side.row (H S X)).sub p := by
  obtain ⟨Z,g,q,x,hq,rfl⟩ := l.cover.tag p
  have r := d.tip_row X g
  rw [Rail] at r
  rw [((d.ex_joint G.good).row _).sub_push, ← Mor.seq_push,r,Mor.seq_push,
    d.sat_row G X hq, ((d.ex_side G.good).row _).sub_push]

variable [B.Valid] [T.Valid] [ActiveAPI]

private theorem all_col (p : Sb (H S X)) (Y) :
    (d.tip X Y).hom.push ((d.joint.col (W S Y)).sub p) = (d.side.col (W S Y)).sub p := by
  have c := G.good.seat.clear_cut p
  have k : Tag S (S.seat.sub p) (S.see (S.seat.cut p)) :=
    ⟨_,Bundle.d_ne_bot.mp (c.trans_ne EReal.zero_ne_bot), rfl,G.good.seat.sat_cut p⟩
  have i : (I S).Exact := G.good.seat.exact
  have t := d.beta_cyl G Y k ((G.good.clear_seen _).mp c)
  have e := d.co_tip X Y ((I S).sub p) ⊤ (by
    simp only [AF.sub_top,Sb.tensor_top]; exact t)
  rw [AF.sub_top,Sb.tensor_top,Sb.tensor_top] at e
  change Mor.push _ ((((I S).seq (tRight _)).seq d.J.c).sub _) = ((I S).seq (tRight _)).sub _
  rw [(ex_right G.good _).seq_sub, i.seq_sub,i.seq_sub]
  exact e

structure PF extends Mat.Comparison d.joint d.side where
  edge (X Y : _) : app (H S X) (W S Y) = d.tip X Y

theorem pf (l : Lamp S) : Nonempty (PF d) := by
  obtain ⟨t,e⟩ := Mat.extend l.horizon l.vertical (d.ex_joint G.good)
    (d.ex_side G.good) d.tip d.tip_row (fun f => d.tip_col f)
    (fun i => d.all_row G l i) (fun p => d.all_col G p)
  exact ⟨⟨t,e⟩⟩

end Desk
end OAI.NumberTheory.Langlands.FundamentalCurve.AJ
