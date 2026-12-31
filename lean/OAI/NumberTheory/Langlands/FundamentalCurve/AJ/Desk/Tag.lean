module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AJ.Beta
public import OAI.NumberTheory.Langlands.FundamentalCurve.AJ.Desk.DeskEval

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ShortDegree
import OAI.NumberTheory.Langlands.SatTensor
import OAI.NumberTheory.Langlands.FundamentalCurve.Arc.ArcBasic

/-! # Saturations tagged by generic predicates -/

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


def Tag (S : Scene y L .bare) {X} (p : Sb (W S X)) (x : (T.prod ι).pred X) : Prop :=
  ∃ z, (S.bundle X).Rational z ∧ S.see z = x ∧ (S.bundle X).sat z = p

namespace Tag

theorem via {B} (e : IsoA B.obj (W S X)) {p x} {z : (B : S.R.Bundle).Cut}
    (hz : B.Rational z) (eq : B.sat z = p)
    (see : S.see ((B.map (S.bundle X) e.hom).push z) = x) :
    Tag S (e.hom.push p) x := by
  subst p
  exact ⟨_,hz.push _ _, see, B.sat_push _ (B.satMono_of_isIso _ e.hom_isIso) hz⟩

variable {x : (T.prod ι).pred X} {p q} (h : Tag S p x)
include h

theorem uniq (k : Tag S q x) : p = q := by
  obtain ⟨z,_,e,rfl⟩ := h
  obtain ⟨z',_,e',rfl⟩ := k
  rw [S.see_injective (e.trans e'.symm)]

theorem push (e : IsoA X Y) :
    Tag S ((S.cf e.hom).push p) ((T.prod ι).map e.hom x) := by
  obtain ⟨z,r,rfl,k⟩ := h
  exact via ((S.F.toAF.seq S.R.obj).iso e) r k (S.push_seen z e.hom)

theorem lcyl (Y) :
    Tag S ((S.pairIso Y X).hom.push ((tLeft (W S Y)).sub p)) ((T.prod ι).ten.lcyl Y x) := by
  obtain ⟨z,r,rfl,rfl⟩ := h
  have t := (S.bundle Y).rational_top
  apply via _ (t.tensor r)
  · rw [t.sat_tensor r,Bundle.sat_top,Sb.top_tensor]
  rw [Sb.top_tensor]
  exact S.lcyl_seen z Y

theorem cyl (Y) :
    Tag S ((S.pairIso X Y).hom.push ((tRight (W S Y)).sub p)) ((T.prod ι).ten.cyl Y x) := by
  obtain ⟨z,r,rfl,rfl⟩ := h
  have t := (S.bundle Y).rational_top
  apply via _ (r.tensor t)
  · rw [r.sat_tensor t,Bundle.sat_top,Sb.tensor_top]
  rw [Sb.tensor_top]
  exact S.cyl_seen z Y

theorem jet :
    ∃ r, Tag S r (A.jet y w a.lift x) ∧ (d.ev X).push r = d.J.sub p := by
  obtain ⟨z,hz,rfl,rfl⟩ := h
  exact ⟨_, ⟨_, d.rat hz, d.seen z, rfl⟩, d.push hz⟩

theorem flat [B.Valid] [T.Valid] [ActiveAPI] (H : SeriesInput A S)
    (cx : (T.const y).mem x) :
    ∃ r, Tag S r ((T.prod ι).ten.cyl (A.tapeWire w) x) ∧ (d.ev X).push r = d.J.sub p := by
  obtain ⟨z,hz,rfl,rfl⟩ := h
  obtain ⟨g,e,c,_,j⟩ := d.sections hz H
  rw [H.more.clear cx] at e
  refine ⟨_, ⟨g, Bundle.d_ne_bot.mp (c.trans_ne EReal.zero_ne_bot), e, rfl⟩,
    j 0 le_rfl ?_ (by simpa using a.broad)⟩
  refine ⟨z,le_rfl,(H.good.clear_seen z).mpr cx,fun p hp hq => ?_⟩
  exact (hq.antisymm hp).symm ▸ le_rfl

end Tag

def re (Y) : Mor (W S (Y ⊗ₒ A.tapeWire w)) (d.J.c (W S Y)) :=
  d.ev Y ≫ₐ (d.J.ciso Y).inv

private theorem step {p : Sb (W S X ⊗ₒ W S Y)} {r z}
    (hr : Tag S r z)
    (joint : (d.ev (X ⊗ₒ Y)).push r = d.J.sub ((S.pairIso X Y).hom.push p))
    {q}
    (sep : Tag S ((S.pairIso X (Y ⊗ₒ A.tapeWire w)).hom.push q)
      ((T.prod ι).map (tAssoc ..).hom z)) :
    (d.beta X Y).hom.push (d.J.c.sub p) = (W S X ◁ₐ d.re Y).push q := by
  have e : (part S X Y (A.tapeWire w)).hom.push r = q := by
    change (S.cf _ ≫ₐ (S.pairIso ..).inv).push _ = _
    rw [Mor.seq_push, (hr.push (tAssoc ..)).uniq sep, ← Mor.seq_push,
      IsoA.hom_inv, Mor.aid_push]
  rw [beta,IsoA.trans_hom,Mor.seq_push,AF.iso_hom, ← d.J.exactC.sub_push,
    IsoA.trans_hom,Mor.seq_push]
  rw [BasedAddMap.sub] at joint
  rw [← joint,IsoA.trans_hom,Mor.seq_push, ← Mor.seq_push (d.ev _) _ _]
  have k := d.split_ev X Y
  rw [Rail] at k
  rw [k, Mor.seq_push,e,re,wl_seq,Mor.seq_push]
  rfl

variable (H : SeriesInput A S)
include H

theorem beta_lcyl (X) {p x} (h : Tag S (X := Y) p x) :
    (d.beta X Y).hom.push (d.J.c.sub ((tLeft (W S X)).sub p)) =
      (tLeft (W S X)).sub (d.J.c.sub p) := by
  obtain ⟨_,hr,j⟩ := (h.lcyl X).jet d
  obtain ⟨r,s,e⟩ := h.jet d
  have t := s.lcyl X
  unfold Atlas.jet at t
  rw [← (H.laws.ready a.room.le).wCut_lcyl] at t
  rw [d.step hr j t]
  change ((tLeft _).map _).push _ = _
  rw [← (S.R.exact_left (W S X)).sub_push, re, Mor.seq_push,e,BasedAddMap.sub,
    ← Mor.seq_push,IsoA.hom_inv,Mor.aid_push]

theorem beta_cyl [B.Valid] [T.Valid] [ActiveAPI] (Y) {p x} (h : Tag S (X := X) p x)
    (c : (T.const y).mem x) :
    (d.beta X Y).hom.push (d.J.c.sub ((tRight (W S Y)).sub p)) =
      (tRight (d.J.c (W S Y))).sub p := by
  obtain ⟨_,hr,j⟩ := (h.cyl Y).flat d H ((T.const y).cyl Y c)
  have t := h.cyl (Y ⊗ₒ A.tapeWire w)
  rw [← (T.prod ι).ten.cyl_assoc] at t
  have ep : (d.re Y).Epic := (d.ev_epi Y).seq (d.J.ciso Y).inv_isIso.epic
  rw [d.step hr j t, ← Sb.tensor_top, Sb.push_tensor, Mor.aid_push,
    Mor.push_top, ep.range,Sb.tensor_top]

end Desk
end OAI.NumberTheory.Langlands.FundamentalCurve.AJ
