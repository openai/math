module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AJ.DrumLift
public import OAI.NumberTheory.Langlands.FundamentalCurve.AJ.Lower.SceneLower

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SubSat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree

/-! # Section evaluation and restriction -/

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

abbrev lift (x : (S.bundle X).Cut) := (d.gen X).pull (d.J.cut x)

theorem seen (x : (S.bundle X).Cut) :
    S.see (d.lift x) = A.jet y w a.lift (S.see x) :=
  d.read x

variable {x : (S.bundle X).Cut} (hx : (S.bundle X).Rational x)
include hx

theorem rat : (S.bundle _).Rational (d.lift x) :=
  (d.J.rational_cut hx).pull _ _

theorem pull :
    (d.ev X).pull (d.J.sub ((S.bundle X).sat x)) = (S.bundle _).sat (d.lift x) := by
  rw [d.J.sub_sat hx]
  exact ((d.J.rational_cut hx).sat_pull _ _).symm

theorem push :
    (d.ev X).push ((S.bundle _).sat (d.lift x)) = d.J.sub ((S.bundle X).sat x) := by
  rw [← d.pull hx, (d.ev_epi X).push_pull]

variable (H : SeriesInput A S)
include H

theorem saturated
    {g : (S.bundle (X ⊗ₒ A.tapeWire w)).Cut}
    (hg : (S.bundle _).Rational g)
    (join : S.see g ⊔ (A.vertical y).den w a.lift X = A.jet y w a.lift (S.see x))
    (fair : Fair (T.d y) (S.see g) ((A.vertical y).den w a.lift X)) :
    (d.ev X).push ((S.bundle _).sat g) = d.J.sub ((S.bundle X).sat x) := by
  have e : g ⊔ (d.gen X).ker = d.lift x := S.see_injective
    (by rw [S.sup_seen, d.den H, join, d.seen])
  rw [← d.den H,Fair, ← S.sup_seen, ← S.inf_seen] at fair
  rw [← H.good.degree, ← H.good.degree, ← H.good.degree, ← H.good.degree] at fair
  have s := (fair_iff hg ((S.bundle _).rational_ker (d.batchObj X) (d.ev X))).mp fair
  rw [Bundle.sat_ker] at s
  rw [← d.push hx, ← e, ← s, ← Mor.pull_push, (d.ev_epi X).push_pull]

theorem sections [B.Valid] [T.Valid] [ActiveAPI] :
    ∃ g : (S.bundle (X ⊗ₒ A.tapeWire w)).Cut,
      S.see g = A.sections y w.property (S.see x) ∧
      (S.bundle _).Clear g ∧
      (d.ev X).push ((S.bundle _).sat g) ≤ d.J.sub ((S.bundle X).sat x) ∧
      ∀ h, 0 ≤ h → Lower (S.bundle X) x h → a.f.mass + h < w →
        (d.ev X).push ((S.bundle _).sat g) = d.J.sub ((S.bundle X).sat x) := by
  obtain ⟨t,c⟩ := H.more.stage (H.good.stage_seen x) w
  obtain ⟨g,e⟩ := (H.good.shows _).mpr t
  have cg := (H.good.clear_seen g).mpr (e.symm ▸ c)
  have rg := Bundle.d_ne_bot.mp (cg.trans_ne EReal.zero_ne_bot)
  refine ⟨g,e,cg,?_,?_⟩
  · rw [Mor.push_le_iff, d.pull hx, rg.sat_le_sat (d.rat hx), ← S.le_seen, d.seen, e]
    exact H.laws.sections_le a.room.le _
  · intro h hn lo hw
    have hk := lo.product H.good hx hn
    have hf : a.lift.mass < w + -h := by simpa [a.mass, ← sub_eq_add_neg, lt_sub_iff_add_lt]
    apply d.saturated hx H rg
    · rw [e]
      exact (H.laws.generated a.room.le hk hf.le).symm
    · rw [e]
      exact H.solid.eval a ((H.good.rat_seen _).mp hx) hk hf

theorem restriction {b : Date A L w} (h : a.Earlier b) (e : Desk S b)
    {g : Mor e.V.obj d.V.obj} (eq : e.π ≫ₐ g = d.π) :
    ((S.bundle X).obj ◁ₐ g).push (e.J.sub ((S.bundle X).sat x)) =
      d.J.sub ((S.bundle X).sat x) := by
  have sq : e.ev X ≫ₐ (S.bundle X).obj ◁ₐ g = d.ev X := by
    rw [Drum.ev, Mor.seq_assoc, ← tMap_seq, Mor.aid_seq, eq]; rfl
  rw [← e.push hx, ← Mor.seq_push, sq]
  apply d.saturated hx H (e.rat hx)
  · rw [e.seen]
    exact h.restrict H.laws _
  · rw [e.seen]
    exact H.solid.restrict h ((H.good.rat_seen _).mp hx)

end Desk
end OAI.NumberTheory.Langlands.FundamentalCurve.AJ
