module

import OAI.NumberTheory.Langlands.FunctorStrict

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Power.Steward
public import OAI.NumberTheory.Langlands.LatticeModifications.Atrium.Rote
public import OAI.NumberTheory.Langlands.LatticeModifications.Install
public import OAI.NumberTheory.Langlands.LatticeModifications.Warehouse.Equip
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.PaidOut
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Chorus
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.StandardLaw.Main
import OAI.NumberTheory.Langlands.LatticeModifications.HumRank
import OAI.NumberTheory.Langlands.LatticeModifications.Palace.HumPoster
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Retrolaw.Unary
import OAI.NumberTheory.Langlands.Stock.RoteConsole

/-!
# Feeder line
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Couture

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
variable (W : Hanger g)

open Pair Illum

set_option backward.isDefEq.lazyProjDelta false

lemma lease (h : W.Chorus)
    (d : Donor W.T.K) (hd : d.p ∉ g.S₀) (p : (W.act d hd).Polished) :
    ((W.act d hd).plate p W.shop (W.scope d hd)).Lease (.id W.B.R.N.op) :=
  fun _ w _ => (h.team d hd w).rote

theorem current [Supply.StandardLaw] [RecountLaw]
    [AllLengths W.B.R.N.op] [AccoladeLaw W.B.R.N.op]
    (h : W.Chorus) (r : Recognition (N := W.B.R.N.op) W.regSky (.id _)) :
    W.Power where
  lease := W.lease h
  drift s := by
    refine ⟨trivial,r.bright.inert,_,s.rUp,?_⟩
    intro v ok
    have o : (County.absolute v.plain).OK Supply.mainU := ok.plain
    exact ⟨Supply.StandardLaw.main_valid, ok, s.law.toBasicLaw, s.plus,
      s.rUp.noon o, s.rRad o⟩
  loaded s _ t k _ a _ :=
    ⟨a.fair, earned (r := W.windrose) r (acclaim s h t k a)⟩

variable [W.B.Valid] [W.T.Valid] [Law.PortCriterion] [RC.HorizontalAPI]
    [AllLengths W.B.R.N.op]

theorem chorus [W.Installed] [W.Equipped] [W.Practiced] : W.Chorus where
  solo :=
    let r := Retrolaw.unary W.rdress.m
    W.hall.hum_look W.rdress r.1 r.2
  team d _ w := by
    have : W.toPalace.Practiced := ‹W.Practiced›
    have : AllLengths W.toPalace.B.R.N.op := ‹AllLengths W.B.R.N.op›
    refine W.hum_poster d.p d.eval w ?_
    have h := (W.fit d.p d.eval).aligned
    rw [W.rank_eq] at h
    exact h

omit [VelocityKit] [AllLengths W.B.R.N.op] in
theorem recognition (join : Law.JoinPrinciple W.B.R.N.op) (b : W.regSky.Bright) :
    Recognition (N := W.B.R.N.op) W.regSky (.id _) :=
  let r := Retrolaw.unary W.rdress.m
  ⟨b, ⟨r.1.len_eq, join, W.rdress.console.rote _ r.2⟩, by
    change ((TFun.id _).seq W.rdress.m.wire).HC
    rw [TFun.id_seq]
    exact Retrolaw.hc W.rdress.m⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger
