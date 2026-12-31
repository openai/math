module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch.Spot
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Rights
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Beam.Lodge

/-!
# Appointments on a desk
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch

set_option autoImplicit false

open DG _root_.CategoryTheory LatticeModifications Cache Sweep Mountain Supply Stereo Emission PIT

variable {I : Type} {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Theme I}

structure Desk (M : Type) (x : Years K S) (U : UFrame I) (m : S.Records)
    extends Lunch M where
  grant : Mountain.Task M → Grant M x U m
  badge : Rigging

namespace Desk

variable {M : Type} {U : UFrame I} {m : S.Records} {t : Twin} {x : Years K S}
  (d : Desk M x U m)
  (o : Thermo t) (p : Perch x U t.fx t.fy m)

variable [GeneralizedBooleanAlgebra M] [MintLaw]

abbrev parcel : Parcel M (o.dialX p) (o.dialY p) :=
  fun τ => o.gift p (d.grant τ) τ
abbrev kite (τ : Mountain.Task M) (l : Aglet I) :=
  o.kite p (d.grant τ) τ l

variable [RoofLaw]

abbrev lot (τ : Mountain.Task M) (l : Aglet I)
    (px : (d.kite o p τ l).x.Rod o.d)
    (py : (d.kite o p τ l).v.Packet) :
    Lotron o.d M (o.dialX p) (o.dialY p) :=
  let k := d.kite o p τ l
  { S := fun ω => (d.kite o p {τ with mask := ω} l).rack.SAt (k.x.wave px τ.label)
    T := k.rack.T py
    line := k.cable px py τ.mask τ.label (d.y τ) τ.a (d.grant τ).rate }

abbrev spot : Spot o.d M (o.dialX p) (o.dialY p) where
  toLunch := d.toLunch
  parcel := d.parcel o p
  badge := d.badge
  home := o.X.home p.ex U m
  license τ σ L :=
    ∃ l px py, ∃ q : (d.kite o p τ l).y.Rod o.d,
      o.Satellite p τ l ∧
      (d.kite o p τ l).y.Tuned py (d.y τ) ∧
      σ = (d.kite o p τ l).y.sonar (d.kite o p τ l).drum q ∧
      L = d.lot o p τ l px py

end Desk


end OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch
