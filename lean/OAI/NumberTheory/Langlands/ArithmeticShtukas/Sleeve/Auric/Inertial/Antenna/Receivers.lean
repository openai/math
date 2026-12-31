module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Auric.Inertial.Antenna

/-! # Wave payloads -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve

open LatticeModifications Emission Reservoir _root_.CategoryTheory
open scoped Water CloudYears
variable [WaterLaw] {K : Ac.{0}} [Tensor K] {ι : Type} {S : Theme ι}
  {A : ι → Cloud} [∀ i, QLinear (A i).C] {U : UFrame ι}

open Supply PIT DG Sweep Mountain Probe
variable [U.CI] [MintLaw] [RoofLaw]

namespace Auric

namespace Inertial.Antenna

variable [PricingAPI] {x : Auric K S A U} {X : x.Inertial} {d : ℕ}
  (a : X.Antenna d) (w : Width) (u : ℚ)

abbrev tap := X.waveT a.rods u w

lemma paid [FundingAPI] (z) :
    ∃ e, ((x.dial w).price z).Sends (dPrice U (line A) w) (a.tap w u) e := by
  obtain ⟨_, c, -⟩ := a.shared w
  obtain ⟨F, f, ⟨i⟩⟩ := c.replay u
  obtain ⟨e, k⟩ := Sonar.toll d z u
  have p := (k c.truePrice).sends.of_iso i
  exact ⟨e, fun _ _ h => f.ge_iff.mp (p.ge h), fun _ _ h => f.low_iff.mp (p.low h)⟩

lemma pure (v : x.V) (h : (x.bill w).roll.live v (a.wave w u)) :
    (dPrice U (line A) w).Icc 0 0 ((a.tap w u).obj ((x.gen w).obj v)) := by
  let c := x.x.chart U x.F x.m w
  let : c.U.CI := X.ship.ci
  let r := River.Boat.voucher (F := c) ((X.ship.sweet w).ready .direct) (a.wave w u)
  let i := r.iso v h
  have via {P : Price (D U (line A) w).triCat} {a b} (e : a ≅ b) (k : P.Icc 0 0 a) :
      P.Icc 0 0 b :=
    ⟨fun _ l => P.high_iso (k.1 l) e, P.low_iso k.2 e⟩
  apply via i.symm
  exact (Db.step_integral U (ap (line A) w)).pure_iHeart (Db.stepUnit U _ _)
