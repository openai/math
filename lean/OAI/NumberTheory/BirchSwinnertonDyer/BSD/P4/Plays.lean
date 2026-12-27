module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.PGood
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Wind
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Plays
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.TranslationStamp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.SurfMist
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Freq
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LegTwist.Cuts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.AInf.Theta

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.PlayLift

/-!
# Leg evaluation of the wind

An operator playing the algebraic label z on an interval acts on the
corresponding simple leg slot as the phase scalar taking those labeled
values. Concretely this means a family of relations

     W(e) wind(f) = W(β)

whenever, on each phase and leg in range,
`θ(e)·g⁻¹z = θ(β)`. The notation here suppresses shift accounting.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open SharedCat P2 P3 _root_.CategoryTheory CategoryTheory
open Common.Hodge

/-- Mist acting on any p-window slot. -/
abbrev Sense.mist {R : Realization} [R.World] {p : Nat.Primes}
    {I : Type} [Finite I] [LinearOrder I]
    (S : Sense R p I) (w : Wrd I) (i : I) {ps}
    (l : QSlot.Live (S.X w) [S.net.c i] ps) :
    Mist p →+* End (QSlot (S.X w) ps) :=
  (TowerEnd.slot ps l).comp (((S.sky w).op i).comp (Mist.red p S.n))

/-- The cut of a log-frequency interval, on one axis. -/
abbrev STw.logCut (p : Nat.Primes) {a b : ℝ} (h : a ≤ b) :
    Cut (STw p Unit) :=
  LegTwist.legCut () ⟨Leg.band a b, Leg.band_nonneg.mpr h⟩

namespace Sense
variable {R : Realization} [R.World] {p : Nat.Primes}
variable (S : Sense R p Unit) (w : Wrd Unit)
variable {d : Pole} {a b : ℝ}

/-- Wind plays z on a simple leg slot; exact, including all finite precisions. -/
theorem wind_plays (h : a ≤ b) (hd : 0 ≤ d)
    (l : QSlot.Live (S.X w) [S.net.c ()] [STw.logCut p h])
    {f : R.OSat S.dir d} {z : Qbar}
    (hf : (R.ops S.dir).Plays (PGood p) f.motion
      ⟨⟨Real.exp a, Real.exp b⟩, Real.exp_le_exp.mpr h⟩ z)
    {e β : Mist p}
    (hz : ∀ q j, freqVal q j ∈ Set.Ico a b →
      (AInf.leg j (β q) : Cp p) = (AInf.leg j (e q) : Cp p) * q.readRep z) :
    ((S.wind w f).qslot _).append (S.mist w () l e) =
      (Sat.ofNat (S.mist w () l β)).relax (_root_.map_nonneg (STw.path p) hd) := by
  exact S.spray_plays w h hd hf hz

/-- Vanishing version (permits negative fees). -/
theorem wind_plays_zero (h : a ≤ b)
    {f : R.OSat S.dir d}
    (hf : (R.ops S.dir).Plays (PGood p) f.motion
      ⟨⟨Real.exp a, Real.exp b⟩, Real.exp_le_exp.mpr h⟩ 0) :
    (S.wind w f).qslot [STw.logCut p h] = 0 := by
  exact S.spray_plays_zero w h hf

end Sense
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
