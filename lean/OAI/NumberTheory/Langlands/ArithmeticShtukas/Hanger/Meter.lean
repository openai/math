module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Booking
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Routes
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Claim
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Salary

/-!
# Claiming a salary on the regular side

The salary of an absolute stationary appointment specializes to the
regular claim. Thus a BP score for that claim can be read off from
BP scores at fixed-width terminals (`Rating.salaried`).

It's the *unscaled* salary and *unscaled* claim that are equal.
For BP travel we divide both by the toll.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup
open Supply Emission Couture

variable {I : Type} {U : UFrame I}

lemma meter_far (U : UFrame I) (m : I → Multiplier) :
    (Draw.after U).Far (Draw.width m) :=
  Filter.Eventually.of_forall (Draw.tendsto U m)

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]

open Lab XP

variable (W : Hanger g)
variable (d : Donor W.T.K) (hd : d.p ∉ g.S₀) (sd : g.setup.Strong d.p)

variable (p : AbsPlan g W.T.K) (v : Visit g W.T.K) (B : Face)
  (X : Col → g.clock.Color)
  {y : ℕ → g.setup.QuakeShape} (t : Terrain (W.scope d hd) y)

local notation "P" => W.absolutely d hd sd p v B X t
local notation "Q₁" => W.Q d hd

variable (pol : (W.absolutely d hd sd p v B X t).act.Polished)

lemma absolutely_hitch :
    (P).hitch pol = W.rHitch d hd :=
  rfl

lemma absolutely_step (U : UFrame I) (m : I → Multiplier) :
    (P).step pol (Draw.after U) (Draw.width m) = (Q₁).rMeter (W.rHitch d hd) U m :=
  rfl

variable {c : Seal.Mode}
variable (T : (W.Q d hd).film.Tariff (bareDepot W.bg.N.op c))

lemma absolutely_salary (A : Face) (m : I → Multiplier) (i : W.Rgov.Pad U) :
    (P).salary pol T A (Draw.after U) (Draw.width m) i =
      (Q₁).rClaim (W.rHitch d hd) T m A B (fun _ => t) i :=
  rfl

variable {W d hd sd p v B X t pol T}

lemma premium_rClaim {A : Face} {o : W.rseat.Opals} {a : ℚ} {z : Seal.Mode}
    {s : BP.Spec (Option A)} {k : ℝ}
    (h : (P).Salaried pol A o a c z s k T)
    (ne : A.Nonempty) (m : I → Multiplier) {i : W.Rgov.Pad U}
    (hi : (W.Rgov.rPatch (.absolute p) ⟨B, fun _ => X⟩).Fits ⊤ A B i) :
    BP.Premium c (railPath A) ((W.rseat.lights o I).gadget U A a i.data z)
      s k ((P).toll A) ((Q₁).rClaim (W.rHitch d hd) T m A B (fun _ => t) i) :=
  h.premium (meter_far U m) ne hi

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger
