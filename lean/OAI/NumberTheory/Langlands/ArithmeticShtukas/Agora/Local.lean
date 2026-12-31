module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Agora.Depot
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording.Solo
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RX.Output

/-!
# Local actual negative responses

* `answerV`: amplified annual response at one *point* of a recording
  of a solo specialization, negative Armor.
* `answerH`: likewise given an arbitrary local pitch.

The definitions file for vertical and horizontal protocols.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas
open scoped Ac
open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup
open Diagonal WireSys RX
variable {F : Type} [Field F] [NumberField F] {cfg : Config F}
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]

namespace Agora
variable (W : Agora cfg) (d : Donor W.T.K) (h : d.p ∉ cfg.S₀)
variable {A : Stock W.bg.N.op W.store}
variable (S : Finset Nat.Primes) (hs : d.p ∉ S)
variable {J : Type} [Finite J] [(W.T.levelLock S).CanFold]
variable (g : Console W.M ((W.T.levelLock S).prod (Option J)).op A)

abbrev pickupV (y : J) (ℓ : J → ℤ) (z : Cyc.Pt d.p) :
    Pickup (W.act d h).toPodium ((W.T.levelLock S).prod (Option J)) :=
  fun p => (W.mic d h S hs).r.demo y ℓ p z

def answerV (y : J) (ℓ : J → ℤ) (z : Cyc.Pt d.p)
    (w : {x : ℝ // 0 < x}) {X} (x : A.sys.pred X) :
    (shields (W.act d h).toPodium w).pred X :=
  output (W.act d h).toPodium w (W.bright d h).full (W.knob d h)
    g (W.pickupV d h S hs y ℓ z) x

variable {G : WireSys W.bg.N}

/-- Generic system of the actual host (positive). -/
abbrev tuneF := ((W.act d h).cast.seq (genT (W.act d h).R.C)).wireSys

abbrev pickupH (σ : G.Spec (W.tuneF d h)) :
    Pickup (W.act d h).toPodium G := fun p => σ.sp p

def answerH (g : Console W.M G.op A) (σ : G.Spec (W.tuneF d h))
    (w : {x : ℝ // 0 < x}) {X} (x : A.sys.pred X) :
    (shields (W.act d h).toPodium w).pred X :=
  output (W.act d h).toPodium w (W.bright d h).full (W.knob d h)
    g (W.pickupH d h σ) x

end Agora
end OAI.NumberTheory.Langlands.ArithmeticShtukas
