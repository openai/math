module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Agora.Local
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RX.Stitch
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RX.Mounted
public import OAI.NumberTheory.Langlands.LatticeModifications.Install
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Olympus.Chamber

/-!
# Era aperture

Reception in an Olympus. Passive year hatch from a block lock,
and receiver for annual active cuts in either direction.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas
open scoped Ac
open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup
open Diagonal WireSys RX
variable {F : Type} [Field F] [NumberField F] {cfg : Config F}
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]

open Display Filter _root_.Topology

namespace Agora
variable (W : Agora cfg) (d : Donor W.T.K) (h : d.p ∉ cfg.S₀)
variable {A : Stock W.bg.N.op W.store}

theorem answerH_stitch [W.Installed] {G : WireSys W.bg.N}
    (g : Console W.M G.op A) (σ : G.Spec (W.tuneF d h))
    (w : Place.Size) {X} (x : A.sys.pred X) :
    W.answerH d h g σ w x =
      (stitch ((W.act d h).fullIssuer (W.bright d h).full)
        w (W.knob d h) g σ).sp x :=
  output_actual (W.act d h).toPodium w (W.bright d h).full (W.knob d h)
    (W.fit d.p d.eval).firm g σ x

theorem knob_seed [W.Installed] :
    (W.knob d h).ρ.region W.seed ≤ (W.act d h).seed :=
  ((W.fit d.p d.eval).serves.region seedLane).trans_le
    (inf_le_right.trans_eq (W.fit d.p d.eval).seed.symm)

abbrev rxKit : Fieldkit W.B := { W.bg with }

abbrev tunerRX (S) (hs : d.p ∉ S) :
    RX.Tuner (W.T.levelLock S) d.p (W.tuneF d h) (W.act d h).R (W.act d h).emb where
  track := (W.mic d h S hs).r
  adapt := (W.act d h).toThrough
  full := (W.bright d h).full
end Agora

variable [Serre.Available.{0}] [Brew] [Blend]

namespace Olympus
variable (W : Olympus cfg)

class Reception : Prop where
  host (d h) : (W.t d h).Valid
  mount (d h S hs) : Mounted (k := W.rxKit) (d := W.act d h)
    (W.tunerRX d h S hs) (host d h)
  spin (d h S hs) : RX.Rotates (k := W.rxKit) (d := W.act d h) (W.tunerRX d h S hs)
  mute (d h S hs) {J I : Type} [Finite J] [(W.T.levelLock S).CanFold]
    (y : J) (U : UFrame I) (n : I → Mark d.p) (ls : I → J → ℤ) :
    Mark.Hushed U n → (mount d h S hs).Muffled y U n ls

variable [W.Reception] (d : Donor W.T.K) (h : d.p ∉ cfg.S₀)

theorem rxValid : (W.t d h).Valid := Reception.host ..

abbrev receiver [W.Installed] : Receiver (W.t d h) W.M0 where
  valid := W.rxValid d h
  full := (W.bright d h).full
  knob := W.knob d h
  firm := (W.fit d.p d.eval).firm

variable {A : Stock W.bg.N.op W.store}

theorem ink_seed [W.Installed] {G : WireSys W.bg.N}
    (g : Console W.M G.op A) (n : Mark d.p)
    (f : Hatch (W.t d h) G n.a) (C : Cabin) {X} {x : A.sys.pred X}
    (hx : (A.ctrl.storage X).Supports W.seed x) :
    let D := seat (W.t d h) n C
    (D.armor.ctrl n.w).Supports (X := D.wire X) D.seed
      (((W.receiver d h).ink g n f C).sp x) :=
  ((W.receiver d h).ink_support g n f C hx).mono
    ((C.V.diagStore _).mono (W.knob_seed d h))

variable (S : Finset Nat.Primes) (hs : d.p ∉ S)

theorem mounted : Mounted (k := W.rxKit) (d := W.act d h)
    (W.tunerRX d h S hs) (W.rxValid d h) := Reception.mount (W := W) d h S hs

variable {J : Type} [Finite J] [(W.T.levelLock S).CanFold]
variable (g : Console W.M ((W.T.levelLock S).prod (Option J)).op A)

local notation "G" => Tower.Lock.prod (W.T.levelLock S) (Option J)
variable (y : J) (ℓ : J → ℤ) (a : Band (chart d.p))

/-- Passive ingress to all the D-chambers over this band. -/
abbrev hatch : Hatch (W.t d h) G a :=
  (W.mounted d h S hs).hatch y ℓ a

/-- Thus in particular the active ink is preserved under Cabin recore. -/
theorem overcast : Overcast (W.hatch d h S hs y ℓ a) :=
  (W.mounted d h S hs).overcast y ℓ a

variable {X : W.B.R.N}

theorem hatch_movie (C : Cabin) (x : (G).pred X) :
    unveil _ _ ((W.hatch d h S hs y ℓ a C).sp x) =
      box ((W.t d h).scene a C) (W.act d h).emb
        (fun j => (W.mic d h S hs).r.demo y ℓ x j.2) :=
  rfl

variable [RankQuotients.{0}] [W.T.SecantLaws] in
theorem dist_hatch {I : Type} {U : UFrame I} {ls : I → J → ℤ}
    (he : Pulse.PartialEscape U ls y)
    (a : I → Band (chart d.p)) (C : I → Cabin) (x z : (G).pred X) :
    Tendsto (fun i => dist ((W.hatch d h S hs y (ls i) (a i) (C i)).sp x)
      ((W.hatch d h S hs y (ls i) (a i) (C i)).sp z)) U.f (𝓝 (dist x z)) :=
  (W.mounted d h S hs).dist_hatch y he a C x z

end Olympus
end OAI.NumberTheory.Langlands.ArithmeticShtukas
