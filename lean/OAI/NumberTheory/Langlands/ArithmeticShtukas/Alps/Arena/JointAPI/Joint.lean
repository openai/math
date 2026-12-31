module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Common
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Juice
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Dendrite
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Plotter

/-!
# Issuing for multiple edicts

Related variations on `gyroscopy` and `radish`. Compare `Gyro/{Ignition,Secret}`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena

open Filter LatticeModifications Place Supply PIT Gyro Yard
open scoped Ac _root_.Topology

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {m : Actual B p}
variable [QLinear B.N] {g : Foundry B S}

structure JointAPI (x : Rise l y I) (t : Timbral m) (s : g.Shop) (U : UFrame I) : Prop where
  common : HasCommonIssuer x t s U
  permits {J D ι : Type} {M : Machine J} [Zero D] {T : Turnip M} {e : Edict M D ι}
      (juicy : T.Juicy e) (mask : ∀ i, M.Mask i) (good : e.guard.Good e.st.U)
      {Y} (g : Coins M Y) (green : T.green g) :
    permitsSow e.st.U e.guard g
  /-- Under radish conditions and assuming payment also for a second edict,
  obtain a Turnip, with green yielding melon for that edict, with agreements testing bare Eye. -/
  joint {f : Face} {D ι D' ι' : Type} [AddCommGroup D] [Zero D']
      (a : Arena x t s U f D ι) {β : a.Ballot} {G : I → ℝ} {P : a.Blossom}
      (pale : a.Pale)
      (ab : Aboard a.old.st a.office.lamp)
      (basic : (a.edict β).Basic)
      (bank : BankZone U a.hedge.region)
      (verified : ∀ r, a.crew r → r.Verified (a.edict β))
      (passage : a.kiosk.passage.Admits (a.edict β))
      (le : ∀ i, Cloud.normalize (a.H i) ≤ Cloud.normalize (G i))
      (sprinkles : a.Sprinkles G P)
      (booster : Booster a.old.st (a.rd.guard a.v G) P)
      (pollinates : Pollinates (a.edict β) P)
      (e : Edict a.engine D' ι') (station : e.st = a.old.st)
      (guard : (a.rd.guard a.v G).Narrower e.guard U)
      (also : Pollinates e P) :
    ∃ T : Turnip a.engine,
      (∀ peel, T.Strong a.hedge (a.rd.guard a.v G) peel) ∧
      T.Juicy e ∧
      ∀ {z z'} (h k : Shoot a.engine z z'), T.agrees h k →
        ∀ᶠ i in U.f, (a.office.lamp i).eye.map (h.val i).arr =
          (a.office.lamp i).eye.map (k.val i).arr

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena
