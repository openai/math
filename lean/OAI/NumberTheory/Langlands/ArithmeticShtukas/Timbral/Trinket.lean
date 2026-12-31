module

meta import OAI.NumberTheory.Langlands.ArithmeticShtukas.PalisadeTools.FinishTyped

public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Weight
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Relay
public import OAI.NumberTheory.Langlands.Low.Door.Bight

/-!
# Tag through recore
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral
open Filter LatticeModifications
open scoped Ac
open Place Podium Yard Low Supply
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {B : Backdrop} [QLinear B.N] {p : Nat.Primes} {m : Actual B p}
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape} {g : Foundry B S}
variable (t : Timbral m) (v : t.Valid) (s : g.Shop) (x : Host l y)
variable {b : Cabin} (j : b.Reindex x.2)
variable {e : Size}

abbrev hatch := (t.hereBack x).minus.door

def shaft : Door.Tunnel (t.hatch x) (t.hatch (x.swap b)) where
  e := t.recast x j
  clear := t.recast_clear v x j

variable (g) in
abbrev Trinket (e) := (t.here x).FieldTag (t.hereBack x) g e

abbrev snatch (u : t.Trinket g x e) : t.Trinket g (x.swap b) e :=
  fun a => (t.shaft v x j).wash (X := (t.here x).Coil g a) e.property (u a)



abbrev gold (u : t.Trinket g x e) (w) := Podium.dye (t.hereBack x) w u

open scoped PalisadeTools

lemma gold_snatch (u : t.Trinket g x e) (w) (h : cool (t.hereBack x) u) (a) :
    (t.passage v x j).redirect e ((t.here x).Coil g a) (t.gold x u w a) =
      t.gold (x.swap b) (t.snatch v x j u) w a := by
  let := (t.here x).minusQ
  let := (t.here (x.swap b)).minusQ
  finish_typed (t.shaft v x j).tint_showed (X := (t.here x).Coil g a) (e := e) (p := u a) (h a) w

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral
