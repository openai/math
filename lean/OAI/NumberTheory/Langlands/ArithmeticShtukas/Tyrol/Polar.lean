module

public import OAI.NumberTheory.Langlands.Salon
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bend
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise.RawD.Sampling
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Ferry

/-!
# D model

Thin arena podiums for Tyrol. Every rectangle is defined on *all* D
records because it uses the raw trim, which absorbs unsound input.
On stations in proper port (and on rows when sampling), trim does
nothing.

The EP comparison uses the fjord ferry; for change of cabin we
use the bare bend; the rail adds hop and sample via climb and sleigh.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open _root_.CategoryTheory Filter DG
open scoped Ac
open LatticeModifications Place Supply PIT Alps

set_option backward.isDefEq.lazyProjDelta false

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} [QLinear B.N] {g : Foundry B S} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {m : Actual B p} {t : Timbral m} {s : g.Shop}
variable {Flt : Fleet B.rates p} [JacketKit]

namespace Tyrol

open Rise

variable (c : t.DayRights s l y Flt)

def polar : Model t c.mood.polished s l y where
  pod U _x f r := (trim_raw c r).pod c.amber.valid U f
  epic U _x f r := (trim_raw c r).ferry c U f
  pigment z _ _ ρ := t.recore c.amber.valid (z.v, _) ρ
  recore U x f _ ρ r r' :=
    (trim_raw c r).swirl ρ (trim_raw c r') c.amber.valid U f x.W₀

def express (f : Face) : Rail (polar c) f where
  hop U x r r' := (trim_raw c r).climb (trim_raw c r') c.amber.valid U f x.W₀
  scan U V x r α := ((trim_raw c r).sleigh c.amber.valid U V f x.W₀ α).scan f.cone

end Tyrol
end OAI.NumberTheory.Langlands.ArithmeticShtukas
