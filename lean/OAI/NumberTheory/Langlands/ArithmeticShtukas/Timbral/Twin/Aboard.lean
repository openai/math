module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Afloat
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Twin
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Fleet.Boundary

/-!
# Twin fleet

The boat and uniforms on a twin. Prefer `r.fleet` syntax for
a raw-year operation; the operation will often then apply to
a general `Yard.Fleet`. Also give the `markD`, `priceD` family
directly on `Twin`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral

open scoped Ac
open LatticeModifications LatticeModifications.Place Coat Display Yard Cloud

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {B : Backdrop} [QLinear B.N] {p : Nat.Primes} {m : Actual B p}
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape} {g : Foundry B S}
variable {t : Timbral m} {s : g.Shop} {x : Host l y}

namespace Twin

variable (r : t.Twin s x) (w : Height)

@[instance_reducible]
def fleet : Fleet where
  toBoat := t.boat r.valid x.1.a x.2 r.z
  K := B.N
  rat := inferInstanceAs (QLinear B.N)
  home := m.emb
  ambient := g.costumer.ambient r.T
  dressD := dress r.CD
  dressA i := dress (r.CA i)

abbrev hold (_ : t.Twin s x) := (keel m x.2).hold

abbrev markD := r.fleet.markD
abbrev markA := r.fleet.markA
abbrev markDs := r.fleet.markDs
abbrev markAs := r.fleet.markAs
abbrev priceD := r.fleet.priceD
abbrev priceA := r.fleet.priceA
abbrev priceDs := r.fleet.priceDs
abbrev priceAs := r.fleet.priceAs

abbrev loA := r.fleet.loA
abbrev hiA := r.fleet.hiA
abbrev J := r.fleet.J

end Twin

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral
