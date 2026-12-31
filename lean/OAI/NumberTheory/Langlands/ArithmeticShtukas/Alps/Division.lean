module

public import OAI.NumberTheory.Langlands.Keep
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Production

/-!
# Bare through residues to horizontal roll tests

The premise is a residue equality on
*parameters* (not just their evaluations).
-/

@[expose] public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open Filter LatticeModifications Place Supply PIT
open scoped Ac

section

variable {I D ι : Type} {M : Machine I} [AddCommGroup D]
variable {H : I → Heart}

def HorizontalBlur (B : Playbill M D ι) (eyes : ∀ i, (M.bench i).Eye (H i)) :=
  ∀ {a b} (f g : B.grove.edge a b),
    (∀ᶠ i in B.edict.st.U.f,
      (eyes i).map (f.shoot.val i).arr = (eyes i).map (g.shoot.val i).arr) →
    ∀ d p, B.roll.live (a,d) p → B.roll.live (b,d) p →
      B.roll.stroke (.horizontal f d) p = B.roll.stroke (.horizontal g d) p

end

class DivisionKit : Prop where
  blur
    [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
    [GenericKit.{0}] [VelocityKit.{0}]
    {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {B : Backdrop} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {I : Type} {U : UFrame I} {m : Actual B p} {t : Timbral m}
    [QLinear B.N] {g : Foundry B S} {s : g.Shop} {f : Face}
    {x : Rise l y I} {D ι : Type} [AddCommGroup D]
    {a : Arena x t s U f D ι}
    (manor : a.Manor) (β : a.Ballot) (u : x.Reads) :
    (a.bill β u).Setup → HorizontalBlur (a.bill β u) ((.bare : x.Season).eyes t)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
