module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise.Pennant
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise.Tack

/-!
# A rig for tacking through recore
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
open Filter LatticeModifications
open scoped Ac
open PIT Supply Place
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {r : x.Forms t} {j : x.Season}
variable {D ι : Type}
variable {hp : m.Polished} {v : t.Valid}

variable {k : Cabin} {ρ : k.Reindex x.cabin}
namespace Rise
open Timbral Cart Yard
namespace Tack
variable (b : x.Tack s v ρ r)
include b
variable [JacketKit]
open Vista

abbrev Hotel {i} (p : b.rd.pk i) := p.Housed (r.tray i).kit.tokens

abbrev Hop {i} (p : b.rd.pk i) (q : b.rd'.pk i) := (b.courier i).pkt p = q

def Voyage (U : UFrame I) (p : b.rd.gang) (p' : b.rd'.gang) : Prop :=
  ∀ᶠ i in U.f, b.Hop (p i) (p' i) ∧ b.Hotel (p i)

/-- Recore-posting template over two pennants. Mast on left;
right is native. -/
structure Lugger (U : UFrame I) (a c : Pennant I) (z : x.Pose v) (w : (x.recore k).Pose v)
    (d : a.Forecast b.rd D) (d' : c.Forecast b.rd' D) where
  l : AF (a.current z U).plan.cat (c.current w U).plan.cat
  exact : l.Exact
  cost X : elen _ (l X) = elen _ X
  iso {p p'} : b.Voyage U p p' →
    IsoA (l (a.fleet z U b.rd p)) (c.fleet w U b.rd' p')
  price {p p'} (h : b.Voyage U p p') (u : a.Drop b.rd p) y e :
    (∀ᶠ i in U.f, d y e i (p i) (u i)) →
    ∃ u' : c.Drop b.rd' p',
      (∀ᶠ i in U.f, d' y e i (p' i) (u' i)) ∧
      (iso h).hom.push (l.sub (a.sea z U b.rd u)) = c.sea w U b.rd' u'
  sails {p q p' q'} (h : b.Voyage U p p') (h' : b.Voyage U q q')
      {g : b.rd.Entry p q} {f} {f' : MX ((x.recore k).engine s (x.paint v ρ r)) p' q'} :
    a.Flags v U b.rd f g →
    (b.bridge U).Matched f f' →
    ∃ g', c.Flags v U b.rd' f' g' ∧
      l.map (a.tide z U b.rd g) ≫ₐ (iso h').hom = (iso h).hom ≫ₐ c.tide w U b.rd' g'

end Tack
end Rise
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
