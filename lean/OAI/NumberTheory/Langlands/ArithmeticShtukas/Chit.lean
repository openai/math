module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Helm
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Ticket
public import OAI.NumberTheory.Langlands.Mills

/-! Actual cell coupons and year coupons -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas
open Display LatticeModifications Supply
variable {F : Type} [Field F] [NumberField F]
variable {S : FieldSetup F} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}

namespace Vesper
variable (v : Vesper l y)

structure Deck where
  band : Band (chart p)
  ok : ∀ z : band.End, (chart p).val z.val ∈ Set.Ioc v.b.c v.b.C

abbrev inside : v.Deck := ⟨v.a, fun z => (v.inc z).prop⟩
abbrev outside : v.Deck := ⟨v.b, fun z => z.prop⟩

abbrev Deck.out {v : Vesper l y} (c : v.Deck) (z : c.band.End) : v.b.End := ⟨z.val,c.ok z⟩

abbrev price (i : Sigil) (s : (needle i).Leaf) : ℝ :=
  (needle i).fee (v.base.sched.score i.1) s

def target (i : Sigil) (s : (needle i).Leaf) : ℝ :=
  (needle i).leafTail (v.price i s)

lemma target_pos (i : Sigil) (s : (needle i).Leaf) : 0 < v.target i s :=
  Micro.leafTail_pos ..

end Vesper

namespace Host
variable (x : Host l y)

abbrev sound (i : Sigil) (b : x.Cell i) (s : (needle i).Leaf) (j : x.2.J) (z : x.1.b.End) :=
  ((b j).pose z).songs x.1.base.sched i.1 (by simp) _ s

end Host

namespace Timbral
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {B : Backdrop} {d : Place.Actual B p} (t : Timbral d)

abbrev clip (d : Place.Actual B p) (x : Host l y)
    (c : x.1.Deck) (i : Sigil) (b : x.Cell i) (s : (needle i).Leaf) :
    Flow d c.band x.2 (Host.LeafLab S B.rates i s) :=
  fun j z => d.outpost.vox.leaf i.1.chip (x.sound i b s j (c.out z)) (x.1.price i s)

variable (x : Host l y) (c : x.1.Deck)

/-- Stock at a particular annulus, usually the inner one. At the outer
annulus the receipts help estimate charges. -/
def helm : x.Helm B.rates (t.Drep c.band x.2) where
  leaf i b s :=
    t.ticket c.band x.2 (clip d x c i b s) (x.1.target i s)
      ((needle i).M⁻¹ * x.1.target i s)

lemma leaf_on (i : Sigil) (b : x.Cell i) (s : (needle i).Leaf) :
    t.OpenCut c.band x.2 ((t.helm x c).leaf i b s) :=
  t.ticket_on _ _ _ _ _

lemma leaf_le (i : Sigil) (b : x.Cell i) (s : (needle i).Leaf) :
    rk ((t.helm x c).leaf i b s) ≤ x.1.target i s :=
  t.ticket_le _ _ _ _ _ (Vesper.target_pos ..).le

@[instance_reducible]
def shed : Shed l y B.rates (t.Drep x.1.a x.2) :=
  (t.helm x x.1.inside).shed

lemma shed_sound : (t.shed x).Sound := Host.Helm.sound _

end Timbral
end OAI.NumberTheory.Langlands.ArithmeticShtukas
