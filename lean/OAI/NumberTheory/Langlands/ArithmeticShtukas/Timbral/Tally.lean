module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Glitter
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Annals
public import OAI.CategoryTheory.Langlands.ReductionTail

/-!
# Tally: parameters for the year-by-year assay

D can run on either deck (inner band, outer surrounding band). Even
the core ("cabin") is a parameter: although we only compare one or two at
a time, this makes it easier to exchange quantifiers. Both ordinary
harvest estimates and the wage estimates for a fee in the legend can be
reduced to gap comparisons at fixed nominal width H of a single year.
Ordinary offers pay full width and usually use unmoored tier; epic offers
pay the fee (bounded by H but also by a rate constant R) and use the
moored tier. Guests are assumed to synchronize the fee; thus the fee for
a placement is independent of the annulus point. Occurrences of "U"
here are local to the year.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral

open Display LatticeModifications Supply
variable {F : Type} [Field F] [NumberField F]
variable {S : FieldSetup F} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {B : Backdrop} {d : Place.Actual B p} (t : Timbral d)
open Filter _root_.Topology
open scoped Ac

structure Tally (t : Timbral d) (l : S.Scope p) (y : ℕ → S.QuakeShape) where
  v : Vesper l y
  Z : Finset ℕ
  w : Sigils
  n : ℕ
  moor : Prop
  H : ℝ
  R : ℝ
  spot : v.Placing Z → ℝ
  fee (m : Cabin) : v.Tenant m Z → ℝ

namespace Tally

open CategoryTheory.Langlands

variable {t : Timbral d} (a : t.Tally l y)

abbrev Seat := a.v.Placing a.Z
abbrev Raw := a.v.b.End
abbrev Listens (p : a.Seat) := p.Allows a.w a.n ∧ (a.moor → p.Moored a.n)
abbrev lab := address S B.rates a.w
abbrev Cap := min a.H a.R
abbrev Note := Plate d a.lab a.H

abbrev paper (p : a.Seat) (z : a.Raw) : a.Note :=
  genTail a.H (a.spot p) (d.outpost.vox.rect (a.v.atVenue _) a.w (p.pose z))

section
variable (m : Cabin)

abbrev host : Host l y := (a.v,m)
abbrev Bid := a.v.Tenant m a.Z

abbrev Takes (b : a.Bid m) := a.v.Allows m a.w a.n b ∧ (a.moor → a.v.Moored m a.n b)

omit [VelocityKit] in
lemma takes_iff (b : a.Bid m) :
    a.Takes m b ↔ ∀ᶠ i in m.V.f, a.Listens (b i) := by
  constructor
  · rintro ⟨al,mo⟩
    by_cases h : a.moor
    · exact Eventually.mono (Eventually.and al (mo h)) fun _ hi => ⟨hi.1,fun _ => hi.2⟩
    · exact Eventually.mono al fun _ hi => ⟨hi,fun g => (h g).elim⟩
  · exact fun h => ⟨h.mono fun _ => And.left, fun m => h.mono fun _ hi => hi.2 m⟩

variable (c : a.v.Deck)
abbrev topic := t.baton c.band m a.lab
abbrev Box := t.Act c.band m a.lab a.H
abbrev Side := t.EndWin c.band m a.lab a.H
abbrev blank (b : a.Bid m) := (t.helm (a.host m) c).rect a.w b
abbrev offer (b : a.Bid m) : a.Box m c := genTail a.H (a.fee m b) (a.blank m c b)
abbrev half := (t.scene c.band m).single
abbrev both := (t.scene c.band m).double

abbrev EP (z : c.band.Ends m.J) (b : a.Bid m) : a.Side m c :=
  (a.half m c).stitch fun j => a.paper (b j) (c.out (z j))

abbrev page (b : a.Bid m) (j : m.J × Cyc.Pt p) :=
  a.paper (b j.1) (c.out (c.band.trim j.2))

abbrev ambient (b : a.Bid m) : a.Box m c :=
  (a.both m c).stitch (a.page m c b)

end

structure OK (ε : ℝ) : Prop where
  glitter : t.Glitter a.v a.Z a.w a.n ε
  h : t.Valid
  pos : 0 < a.H
  cap : 0 < a.R
  nonneg : 0 ≤ ε
  bound (p : a.Seat) : a.spot p ∈ Set.Icc 0 a.Cap
  due (m) (b : a.Bid m) :
    Tendsto (a.spot ∘ b) m.V.f (𝓝 (a.fee m b))

abbrev loss (ε : ℝ) := a.R * (ε * a.w.mass)

namespace OK

variable {a} {ε : ℝ} (s : a.OK ε)
include s

lemma nonneg_loss : 0 ≤ a.loss ε := by
  exact mul_nonneg s.cap.le (mul_nonneg s.nonneg a.w.mass_pos.le)

lemma fee_bounds (m) (b : a.Bid m) : a.fee m b ∈ Set.Icc 0 a.Cap :=
  isClosed_Icc.mem_of_tendsto (s.due m b) (.of_forall fun _ => s.bound _)

lemma coupon (m : Cabin) (c : a.v.Deck) {b : a.Bid m} (hb : a.Takes m b) :
    t.Coupon c.band m (music d (a.host m) c a.w b) (a.v.bill a.w)
      (Vesper.rindSum a.w) (a.blank m c b) :=
  t.receipt (a.host m) c s.glitter.slots (s.glitter.issued m) hb.1

end OK
end Tally
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral
