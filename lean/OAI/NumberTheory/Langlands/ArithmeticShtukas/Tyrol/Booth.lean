module

public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Gangway
public import OAI.NumberTheory.Langlands.LatticeModifications.Chord.Turnbill
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.CheckAcrossSample.CashierSample
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.PoolMap

/-!
# Era fee setup

A booth assembles the data used for fees at a scene:
a bare playbill and the doorway into a berth. This gives a
passbook. At one fixed counter between two such setups, or
to a sample of setups, we indicate correspondence criteria
for an arrow to transfer fees.

We stay in direct mode.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol

open LatticeModifications Lab Venue Teller Wall PIT Collapse Chord
open _root_.CategoryTheory _root_.Filter DG

-- Avoid expensive elaborator projection unfolding on DG diagram endpoints
set_option backward.isDefEq.lazyProjDelta false

variable {R : Roster} {S : Wall.Shape R} {σ : Type} [Finite σ]
  {Q : Counter S σ} {I : Type}

/-- Setup: scene on one seller's bare playbill; another playbill on a berth.
The latter is used as "paid" playbill. -/
structure Booth (Q : Counter S σ) where
  {J D : Type}
  [group : AddCommGroup D]
  {M : Machine J}
  A : Playbill M D σ
  {J' D' : Type}
  [group' : AddCommGroup D']
  {M' : Machine J'}
  desk : Berth M' D' Q
  login : A.seeds.Map desk.B.seeds

attribute [instance] Booth.group Booth.group'

namespace Booth

variable (X Y : Booth Q)

abbrev scene := X.A.scene (orthant σ)
abbrev bare := X.scene.sec .direct
abbrev paid := X.desk.scene.sec .direct
abbrev gen := X.desk.scene.gen .direct
abbrev seed := X.gen.pre X.login
abbrev passbook := X.desk.passbook X.scene X.login
abbrev fee := X.passbook.issue .direct

structure Valid (n : ℕ) : Prop where
  polished : X.A.Polished (orthant σ) n
  on_ : X.desk.On n
  paid : X.desk.Paid
  link : Nonempty (TillLink X.A X.desk.B X.login (orthant σ) Q.dir.old 1)

/-- Mark driven by the turnbills. -/
def Strong (d : Q.E) (a : Mark X.paid.C) : Prop :=
  ∃ e, X.desk.B.Thrust Q.footing.cone .direct (turnbill X.desk.bill e d) (Q.dir.desk.v d) a

/-- Transfer criterion: one bare arrow, paid companion
that passes the cash register check and honors the marks. -/
def Gate (f : X.bare.C ⟶ Y.bare.C) : Prop :=
  X.bare.Passport Y.bare (.id _) 1 f ∧
  ∃ g : X.paid.C ⟶ Y.paid.C, X.paid.Passport Y.paid (.id _) 1 g ∧
    X.scene.CheckAcross .direct X.seed Y.scene .direct Y.seed f g ∧
    ∀ d a b, X.Strong d a → Y.Strong d b → a.BacksMap b g

variable (U : UFrame I) (W : I → Booth Q)

/-- Sample transfer criterion. -/
def Sample (f : X.bare.C ⟶ (mix U fun i => (W i).bare).C) : Prop :=
  X.bare.Passport (mix U fun i => (W i).bare) (.id _) 1 f ∧
  ∃ g, X.paid.Passport (mix U fun i => (W i).paid) (.id _) 1 g ∧
    X.scene.CheckAcrossSample .direct X.seed U (fun i => (W i).scene) .direct
      (fun i => (W i).paid) (fun i => (W i).seed) f g ∧
    ∀ d b, (∀ᶠ i in U.f, (W i).Strong d (b i)) →
      ∃ c, Mark.Trace (Catalog.family U fun i => (W i).paid).bup b c ∧
        ∀ a, X.Strong d a → a.BacksMap c g

end Booth

/-- Wide venue fitted with a stall:
an arrow called the discount, from the bare venue at a booth.
Thus fees can be transported if the discount is an iso. -/
structure Stall (Q : Counter S σ) (Home : Venue (orthant σ)) extends Booth Q where
  discount : toBooth.bare.C ⟶ Home.C

namespace Stall

variable {A B : Venue (orthant σ)} (X : Stall Q A) (Y : Stall Q B)

structure Certified (n : ℕ) : Prop extends X.Valid n where
  wide : A.P.Bench n
  iso : IsIso X.discount
  passport : X.bare.Passport A (.id _) 1 X.discount

open Classical in
def wage (s : Q.dir.desk.Script) : A.C.Obj → ℂ :=
  if _h : IsIso X.discount then (inv X.discount).collect 1 (X.fee s) else 0


/-- Transfer criterion for an arrow at wide level.
Either a direct gate after discount, or via an intermediate
booth X' mapping by gates to X (iso) and Y, e.g. after cropping. -/
def Spoke (f : A.C ⟶ B.C) : Prop :=
  (∃ g, X.Gate Y.toBooth g ∧ X.discount ≫ f = g ≫ Y.discount) ∨
  ∃ Z : Booth Q, ∃ h g, (∃ n, Z.Valid n) ∧ IsIso (h : Z.bare.C ⟶ X.bare.C) ∧
    Z.Gate X.toBooth h ∧ Z.Gate Y.toBooth g ∧
    h ≫ X.discount ≫ f = g ≫ Y.discount

variable {D : I → Venue (orthant σ)} (U : UFrame I) (W : ∀ i, Stall Q (D i))

abbrev discountMix :=
  mixMap U (fun i => (W i).bare) D (fun i => (W i).discount)

/-- Sample transfer criterion for an arrow at wide level. -/
def Spray (f : A.C ⟶ (mix U D).C) : Prop :=
  (∃ g, X.Sample U (fun i => (W i).toBooth) g ∧
    X.discount ≫ f = g ≫ discountMix U W) ∨
  ∃ Z : Booth Q, ∃ h g, (∃ n, Z.Valid n) ∧ IsIso (h : Z.bare.C ⟶ X.bare.C) ∧
    Z.Gate X.toBooth h ∧ Z.Sample U (fun i => (W i).toBooth) g ∧
    h ≫ X.discount ≫ f = g ≫ discountMix U W

end Stall

@[instance_reducible] def Booth.stall (X : Booth Q) : Stall Q X.bare :=
  ⟨X,𝟙 _⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol
