module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Stage
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Amber
import OAI.NumberTheory.Langlands.LatticeModifications.Place.Proof
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cashing

/-!
# Paying a timbral purse
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral
open Filter
open scoped _root_.Topology Ac
open LatticeModifications LatticeModifications.Place Display
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {m : Actual B p} (t : Timbral m)

open Supply
variable [VelocityKit.{0}]
variable {I : Type} (U : UFrame I) (f : Face) (x : I → Host l y)

abbrev coinside := fun i => t.bullet (x i)

abbrev Paying := Place.Paid (t.coinside x) (t.stock x) U f

abbrev FairDays := Host.Balmy U f x (Terrain.Fits f)

def harvest (A : Badges) := limUnder U.f (fun i => (x i).1.base.sched.harvest A)

variable (A : Badges) (z : I → Badge → ℕ)

/-- At a twisted word. -/
abbrev Pot := Bid S (t.reelSys x) (Tender.lot A z)

abbrev Passes := Tender.Pass (t.purse x) U A z

abbrev Credible := t.Auth U x z A (harvest U x A)

abbrev submit (b : t.Pot x A z) : t.bids x z A := fun i => (t.bullet (x i)).map (b i)

omit [VelocityKit] in
theorem submit_on (b : t.Pot x A z) (i : I) : t.YearOn (x i) (t.submit x A z b i) :=
  (b i).property

theorem visible (x : Host l y) : (t.bullet x).Visible (t.shed x) where
  toSound := t.shed_sound x
  seen w p := ⟨⟨_,t.shed_on x w p⟩,rfl⟩

namespace Amber
variable {t U f x A z}


variable (h : t.Amber l y) (d : FairDays U f x)
include h d

theorem season (r : Tender.Rate U f A z) :
    Volume U x A (harvest U x A) ∧ t.Aura U f x z A (harvest U x A) := by
  obtain ⟨v,u,e⟩ := h.aura d r.toOn r.single
  rw [harvest, u.limUnder_eq]
  exact ⟨u,e⟩

theorem calendar (r : Tender.Rate U f A z) : t.Aura U f x z A (harvest U x A) :=
  (h.season d r).2

theorem paying : t.Paying U f x :=
  Place.Funds.paid {
    visible := fun _ => t.visible _
    solvent := fun _ _ r => ⟨_, (h.season d r).1, (h.calendar d r).sky⟩
  }

theorem passes (r : Tender.Rate U f A z) (b : t.Pot x A z) :
    t.Passes U x A z b ↔ t.Credible U x A z (t.submit x A z b) :=
  (h.paying d).pass A z _ (h.season d r).1 b

theorem ripe : Tender.Ripe (t.purse x) U f := (h.paying d).ripe

end Amber
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral
