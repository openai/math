module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.EmissionBare
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Pins
import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Raise

/-!
Exact arrow characterizations for inclusions and admissions.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance

open LatticeModifications Supply Emission _root_.CategoryTheory Lab

/-- Characterizes this object, uniquely. -/
def Pins {X : Sort*} (P : X → Prop) (x : X) : Prop :=
  P x ∧ ∀ y, P y → y = x

variable {mode : Seal.Mode}
variable {I : Type} {S : Theme I}
variable [Serre.Available.{0}]

/-- Always the canonical (bare, direct) system. -/
abbrev direct (K : Ac.{0}) [Tensor K] := bareDepot K .direct

variable {K : Ac.{0}} [Tensor K]
variable {U : UFrame I} {x : Years K S} {p : x.Buttons} {s : ℕ → ℕ}
variable {F G : Face} {m n : S.Records}
variable {R : (F → ℂ) → (G → ℂ) → Prop}

variable [DayLaw] [SealLaw] [BookLaw]

lemma pins_incl
    (a : x.Grown U p s F m) (b : x.Grown U p s F n)
    (aug : Theme.Records.Augment U F m F n 1) :
    Pins (Extends U x mode F m F n Eq) ((bareDepot K mode).incl U x F m n) := by
  have h := extends_inclusion (mode := mode) ⟨a,b,aug⟩
  exact ⟨h,fun _ k => k.unique a b h⟩

lemma pins_enter (g : (bareDepot K mode).Gate U x p s F G m)
    (gauges : Measured ((bareDepot K mode).Venue U x F m) ((bareDepot K mode).Venue U x G m) R
      ((bareDepot K mode).enter U x F G m)) :
    Pins (Extends U x mode F m G m R) ((bareDepot K mode).enter U x F G m) := by
  have h := extends_next g.src g.tgt (.self m g.le g.slots) g.admits gauges
  exact ⟨h,fun _ k => k.unique g.src g.tgt h⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
