module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits.Duel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits.Anchor

/-!
# Provisional packages
-/

noncomputable section
@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits

open BSD BSD.P3
open _root_.CategoryTheory CategoryTheory Limits Filter Topology

open Probe Probe.RAb P3 P3.Vol P3.Support SharedCat
open scoped ENNReal ERankMetric
attribute [-simp] End.one_def End.mul_def

variable (R : Realization)

/-- Parameters for the construction. -/
structure Season (R : Realization) where
  w : Well
  guard : Bool

namespace Season

variable {R} (b : Season R)

def seed (S : Set ℝ) : Systems R :=
  fun _ _ => safePP R b.guard S _

/-- Provisional package. Used on countable S. -/
def prov (S : Set ℝ) : Pack R :=
  stage b.w (b.seed S)

lemma firm_prov (S) : Firm b.w (b.prov S) :=
  firm_stage ..

lemma seed_le (S) : b.seed S ≤ (b.prov S).1 := Digits.seed_le _ _

lemma prov_mono : Monotone b.prov :=
  fun _ _ h => stage_mono fun _ _ => safePP_mono h

lemma prov_paint (S) : b.prov S ≤ painted R :=
  stage_minimal (firm_painted ..) fun _ _ _ _ _ h => (safePP_good.mp h).1

lemma prov_stuck (S) : b.prov S ≤ stuck R S :=
  stage_minimal (firm_stuck ..) fun _ _ _ _ _ h => (safePP_good.mp h).2.1

lemma prov_move (S) (γ : R.Γ) :
    b.prov S ≤ look γ (b.prov (R.axis γ '' S)) :=
  stage_minimal ((b.firm_prov _).look γ) fun p j _ _ _ h =>
    b.seed_le _ p j (safePP_move γ h)

/-- Use the full licence of safe relations. -/
def full : Season R := { b with guard := false }

lemma prov_le_full (S) : b.prov S ≤ b.full.prov S :=
  stage_mono fun _ _ => by
    cases b
    cases ‹Bool›
    · exact le_rfl
    · exact safePP_guard

variable {S T : Set ℝ}

private lemma plays_full (ct : T.Countable) (d : Disjoint S T) :
    ∀ Y, Expr b.full.w (b.full.seed T) Y → SafeFor (b.full.seed S) Y := by
  intro Y h p j y o
  have hy := h.land o
  have paint := PPSystem.maps_mono ((b.full.prov_paint T).1 p j) hy
  have fixed := PPSystem.maps_mono ((b.full.prov_stuck T).1 p j) hy
  intro I _ A ha
  exact (safePP_good.mp ha).2.2 T ct d y (.inl ⟨paint,fixed⟩)

/-- Use the two-expression induction on the full provisional package. -/
theorem prov_cross_full (cs : S.Countable) (ct : T.Countable) (d : Disjoint S T) :
    Cross (b.full.prov S) (b.full.prov T) :=
  cross_stage (b.plays_full ct d) (b.plays_full cs d.symm)

theorem prov_cross (cs : S.Countable) (ct : T.Countable) (d : Disjoint S T) :
    Cross (b.prov S) (b.prov T) :=
  (b.prov_cross_full cs ct d).mono (b.prov_le_full S) (b.prov_le_full T)

theorem prov_watch (hg : b.guard = true) (ct : T.Countable) (d : Disjoint S T)
    {g : Word R} {i : Integral g} (spec : Spectator T i) :
    Watch (b.prov S) i := by
  apply watch_stage
  intro p j y o I _ A ha
  apply (safePP_good.mp ha).2.2 T ct d y
  cases o with | rational c =>
  rw [c.unique (integralCoil_acts p i),hg]
  exact spec.test _

end Season

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits
