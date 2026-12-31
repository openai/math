module

public import OAI.MathematicalPhysics.NewtonianGravity.UArc
public import OAI.MathematicalPhysics.NewtonianGravity.One.EntropyBasic

/-!
# Funding probes by occupation: definitions

For genericity exclusions (e.g., those of Paper I §S). Work directly
from volumes of initial conditions, walking along the trajectories
and applying Fubini with bounded return duration instead of
passing from section to section. Thus a target can be charged simply by its
joint-level volume, provided we can ensure enough occupation time in the
target. We can also include a weight, handled as an extra real variable by
considering an open target in (phase space × ℝ) and lower bounding occupation
**area**. In particular when testing at the end of a flight of duration τ
we can allow a dummy interval of length proportional to 1/τ.

A probe is a nested family of targets: this lets us combine upper bounds with
uncertain constants (adaptive level sets). For a fixed probe, all the targets
with level volume below a given budget still have level volume *in union* at
most that (positive) budget, since nested and open. Conversely if a trajectory
avoids this bad union at a particular time×dummy point, every target of that
probe containing the sample has high volume. By thickening from the level to
ambient volume, it even carries a large cloud under slab constraints with
arbitrarily small tolerance.

See also the general entropy-accounting API.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One

open Ul Set
open scoped Gauge

/-- Increasing family of open sets. -/
structure Probe (E : Type) [TopologicalSpace E] where
  hit : ℝ → Set E
  mono : Monotone hit
  isOpen : ∀ h, IsOpen (hit h)

variable [World]

/-- Probe target. -/
@[ultra] def Probe.uhit {E : Type} [TopologicalSpace E] (P : Ul (Probe E)) :
    Ul ℝ → Ul (Set E) := std Probe.hit P

variable {ι : Type} [Fintype ι] {d : ℕ}

/-- Constraints for charging entropy on a thin slab around a joint level. -/
@[ultra] def Slab (m : Mass ι) (e : Ul ℝ) (j : Ul (Biv d)) (ε : Ul ℝ)
    (z : Ul (Phase ι d)) : Prop :=
  z ∈ std ordinary ∧
    un (m.uc Finset.univ z.fst) ≤ ε ∧ un (m.uc Finset.univ z.snd) ≤ ε ∧
    |m.uH z - e| ≤ ε ∧ un (m.uJ z - j) ≤ ε

/-- Large cloud in target on an arbitrarily thin slab. -/
def Rich (m : Mass ι) (e : Ul ℝ) (j : Ul (Biv d)) (budget : Ul ℝ)
    (T : Ul (Set (Phase ι d × ℝ))) : Prop :=
  ∀ cap, 0 < cap → ∃ ε, 0 < ε ∧ ε ≤ cap ∧ ∃ C : Cloud (Phase ι d × ℝ),
    budget * ε ^ (2 * d + 1 + bivDim d) ≼₀ C.mass ∧
    ∀ x ∈ C.set, x ∈ T ∧ Slab m e j ε x.fst

/-- Every target of the probe containing the point is rich. -/
def Paid (m : Mass ι) (budget : Ul ℝ)
    (P : Ul (Probe (Phase ι d × ℝ))) (z : Ul (Phase ι d)) (u : Ul ℝ) : Prop :=
  ∀ h, pair z u ∈ Probe.uhit P h → Rich m (m.uH z) (m.uJ z) budget (Probe.uhit P h)

variable {κ : Type} {m : Mass ι}

/-- In any nondegenerate subinterval there's a point paid for every probe,
for a dummy of size ≼₀ reciprocal duration. -/
def Funded (budget : Ul ℝ) (P : κ → Ul (Probe (Phase ι d × ℝ))) (A : UArc m d) : Prop :=
  ∀ ⦃a b⦄, a < b → Icc a b ⊆ A.I →
    ∃ t ∈ Icc a b, ∃ u, (b - a) * u ≼₀ 1 ∧ ∀ i, Paid m budget (P i) (A.z t) u

namespace Funded

variable {B : Ul ℝ} {P : κ → Ul (Probe (Phase ι d × ℝ))} {A : UArc m d}

theorem reindex (h : Funded B P A) {κ' : Type} (f : κ' → κ) :
    Funded B (fun i => P (f i)) A := by
  intro a b hab hs
  obtain ⟨t, ht, u, hu, hp⟩ := h hab hs
  exact ⟨t, ht, u, hu, fun i => hp (f i)⟩

theorem subarc (h : Funded B P A) {a b} (hab : a ≤ b) (ha : A.lo ≤ a) (hb : b ≤ A.hi) :
    Funded B P (A.subarc hab ha hb) := fun _ _ hxy hs =>
  h hxy (hs.trans (Icc_subset_Icc ha hb))

end Funded
end OAI.MathematicalPhysics.NewtonianGravity.One
