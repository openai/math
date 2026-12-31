module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdPacketBurstIndex
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.BurstBranch
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutTuned

/-!
# Packet accelerations and displacements

Damped variant of CP (see EPacket.Slots).
Forces or displacements of a controlled packet form. Use exact
assembly here; approximations or agreement on smaller regions
handled separately.

Coordinates as in `Birth`. Require a profile class (`Pack`) rather than
generation from specific nominal data; also allow after-slot pulses,
with damping, up to a definite endpoint (`freeze`). Thus we can
capture errors from the leading-order evolution law in the response to
CP forcing; damping gives a cheap cutoff for the response.

`CPAPI`: closure, band estimates. See `Spark` onwards for nominal,
variation and resolver uses.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ep (K rates birth)
open ER (Ten TenF)

variable [Epoch]

/-- Sum over births. In the intended uses the sum is effectively finite. -/
def fold [Cur] {E : Type} [NormedAddCommGroup E] (f : BID → E) : E :=
  ∑' i : BID, if i.2 ∈ Ep.origins then f i else 0

/-- Given comoving complex profiles, form the real Eulerian field. -/
def chorus [Cur] (f : BID → X 4 → Ten ℂ) : TenF :=
  fun x => fold fun i => realPair (f i ((birth i).uncom (Ep.chartInv x)))

/-- A single damped traveling pulse, in comoving variables: Roll profiles through time,
with amplitude at envelope w times depth^h times the damping exp(slot−t). -/
structure CPAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (b : ℋ Birth) (h : ℝ) (w : ℋ (ℝ → ℝ)) (f : ℋ (X 4 → E)) : Prop where
  supp : Ev (∀ x, f x ≠ 0 → X.tail x ∈ b.parcel.cage ∧
    x 0 ∈ Set.Icc (b.slot - 1) b.freeze)
  roll (t : ℋ ℝ) : Roll b.parcel f t fastT (b.d t ^ h * b.damp w t)

/-- CP field. -/
def CPField (h : ℝ) (w : ℋ (ℝ → ℝ)) (f : ℋ TenF) : Prop :=
  ∃ g : ℋ (BID → X 4 → Ten ℂ), Ev (f = chorus g) ∧
    ∀ i : ℋ BID, Ev (i.2 ∈ Ep.origins) → CPAt (birth i) h w (g i)

/-- CP acceleration. -/
abbrev CP (w : ℋ (ℝ → ℝ)) (f : ℋ TenF) :=
  CPField (Source.m rates - 1) w f

/-- CP displacement. -/
abbrev CPDisp (w : ℋ (ℝ → ℝ)) (f : ℋ TenF) :=
  CPField (Source.m rates) w f

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet
