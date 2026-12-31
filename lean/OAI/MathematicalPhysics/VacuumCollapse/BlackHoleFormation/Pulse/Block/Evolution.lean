module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Block.Valid
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.StretchBasic

/-!
# Cell propagation limits

The regular step uses strong Goursat stability. In the weak-pulse step,
stretch advanced time to `time / r²` and use the corresponding change
of frame (including switching to angular scale r; see the AP files on
stretching). Use *the same stability* in that frame, **including**
for convergence to the zero angular scale. We don't differentiate
a discontinuous solution. To avoid caustics in the weak pulse we need that
the incidence data have regular optical frame; we use only two cases:

* ψ₄=0 in the limit (later train pulses in a Schwarzschild limit);
* or an exact compact cell with the same entering ψ₄. This last case
  is used on the old outgoing strip. The exact cell includes the mass
  *after* the jump, so this use only requires constructing that limiting
  redshift problem.

Orders consumed are finite, with no dependence even on the height or
amplitude parameters.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Block

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter AP AP.Scri
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {P : Type}

/-- Convert a solution at angular scale `r ≠ 0` to one at scale 1;
`v` here is the new (compressed) time. -/
def Cell.squeeze (c : Cell P) (r : ℝ) : Cell P where
  top v := c.top (v / r ^ 2)
  u p z := (c.u p ((z.v / r ^ 2, z.w), z.u)).stretch (r⁻¹)

/-- Width drops slightly along a weak pulse (length 1 in stretched time). -/
def taper (W V : ℝ) (v : ℝ) : ℝ := W + v * (V - W)

namespace taper

variable {W V : ℝ}

lemma start : taper W V 0 = W := by rw [taper, zero_mul, add_zero]
lemma finish : taper W V 1 = V := by rw [taper, one_mul, add_sub_cancel]

lemma antitone (h : V < W) : Antitone (taper W V) :=
  fun _ _ he => add_le_add le_rfl (mul_le_mul_of_nonpos_right he (sub_neg.mpr h).le)

lemma lower (h : V < W) {v : ℝ} (hv : v ≤ 1) : V ≤ taper W V v :=
  finish.ge.trans (antitone h hv)

lemma upper (h : V < W) {v : ℝ} (hv : 0 ≤ v) : taper W V v ≤ W :=
  (antitone h hv).trans start.le

end taper

/-- At scale zero the reference state can be an outgoing plane wave.
Only the zeroth-weight part of the state survives. -/
def Cell.Planar (c : Cell P) : Prop :=
  ∀ p z, (c.u p z).stretch 0 = c.u p z

variable [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Witnesses for a regular optical frame along limiting incidence. -/
def RegularForPulse (k : ℕ) (K : Set P) (W : ℝ) (x : P → Face) : Prop :=
  (∀ p, (x p).psi = 0) ∨
  ∃ (c : Cell P) (d : Cue P) (a b : P → Face), c.Valid k K d a b ∧
    W ≤ c.top 0 ∧ ∀ p, (x p).psi = (a p).psi

/-- Strong stability (output order k, input order n). Given a
reference evolution (`x` to `y`) and incoming approximations, run
the same cue to get outgoing approximations. -/
def CanStabilize (k n : ℕ) : Prop :=
  ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {K : Set P} (_ : IsCompact K) {ι : Type} {l : Filter ι}
    {c : Cell P} {d : Cue P} {x y : P → Face} (_ : c.Valid n K d x y)
    (_ : Face.CD n K (c.top d.T) y)
    {X : ι → P → Face} (_ : Face.Approximates n K (c.top 0) d.start l X x),
  ∃ (C : ι → Cell P) (Y : ι → P → Face),
    Face.Approximates k K (c.top d.T) d.finish l Y y ∧
    Cell.Strong k K d l C c ∧
    ∀ᶠ i in l, (C i).top = c.top ∧ (C i).Valid k K d (X i) (Y i)

/-- Null shell approximation (output order k, input order n).
Solve through the compressed shear pulse, allowing the entering face
itself to vary (with no rate condition). We get:

* outgoing faces limiting to the `Face.jump` prediction at depth V;
* exact outgoing mass;
* in stretched variables, convergence to a planar solution;
* in unstretched variables, exact solutions up to the tapering roof.

The planar limit also solves, at angular scale 0: it sees no incident
shear and can just sit still in time. -/
def CanPulse (k n : ℕ) : Prop :=
  ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {K : Set P} (_ : IsCompact K) {W V : ℝ} (_ : 0 < V) (_ : V < W)
    {ι : Type} {l : Filter ι} {d : Cue P} (_ : d.Good K) (_ : d.T = 1)
    {r : ι → ℝ} (_ : Tendsto r l (𝓝[≠] 0))
    {X : ι → P → Face} {x : P → Face}
    (_ : Face.Approximates n K W d.start l X x)
    (_ : ∀ᶠ p in 𝓝ˢ K, (x p).Proper)
    (_ : RegularForPulse n K W x),
  ∃ (C : ι → Cell P) (Y : ι → P → Face) (c : Cell P),
    Face.Approximates k K V d.finish l Y (fun p => (x p).jump d p) ∧
    (∀ i p, (Y i p).mass = ((X i p).jump d p).mass) ∧
    Cell.Strong k K d l C c ∧
    c.top = taper W V ∧
    c.Planar ∧
    c.Plays k K 0 (d.amp 0) (fun p => (x p).stretch 0) (fun p => (x p).stretch 0) ∧
    ∀ᶠ i in l,
      (C i).top = taper W V ∧
      ((C i).squeeze (r i)).Valid k K (d.pulse (r i)) (X i) (Y i)

/-- Arbitrary finite output order at a finite cost independent of other data. -/
class EvolutionAPI : Prop where
  can (k : ℕ) : ∃ n : ℕ, k + 4 ≤ n ∧ CanStabilize k n ∧ CanPulse k n

namespace EvolutionAPI
variable [EvolutionAPI]

def need (k : ℕ) : ℕ := (can k).choose

lemma need_ge (k : ℕ) : k + 4 ≤ need k := (can k).choose_spec.1

lemma stabilize (k : ℕ) : CanStabilize k (need k) := (can k).choose_spec.2.1

lemma pulse (k : ℕ) : CanPulse k (need k) := (can k).choose_spec.2.2

end EvolutionAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Block
