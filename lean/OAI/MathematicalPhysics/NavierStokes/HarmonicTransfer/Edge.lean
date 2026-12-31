module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CostPatch
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Relations
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-!
# Wake edge

For Paper II A8, A10. Among our core solvers, some are masked, i.e.
deliberately solve equations only ahead of the wake (`front`).
Although the domain of kinetic influence grows in time, the boundary of
the region we use is a valuation cutoff in z; our fields can still be manipulated
by calculus on both sides, and horizontal unit kernels cannot
see across the seam.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField Set
open scoped FastPack

variable [Scale]

/-! ## Axial regions and masks -/

def Wake (z : 𝓡) : Prop := ZRight ‖Bs‖ z

def front : Set 𝓡 := {z | ¬Wake z}

/-- Where the equations are active (`μ` is a mask flag). -/
def active (μ : Bool) : Set 𝓡 := if μ then front else univ

def precore : Set 𝓡 := {z | ZLeft (‖B‖ / ‖K‖) z}

@[simp] lemma active_false : active false = univ := rfl

@[simp] lemma active_true : active true = front := rfl

lemma front_active (μ : Bool) : front ⊆ active μ := by
  cases μ
  · exact subset_univ _
  · exact Subset.rfl

lemma precore_front : precore ⊆ front :=
  fun _ h hn => not_lt_of_ge h.2.le hn.2

section

variable {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Frame X]

/-- Region based on a range of axial coordinates. We express locality
by `Packet.Agree (Column Z)`; hence importing the packet relations here. -/
def Column (Z : Set 𝓡) : Set X := {x | Frame.z x ∈ Z}

lemma Column.mono {Z Z' : Set 𝓡} (h : Z ⊆ Z') : (Column Z : Set X) ⊆ Column Z' :=
  fun _ hx => h hx

end

/-! ## Stability -/

lemma front_of_le {z} (h : z ≤ Bs) : z ∈ front :=
  fun q => q.1.not_ge (norm_mono q.2.le h)

/-- Stability under unit axial shifts. For the inner vacuum (but *not*
generally the outer vacuum), this gives exact localization. -/
def ZStable (Z : Set 𝓡) : Prop :=
  ∀ z ∈ Z, ∀ h : 𝓡, ‖h‖ ≤ 1 → z + h ∈ Z

theorem stable_front : ZStable front := by
  intro z hz h hh
  have ha : ZNear .wide z (z + h) := .of_one (by simpa using hh)
  exact fun hb => hz ((ha.right_iff (by rw [Width.zMax]; tfast)).mp hb)

theorem stable_precore : ZStable precore := by
  intro z hz h hh
  have ha : ZNear .wide z (z + h) := .of_one (by simpa using hh)
  exact (ha.left_iff (by rw [Width.zMax]; tfast)).mpr hz

variable {Z : Set 𝓡}

theorem ZStable.isOpen (h : ZStable Z) : IsOpen Z := by
  apply Metric.isOpen_iff.mpr
  intro x hx
  refine ⟨1, one_pos, fun y hy => ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hy
  simpa using h x hx _ hy.le

theorem ZStable.column {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Frame X]
    (h : ZStable Z) : IsOpen (Column Z : Set X) :=
  h.isOpen.preimage Frame.z.continuous

namespace ElasticDrive

/-!
## Masked Engines

For some of our solvers in the proof of Paper II we need only the
output up to and including the interaction window, where we have the
best bounds for the solution operators. A simple expedient is to
mask the solves smoothly just after the window; then there is no
need to change the spaces.

We use `μ` for the flag indicating that a solver is masked (`true`)
or runs through the whole cylinder (`false`).
-/

/-- The two cases of the direct solver: narrow and through the wake;
or masked and allowing either width. -/
abbrev Direct (μ : Bool) (w : Width) : Prop := μ = false → w = .narrow

omit [Scale] in
theorem direct_mask (w) : Direct true w := fun h => by cases h

open Classical in
/-- Blended axial gain; none required in the masked wake. -/
def maskGain (μ : Bool) (z : 𝓡) : ℝ := if μ ∧ ZRight ‖B‖ z then 1 else zGain z

end HarmonicTransfer.ElasticDrive

end

end OAI.MathematicalPhysics.NavierStokes
