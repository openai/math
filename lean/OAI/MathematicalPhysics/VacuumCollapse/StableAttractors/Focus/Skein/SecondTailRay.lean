module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.Venue.SecondTailRig
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kernel.Port
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt -- internal
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.CalcArrayCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTubeAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailArena -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Conic.API -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone -- internal
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

-- internal

/-!
# Equations on rays

Identities for solving the exterior transport equations. Here we work on a beam from the wide
patch and ending in the arena, not necessarily on the exterior.
Reference coordinates. Notation:

* `β` = beam, `γ` = ray as function of label and time.
* `δ` = metric determinant, `ν` = zeroth component of past
  velocity (gradient of phase). Both at the ray endpoint.
* `R` = cone propagator (`Conic.RC`).

Away from zero duration:

* Scalar transport is differentiation along ray times a factor;
  for variation of phase, relate to `Kernel.rate`.
* `spool` an amplitude back into vertex frame (duration times
  inverse propagator acting on the amplitude); then amplitude
  transport reduces to differentiation too.

See `chain_phase`, `chain_amp`. Also uniqueness on segments.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Skein

set_option autoImplicit false

public section
noncomputable section

@[expose] section

open Veil ER Set Filter Topology
open scoped Matrix Matrix.Norms.Elementwise
open Job.Venue

variable {c : Source.Config} [c.Ready] {j : Job c} {v : j.Venue}
variable {i : j.Id} {x : Pt} {t : ℝ}

local notation "β" => (j.beam i)
local notation "γ" => Axis.fire (Beam.a (j.beam i)) j.G
local notation "Γ" => j.base.pull

-- Carry [c.Ready] throughout the API.

set_option linter.unusedSectionVars false

/-- Bundle fixed geometric hypotheses. -/
structure Play (v : j.Venue) : Prop extends v.Sound where
  deck : j.root.Deck j.D

lemma Play.four (h : Play v) : 4*j.w ≤ 32*j.w := /-impl-/ by linarith only [h.pos]

/-! ### Beam setting -/

structure On (v : j.Venue) (i : j.Id) (x : Pt) (t : ℝ) : Prop extends Play v where
  lab : x ∈ Labels (j.beam i).o (32*j.w)
  end_le : t ≤ (j.beam i).hi
  arena : (j.beam i).a.fire j.G x t ∈ j.arena

namespace On
variable (h : On v i x t)
include h

lemma decodes (hne : t ≠ x 0) : (β).a.Decodes j.G (β).dec x t := /-impl-/
  (h.beam i).decodes x h.lab _ h.end_le hne

lemma good : Conic.Good (β).a j.base.ice Γ x t := /-impl-/ by
  have b := h.beam i
  exact ⟨⟨h.lab.1, b.launch h.lab, b.clear x h.lab _ h.end_le, fun e => ⟨_, h.decodes e⟩⟩,
    fun u hu => h.deck.ice_a _ (b.along h.lab h.end_le h.arena hu).1⟩

lemma ray_reg : CAt ⊤ (Function.uncurry γ) (x, t) := /-impl-/
  h.good.clear.fire_reg h.good.launch

end On

def rhoD (k : j.Id) (y : Pt) (u : ℝ) :=
  Raw.det (j.base.pull ((j.beam k).a.fire j.G y u))

def nu (k : j.Id) (y : Pt) (u : ℝ) := Conic.vel (j.beam k).a j.base.pull y u 0

local notation "δ" => rhoD i
local notation "ν" => nu i
local notation "R" => Conic.RC (Beam.a (j.beam i)) j.base.ice j.base.pull

namespace On
variable (h : On v i x t)
include h

lemma time_reg : TemporalAt ⊤ j.G (γ x t) := /-impl-/ h.good.clear.metric.self_of_nhds
lemma det : δ x t ≠ 0 := /-impl-/ h.time_reg.eventually_temporal.self_of_nhds.lorentz.det
lemma normal : ν x t ≠ 0 := /-impl-/ h.good.vel_neg.ne

lemma det_reg : CAt ⊤ (Function.uncurry δ) (x, t) := /-impl-/
  (h.ray_reg.thenPost h.time_reg.smooth).det

lemma normal_reg : CAt ⊤ (Function.uncurry ν) (x, t) := /-impl-/
  contDiffAt_pi.mp h.good.vel_reg 0

/-! ### Scalar transport -/

lemma phase_q (hne : t ≠ x 0) :
    grad4 (β).phase (γ x t) = (β).a.q j.G x t := /-impl-/
  let d := h.decodes hne
  (Beam.Good.grad_phase (d.smooth.diff le_top)).trans d.jac

lemma chain_phase (hne : t ≠ x 0) {f : ScalF} (hf : CAt 1 f (γ x t)) :
    HasDerivAt (f ∘ γ x)
      ((δ x t * (2 * ν x t))⁻¹ * eOp j i f (γ x t)) t := /-impl-/ by
  let u := Conic.vel (β).a Γ x t
  have d : HasDerivAt (γ x) ((ν x t)⁻¹ • u) t := by
    unfold nu u; rw [Conic.vel_eq]; exact h.good.clear.q_unique_vel
  have e := (hf.diff le_rfl).hasFDerivAt.comp_hasDerivAt t d
  rw [map_smul, fderiv_eq_sum] at e
  apply e.congr_deriv
  unfold eOp
  rw [h.phase_q hne, Raw.bil_comm, ← Raw.dot_mv, dotProduct_comm]
  change _ * (u ⬝ᵥ grad4 f (γ x t)) = _ * (δ x t * (2 * (u ⬝ᵥ grad4 f (γ x t))))
  field_simp [h.det]

lemma phase_rate (hne : t ≠ x 0) {w : TenF} {f : ScalF}
    (hf : CAt 1 f (γ x t))
    (he : eOp j i f (γ x t) = δ x t *
      Raw.quad (w (γ x t)) (Raw.mv (invTen (Γ (γ x t))) (grad4 (β).phase (γ x t)))) :
    HasDerivAt (f ∘ γ x) (Kernel.rate j.G w (.onAxis (β).a x) t) t := /-impl-/ by
  let r := Kernel.Port.onAxis (β).a x
  let u := Conic.vel (β).a Γ x t
  have hit : r.hit j.G t = γ x t :=
    congrArg (fun d => Sky.hit j.G ((β).a.pos (x 0)) d t) (ang_of_mem h.lab.1)
  have q : r.q j.G t = (β).a.q j.G x t :=
    congrArg (fun d => Sky.q j.G ((β).a.pos (x 0)) d t) (ang_of_mem h.lab.1)
  have l : r.l j.G t = -u := by unfold u; rw [Kernel.Port.l, hit, q, Conic.vel_eq]
  apply (h.chain_phase hne hf).congr_deriv
  rw [he, h.phase_q hne, Kernel.rate, hit, l, Mat.bil_neg_left, Mat.bil_neg_right, neg_neg]
  change _ * (δ x t * Raw.quad _ u) = -Raw.quad _ u / (2 * -ν x t)
  field_simp [h.det]

end On

/-! ### Amplitude transport -/

section
variable (i x t)

def spin (z : Ten ℂ) : Ten ℂ := (t - x 0)⁻¹ • (R x t *ᵥ z)

def spool (z : Ten ℂ) : Ten ℂ := (t - x 0) • ((R x t)⁻¹ *ᵥ z)

def feed (z : Ten ℂ) : Ten ℂ :=
  ((δ x t)^3 * (2 * ν x t))⁻¹ • spool i x t z

end

namespace On
open VacuumCollapse.Extensions
variable (h : On v i x t) (hne : t ≠ x 0)
include h hne

lemma undo (z : Ten ℂ) : spin i x t (spool i x t z) = z := /-impl-/ by
  rw [spin, spool, Matrix.mulVec_smul, inv_smul_smul₀ (sub_ne_zero.mpr hne),
    Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.good.detC),
    Matrix.one_mulVec]

lemma undo_germ : ∀ᶠ u in 𝓝 t, ∀ z, spool i x u (spin i x u z) = z := /-impl-/ by
  have k : CAt ⊤ (fun u => (x, u)) t := contDiffAt_const.prodMk contDiffAt_id
  have hc : ContinuousAt (fun u => (R x u).det) t :=
    (k.thenPost h.good.smoothC).matrix_det_vc.continuousAt
  filter_upwards [hc.eventually_ne h.good.detC, eventually_ne_nhds hne] with u hu hn z
  rw [spin, spool, Matrix.mulVec_smul, smul_inv_smul₀ (sub_ne_zero.mpr hn),
    Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hu),
    Matrix.one_mulVec]

lemma feed_inj : Function.Injective (feed i x t) := /-impl-/ by
  have nd := inv_ne_zero <| mul_ne_zero (pow_ne_zero 3 h.det) (mul_ne_zero two_ne_zero h.normal)
  exact (smul_right_injective _ nd).comp (Function.LeftInverse.injective (h.undo hne))

lemma chain_amp {f : Pt → Ten ℂ} (hf : CAt 1 f (γ x t)) :
    HasDerivAt (fun u => spool i x u (f (γ x u))) (feed i x t (aOp j i f (γ x t))) t := /-impl-/ by
  apply (h.good.cfront_hasDeriv hne (h.decodes hne) hf).congr_deriv
  change ((t - x 0) / (2 * ν x t)) • _ = feed i x t (δ x t ^ 3 • _)
  rw [feed, spool, Matrix.mulVec_smul, smul_smul, smul_smul]
  congr 1
  field_simp [h.det]

/-! ### Uniqueness -/

omit hne
variable {s : ℝ} (k : On v i x s)
include k

lemma segment {r : ℝ} (hr : r ∈ uIcc s t) : On v i x r := /-impl-/ by
  have down {a} (ha : On v i x a) (e : r ≤ a) : On v i x r :=
    { ha with
      end_le := e.trans ha.end_le
      arena := (ha.beam i).stay _ ha.lab _ ha.end_le ha.arena r e }
  rcases mem_uIcc.mp hr with ht | hs
  · exact down h ht.2
  · exact down k hs.2

variable (hn : x 0 ∉ uIcc s t)
include hn

lemma unique_phase {f : ScalF}
    (hf : ∀ r ∈ uIcc s t, CAt 1 f (γ x r) ∧ eOp j i f (γ x r) = 0)
    (h0 : f (γ x s) = 0) : f (γ x t) = 0 := /-impl-/ by
  have d (r) (hr : r ∈ uIcc s t) : HasDerivAt (f ∘ γ x) 0 r := by
    have e := (h.segment k hr).chain_phase (ne_of_mem_of_not_mem hr hn) (hf r hr).1
    rwa [(hf r hr).2, mul_zero] at e
  simpa [h0] using (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f' := fun _ => 0) d intervalIntegrable_const).symm

lemma unique_amp {f : Pt → Ten ℂ}
    (hf : ∀ r ∈ uIcc s t, CAt 1 f (γ x r) ∧ aOp j i f (γ x r) = 0)
    (h0 : f (γ x s) = 0) : f (γ x t) = 0 := /-impl-/ by
  have d (r) (hr : r ∈ uIcc s t) :
      HasDerivAt (fun u => spool i x u (f (γ x u))) 0 r := by
    simpa [(hf r hr).2, feed, spool] using
      (h.segment k hr).chain_amp (ne_of_mem_of_not_mem hr hn) (hf r hr).1
  have e : spool i x t (f (γ x t)) = 0 := by
    simpa [h0, spool] using (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f' := fun _ => 0) d intervalIntegrable_const).symm
  rw [← h.undo (ne_of_mem_of_not_mem right_mem_uIcc hn) (f _), e]
  simp [spin]

end On

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Skein
