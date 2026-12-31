module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Skein.SecondTailRay
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
public import OAI.MathematicalPhysics.VacuumCollapse.Extensions.CalcArrayCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Conic.API -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTubeAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.SecondFlightAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondVenueAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSourceWeight

-- internal

/-!
# Winding the clock

On the rig we work with an ODE in time, transporting amplitudes
in aligned components. Its exact generator (`gen`) is determined by
requiring homogeneous solutions to be constant in the signed cone
frame. We are working strictly before the vertex, where this frame
is nonsingular.

* `framed`: in the signed frame the equation has generator zero.
* `front`: exact WKB transport formula on the rig.

The asymptotic calculation is in ClockFace / ClockLab. Wind
uses this generator to set up the retarded problem with weights.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.Venue

set_option autoImplicit false

@[expose] public section
noncomputable section

open Veil ER Set Filter Topology Function Skein
open scoped Accelerate FastAdditive
open scoped Matrix Matrix.Norms.Elementwise

variable {c : Source.Config} {j : Job c} {v : Venue j} {i : j.Id} {z : Pt}

/-- Time speed. -/
def sweep (j : Job c) (i : j.Id) (x : Pt) : ℝ :=
  2 * Raw.mv (invTen (j.base.pull x)) (grad4 (j.beam i).phase x) 0

namespace Wind
open VacuumCollapse.Extensions

def lab (v : Venue j) (i : j.Id) (z : Pt) := (v.sail i).load (X.tail z)

/-- A rig point before the vertex (in particular, see `region`,
a neighborhood of any point at or before the cut in the working patch). -/
structure Point (v : Venue j) (i : j.Id) (z : Pt) : Prop extends Play v where
  tailMem : X.tail z ∈ v.patch i (32*j.w)
  lt : z 0 < lab v i z 0

section
open scoped Price
variable {I : Set ℝ} {n : ℤ} {w : ℝ}

theorem bonusPos (c : Source.Config) : 0 < bonus c := /-impl-/
  mul_pos (by norm_num) c.α_pos

theorem widen (h : Play v) : 24*j.w < 32*j.w := /-impl-/ by price only [h.pos]

theorem region (h : Play v) (hw : w ≤ 24*j.w)
    (hz : z ∈ v.rig I i n w) : ∀ᶠ y in 𝓝 z, Point v i y := /-impl-/ by
  have ht : z 0 < j.tv i - 32*j.w := hz.1.trans_lt (by
    unfold cut
    price only [h.half_pos, h.tiny])
  have hi := mem_interior_iff_mem_nhds.mp (h.patch_interior le_rfl (hw.trans_lt (widen h)) hz.2.1)
  filter_upwards [(continuous_apply 0).continuousAt.eventually (gt_mem_nhds ht),
    (X.tailL 3).continuous.continuousAt.eventually hi] with y hy hy'
  refine ⟨h, hy', ?_⟩
  have : |lab v i y 0 - j.tv i| ≤ 32*j.w := labels_time (h.load_mem le_rfl hy')
  price only [hy, this]

theorem point (h : Play v) (hw : w ≤ 24*j.w) (hz : z ∈ v.rig I i n w) :
    Point v i z := /-impl-/
  (region h hw hz).self_of_nhds

end

abbrev MatrixE := Ten ℝ →L[ℝ] Ten ℝ

def mat (i : j.Id) := Conic.R (j.beam i).a j.base.ice j.base.pull

def mv : Conic.Square ℝ →L[ℝ] MatrixE := Matrix.mulVecRealCLM

/-- Signed cone transport frame. -/
def frame (i : j.Id) (y : Pt) (r : ℝ) : MatrixE :=
  (r - y 0) • mv (mat i y r)⁻¹

theorem frame_apply (i : j.Id) (y : Pt) (r : ℝ) (a : Ten ℝ) :
    frame i y r a = (r - y 0) • ((mat i y r)⁻¹ *ᵥ a) := rfl

/-- Generator for homogeneous amplitude transport in rig time.
With `F = frame` on a ray, we need `F' + F * gen = 0`. -/
def gen (v : Venue j) (i : j.Id) (z : Pt) : MatrixE :=
  let F := frame i (lab v i z); -((F (z 0)).inverse ∘L deriv F (z 0))

namespace Point
open StableAttractors.Extensions
variable (P : Point v i z)
include P

local notation "x" => (lab v i z)
local notation "τ" => (z 0)
local notation "p" => (v.fly i z)

theorem label : x ∈ Labels (j.beam i).o (32*j.w) := /-impl-/
  P.load_mem le_rfl P.tailMem

theorem leHi : τ ≤ (j.beam i).hi := /-impl-/
  P.lt.le.trans ((P.beam i).lt_hi P.label).le

theorem onRay : On v i x τ := /-impl-/
  ⟨P.toPlay, P.label, P.leHi, (P.beam i).before P.label P.lt.le⟩

theorem flyCat : CAt ⊤ (v.fly i) z := /-impl-/ P.fly_reg P.tailMem P.leHi

theorem punct : p ∈ (j.beam i).punct j.G (32*j.w) := /-impl-/
  P.fly_punct le_rfl P.tailMem P.leHi P.lt.ne

variable [c.Ready]

theorem det : Raw.det (j.base.pull p) ≠ 0 := /-impl-/ P.onRay.det

theorem speed : sweep j i p = 2 * nu i x τ := /-impl-/ by
  unfold sweep
  rw [show grad4 (j.beam i).phase p = _ from P.onRay.phase_q P.lt.ne]
  rfl

theorem ne : sweep j i p ≠ 0 := /-impl-/ by
  rw [P.speed]
  exact mul_ne_zero (by norm_num) P.onRay.normal

theorem frameCat : CAt ⊤ (uncurry (frame i)) (x, τ) := /-impl-/ by
  have ht : CAt ⊤ (fun q : Pt × ℝ => (mat i q.1 q.2)⁻¹) (x, τ) :=
    P.onRay.good.smooth.matrix_inv_vc P.onRay.good.det
  exact (contDiffAt_snd.sub (contDiffAt_pi.mp contDiffAt_fst 0)).smul (ht.clm mv)

theorem unframe (y : Ten ℝ) :
    mat i x τ *ᵥ frame i x τ y = (τ - x 0) • y := /-impl-/ by
  rw [frame_apply, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv (mat i x τ) (isUnit_iff_ne_zero.mpr P.onRay.good.det), Matrix.one_mulVec]

theorem invertible : (frame i x τ).IsInvertible := /-impl-/ by
  have h : Injective (frame i x τ).toLinearMap := by
    intro a b e
    have e' := congrArg ((mat i x τ) *ᵥ ·) (show frame i x τ a = frame i x τ b from e)
    rw [P.unframe, P.unframe] at e'
    exact smul_right_injective _ (sub_ne_zero.mpr P.lt.ne) e'
  exact ⟨(LinearEquiv.ofBijective _ ⟨h, LinearMap.surjective_of_injective h⟩).toContinuousLinearEquiv,
    rfl⟩

theorem gen_reg : CAt ⊤ (gen v i) z := /-impl-/ by
  have hx : CAt ⊤ (lab v i) z := (P.load_reg P.tailMem).chain (X.tailL 3).contDiff.contDiffAt
  have hu : CAt ⊤ (fun y => (lab v i y, y 0)) z :=
    hx.prodMk (contDiffAt_pi.mp contDiffAt_id _)
  have hm : CAt ⊤ ContinuousLinearMap.inverse (uncurry (frame i) (x, τ)) :=
    P.invertible.contDiffAt_map_inverse
  exact ((hm.chain P.frameCat).clm_comp (P.frameCat.pd_snd () le_top)).neg.comp z hu

/-- In the signed cone frame the homogeneous transport is a constant. -/
theorem framed {y : ℝ → Ten ℝ} {g : Ten ℝ}
    (hy : HasDerivAt y (gen v i z (y τ) + g) τ) :
    HasDerivAt (fun u => frame i x u (y u)) (frame i x τ g) τ := /-impl-/ by
  have hf : HasDerivAt (frame i x) (deriv (frame i x) τ) τ :=
    (P.frameCat.right.diff le_top).hasDerivAt
  have d := hf.clm_apply hy
  rwa [map_add, gen, neg_apply, ContinuousLinearMap.comp_apply, map_neg,
    P.invertible.self_apply_inverse, add_neg_cancel_left] at d

/-- Time-normalized transport law on the rig. -/
theorem front {H : TenF} (hH : CAt 1 H p) :
    j.base.ice.front j.base.pull (j.beam i).phase H p =
      sweep j i p • (pd 0 (H ∘ v.fly i) z - gen v i z (H p)) := /-impl-/ by
  let y := H ∘ (j.beam i).a.fire j.G x
  let g := pd 0 (H ∘ v.fly i) z - gen v i z (y τ)
  have hy : HasDerivAt y (gen v i z (y τ) + g) τ := by
    have d := (hH.chain (P.flyCat.lower le_top)).diff1.along_path
      (X.hasDerivAt_time ..) (X.cons_tail z)
    unfold g
    rw [add_sub_cancel]
    simpa only [fly, X.tail_cons, X.cons_zero] using! d
  refine (P.onRay.good.front_eq P.lt.ne (P.onRay.decodes P.lt.ne) hH).trans ?_
  change (2 * nu i x τ / (τ - x 0)) •
    (mat i x τ *ᵥ deriv (fun u => frame i x u (y u)) τ) = sweep j i p • g
  rw [(P.framed hy).deriv, P.unframe, smul_smul,
    div_mul_cancel₀ _ (sub_ne_zero.mpr P.lt.ne), P.speed]

end Point
end Wind

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.Venue
