module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Inspection
public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.ShellVector
public import OAI.Analysis.AsymptoticField.Stress.Direction
import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.ColInterior

/-!
# Identification with physical velocity

For a scene realized by a chart Y, displacement changes Y to F=Y∘X.
We compare synthetic parcel velocity with u∘F, where u is the actual
Leray velocity of the impulse f pushed through F. The key identity
works in physical space under the bounded-support change of variables G
taking Y to F within the tubes. For v=u∘G,

    adj(DG) v = Leray ( adj(DG) v − DGᵀ ((u−f)∘G) ).

Indeed the left side is divergence-free, the bounded-support source has the
same curl by pullback, and div-curl uniqueness applies with decay.
In Y-labels the source is exactly of the form used
in the Neumann iteration.

We also give quantitative bounds on u using curl in material coordinates.
-/

open OAI.Analysis.AsymptoticField.SpatialIntegral OAI.Analysis.AsymptoticField.Stress
open OAI.Analysis.NormEstimates OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.AsymptoticField.Hyperfinite

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LaunchDepth

open Analysis.AsymptoticField Set Filter
open scoped FastCol FastMatrix FastNormed Topology Matrix Matrix.Norms.Elementwise

variable [Scale]

section Physical

/-! ## Hodge identity under bounded-support change of variables -/

namespace Physical

variable (G f : AsymptoticVector3 → AsymptoticVector3)

def stream (x) := (jacobianWithin univ G x).adjugate *ᵥ NearlyInternal.cLeray f (G x)
def slip (x) := (jacobianWithin univ G x)ᵀ *ᵥ (NearlyInternal.cLeray f (G x) - f (G x))
def load (x) := stream G f x - slip G f x

variable {G f} {S : Set AsymptoticVector3}

open Bornology

lemma hodge [NearlyInternal.ColKernelTheory] (hf : Regular f)
    (hG : Regular G) (bS : Bornology.IsBounded S)
    (h : ∀ x ∉ S, G x = x ∧ jacobianWithin univ G x = 1 ∧ f x = 0) :
    Regular (load G f) ∧ Function.support (load G f) ⊆ S ∧
      NearlyInternal.cLeray (load G f) = stream G f := by
  have bf := BoundedSupport.iff_isBounded.mpr (bS.subset (show Function.support f ⊆ S from
    fun x hx => by_contra fun hn => hx (h x hn).2.2))
  have hu := NearlyInternal.cLeray_op.reg hf bf
  have hj := hG.cjac uniqueDiffOn_univ
  have hv : Regular (stream G f) :=
    hj.adjugate.mulVec (hu.comp hG (mapsTo_univ ..))
  have hs : Regular (slip G f) :=
    hj.transpose.mulVec ((hu.sub hf).comp hG (mapsTo_univ ..))
  have hl : Regular (load G f) := hv.sub hs
  have bl : Function.support (load G f) ⊆ S := by
    intro x hx
    by_contra hn
    obtain ⟨h₁, h₂, h₃⟩ := h x hn
    exact hx (by simp [load, stream, slip, h₁, h₂, h₃])
  refine ⟨hl, bl, ?_⟩
  have b := BoundedSupport.iff_isBounded.mpr (bS.subset bl)
  rw [← NearlyInternal.cBs_ccurl hl b]
  refine (NearlyInternal.eq_cBs hv ?_ ?_ (b.ccurl _) ?_).symm
  · funext x
    unfold stream
    rw [cdiv_pull hG.atPoint hu.atPoint, NearlyInternal.cdiv_cLeray hf bf,
      Pi.zero_apply, Pi.zero_apply, mul_zero]
  · funext x
    symm
    unfold load
    rw [hv.atPoint.ccurl_sub hs.atPoint, sub_eq_self]
    unfold slip
    rw [ccurl_pull hG.atPoint (hu.sub hf).atPoint, hu.atPoint.ccurl_sub hf.atPoint,
      NearlyInternal.ccurl_cLeray hf bf, sub_self, Matrix.mulVec_zero]
  · have decay : Tendsto (NearlyInternal.cLeray f) (cobounded AsymptoticVector3) (𝓝 0) := by
      rw [← NearlyInternal.cBs_ccurl hf bf]
      exact NearlyInternal.cBs_tendsto (hf.ccurl uniqueDiffOn_univ) (bf.ccurl _)
    refine decay.congr' (mem_of_superset (show Sᶜ ∈ cobounded AsymptoticVector3 from bS) ?_)
    intro x hx
    change NearlyInternal.cLeray f x = stream G f x
    rw [stream, (h x hx).1, (h x hx).2.1, Matrix.adjugate_one, Matrix.one_mulVec]

end Physical

variable {e : EvalParams} {k : Scene} {w : State} {Y : Bool → AsymptoticVector3 → AsymptoticVector3}

/-! ## Size bounds for a placement -/

lemma tube34 : tube (3 / 4) ⊆ tube (17 / 20) := tube_mono (by norm_num)
lemma tube45 : tube (4 / 5) ⊆ tube (17 / 20) := tube_mono (by norm_num)
lemma tube17 : tube (17 / 20) ⊆ tube (9 / 10) := tube_mono (by norm_num)

namespace Chart

lemma det17 (h : Chart Y) (b) {p} (hp : p ∈ tube (17 / 20)) :
    IsUnit (jacobianWithin univ (Y b) p).det :=
  isUnit_iff_ne_zero.mpr (h.det b (tube17 hp))

lemma boundedSupport_impulse (h : Chart Y) (hw : w.OK e) :
    BoundedSupport (impulse Y w.N) :=
  BoundedSupport.iff_isBounded.mpr (h.bounded_impulse hw)

lemma regular_velocity [NearlyInternal.ColKernelTheory] (h : Chart Y) (hw : w.OK e) :
    Regular (velocity Y w.N) :=
  NearlyInternal.cLeray_op.reg (h.regular_impulse hw) (h.boundedSupport_impulse hw)

lemma pull_curl (h : Chart Y) (hw : w.OK e) (b) {p} (hp : p ∈ tube (4 / 5)) :
    ccurl univ (w.N b) p = (jacobianWithin univ (Y b) p).adjugate *ᵥ ccurl univ
      (impulse Y w.N) (Y b p) := by
  have he : (fun q => (jacobianWithin univ (Y b) q)ᵀ *ᵥ impulse Y w.N (Y b q)) =ᶠ[𝓝 p] w.N b :=
    mem_of_superset (tube_nhds (by norm_num : (4 : 𝓡) / 5 < 17 / 20) hp)
      (fun _ => h.pull_impulse hw b)
  rw [← ccurl_congr he,
    ccurl_pull (h.reg b).atPoint (h.regular_impulse hw).atPoint]

lemma curl_impulse (h : Chart Y) (hw : w.OK e) (b) {p} (hp : p ∈ tube (3 / 4)) :
    ccurl univ (impulse Y w.N) (Y b p) =
      ((jacobianWithin univ (Y b) p)⁻¹).adjugate *ᵥ ccurl univ (w.N b) p := by
  rw [h.pull_curl hw b (tube_mono (by norm_num) hp),
    Matrix.mulVec_mulVec, ← Matrix.adjugate_mul_distrib,
    Matrix.mul_nonsing_inv _ (h.det17 b (tube34 hp)),
    Matrix.adjugate_one, Matrix.one_mulVec]

lemma supp_curl' (h : Chart Y) {N : Bool → AsymptoticVector3 → AsymptoticVector3}
    {a} (hs : ∀ b, InTube (N b) a) :
    Function.support (ccurl univ (impulse Y N)) ⊆ image Y a :=
  (subset_tsupport _).trans ((tsupport_ccurl_subset ..).trans
    (closure_minimal (supp_impulse' hs) (h.closed_image _)))

structure Sized (e : EvalParams) (Y : Bool → AsymptoticVector3 → AsymptoticVector3) : Prop where
  chart : Chart Y
  center : ∃ c : AsymptoticVector3, ∀ b, ∀ p ∈ tube (17 / 20), ‖Y b p - c‖ ≤ e.L
  jac (b) : ∀ p ∈ tube (17 / 20), ‖jacobianWithin univ (Y b) p‖ ≤ e.L
  inv (b) : ∀ p ∈ tube (17 / 20), ‖(jacobianWithin univ (Y b) p)⁻¹‖ ≤ e.L

namespace Sized

variable (h : Sized e Y) (hw : w.OK e)
include h hw

lemma move : Sized e (motion Y w) where
  chart := h.chart.motion_chart hw
  center := let ⟨c, hc⟩ := h.center
            ⟨c, fun b _ hp => hc b _ ((hw.X_mem b (by norm_num)).mpr hp)⟩
  jac b p hp := by
    rw [h.chart.motion_jac hw]
    exact (norm_matMul_le_of_le (h.jac b _ ((hw.X_mem b (by norm_num)).mpr hp))
      (hw.X_jac_norm b p)).trans (mul_one _).le
  inv b p hp := by
    rw [h.chart.motion_jac hw, Matrix.mul_inv_rev]
    exact (norm_matMul_le_of_le (hw.X_inv_norm b p)
      (h.inv b _ ((hw.X_mem b (by norm_num)).mpr hp))).trans (one_mul _).le

lemma curl_bound {K} (hK : ∀ b p, ‖ccurl univ (w.N b) p‖ ≤ K) (x) :
    ‖ccurl univ (impulse Y w.N) x‖ ≤ e.L ^ 2 * K := by
  by_cases hx : ccurl univ (impulse Y w.N) x = 0
  · rw [hx, norm_zero]
    exact mul_nonneg (sq_nonneg _) ((norm_nonneg _).trans (hK true 0))
  obtain ⟨b, p, hp, rfl⟩ := mem_image_iff.mp (h.chart.supp_curl' hw.supp_N hx)
  rw [h.chart.curl_impulse hw b hp]
  exact norm_mulVec_le_of_le ((norm_adjugate_le _).trans
    (pow_le_pow_left₀ (norm_nonneg _) (h.inv b _ (tube34 hp)) _)) (hK b p)

variable [NearlyInternal.ColKernelTheory]

lemma vel_bound {M} (hN : ∀ b p, ‖w.N b p‖ ≤ M) (x) :
    ‖velocity Y w.N x‖ ≤ e.L * M := by
  refine NearlyInternal.cLeray_op.contraction (h.chart.regular_impulse hw)
    (h.chart.boundedSupport_impulse hw) (fun y => ?_) x
  by_cases hy : y ∈ image Y (3 / 4)
  · obtain ⟨b, p, hp, rfl⟩ := mem_image_iff.mp hy
    rw [h.chart.impulse_at hw b (tube34 hp)]
    exact norm_mulVec_le_of_le ((Matrix.norm_transpose _).trans_le (h.inv b _ (tube34 hp))) (hN b p)
  · rw [impulse_off hw hy, norm_zero]
    exact mul_nonneg e.L_pos.le ((norm_nonneg _).trans (hN true 0))

variable {K} (hK : ∀ b p, ‖ccurl univ (w.N b) p‖ ≤ K)
include hK

lemma vel_bound_curl (x) : ‖velocity Y w.N x‖ ≤ e.L ^ 3 * K := by
  obtain ⟨c, hc⟩ := h.center
  have hb : image Y (3 / 4) ⊆ Metric.closedBall c e.L := by
    intro y hy
    obtain ⟨b, p, hp, rfl⟩ := mem_image_iff.mp hy
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hc b _ (tube34 hp)
  rw [velocity, ← NearlyInternal.cBs_ccurl (h.chart.regular_impulse hw)
    (h.chart.boundedSupport_impulse hw),
    pow_succ' _ 2, mul_assoc]
  exact NearlyInternal.cBs_le ((h.chart.regular_impulse hw).ccurl uniqueDiffOn_univ)
    e.L_pos ((h.chart.supp_curl' hw.supp_N).trans hb) (h.curl_bound hw hK) x

lemma der_bound (x) : ‖jacobianWithin univ (velocity Y w.N) x‖ ≤ e.L ^ 2 * K := by
  rw [velocity, ← NearlyInternal.cBs_ccurl (h.chart.regular_impulse hw)
    (h.chart.boundedSupport_impulse hw)]
  exact NearlyInternal.jacobianWithin_cBs_le ((h.chart.regular_impulse hw).ccurl uniqueDiffOn_univ)
    ((h.chart.boundedSupport_impulse hw).ccurl _)
    (h.curl_bound hw hK) x

end Sized

/-! ## Change of variables in physical space -/

def warp (Y : Bool → AsymptoticVector3 → AsymptoticVector3) (w : State) (x : AsymptoticVector3) :=
  x + push Y (motion Y w - Y) x

section
variable (h : Chart Y) (hw : w.OK e)
include hw

lemma supp_motion_sub (Y : Bool → AsymptoticVector3 → AsymptoticVector3) (b) :
    InTube ((motion Y w - Y) b) (3 / 4) :=
  .of_zero fun p hp => by
    rw [Pi.sub_apply, Pi.sub_apply, motion, hw.X_off b hp, sub_self]

lemma warp_off {x} (hx : x ∉ image Y (3 / 4)) : warp Y w x = x := by
  rw [warp, add_eq_left]
  exact by_contra fun hz => hx (supp_push (supp_motion_sub hw Y) hz)

include h

lemma jac_warp_off {x} (hx : x ∉ image Y (3 / 4)) :
    jacobianWithin univ (warp Y w) x = 1 := by
  have he : warp Y w =ᶠ[𝓝 x] id :=
    ((h.closed_image _).isOpen_compl.eventually_mem hx).mono fun _ => warp_off hw
  rw [jacobianWithin_congr he, jacobianWithin_id]

lemma warp_at (b) {p} (hp : p ∈ tube (17 / 20)) : warp Y w (Y b p) = motion Y w b p := by
  rw [warp, h.push_at (f := motion Y w - Y) (fun b i hi =>
    ((h.motion_chart hw).periodic_int b hi).sub (h.periodic_int b hi)) b hp]
  exact add_sub_cancel ..

lemma regular_warp : Regular (warp Y w) :=
  RegularOn.id.add (h.regular_push
    (fun b => (((h.motion_chart hw).reg b).sub (h.reg b)).mono (subset_univ _))
    (fun b _ hi => ((h.motion_chart hw).periodic_int b hi).sub (h.periodic_int b hi))
    (fun b _ hp => supp_motion_sub hw Y b hp.2))

lemma warp_jac (b) {p} (hp : p ∈ tube (4 / 5)) :
    jacobianWithin univ (warp Y w) (Y b p) =
      jacobianWithin univ (motion Y w b) p * (jacobianWithin univ (Y b) p)⁻¹ := by
  have he : warp Y w ∘ (Y b) =ᶠ[𝓝 p] motion Y w b :=
    mem_of_superset (tube_nhds (by norm_num) hp) (fun _ => h.warp_at hw b)
  rw [← jacobianWithin_congr he, jacobianWithin_comp (h.regular_warp hw).atPoint.diff
    (h.reg b).atPoint.diff, mul_assoc,
    Matrix.mul_nonsing_inv _ (h.det17 b (tube45 hp)), mul_one]

end

open Physical

def actual (Y : Bool → AsymptoticVector3 → AsymptoticVector3)
    (w : State) (b : Bool) (p : AsymptoticVector3) :=
  velocity (motion Y w) w.N (motion Y w b p)

def feed (Y : Bool → AsymptoticVector3 → AsymptoticVector3) (w : State) :=
  load (warp Y w) (impulse (motion Y w) w.N)

lemma feed_spec [NearlyInternal.ColKernelTheory] (h : Chart Y) (hw : w.OK e) :
    Regular (feed Y w) ∧ Function.support (feed Y w) ⊆ image Y (3 / 4) ∧
      NearlyInternal.cLeray (feed Y w) = stream (warp Y w) (impulse (motion Y w) w.N) :=
  hodge ((h.motion_chart hw).regular_impulse hw) (h.regular_warp hw) (h.bounded_image _) fun _ hx =>
    ⟨warp_off hw hx, h.jac_warp_off hw hx,
      impulse_off hw (by rwa [motion_image hw le_rfl])⟩

end Chart

namespace Scene

open Chart hiding image velocity

namespace Realizes

variable (h : k.Realizes e Y)
include h

lemma sized (hk : k.OK e) : Sized e Y where
  chart := h.chart
  center := ⟨0, fun b _ hp => by rw [sub_zero]; exact h.bound b hp⟩
  jac b _ hp := by rw [← h.jac b hp]; exact (hk.bA b).bound _
  inv b _ hp := by rw [← h.inv b hp]; exact (hk.bB b).bound _

lemma jac_B (b) {p} (hp : p ∈ tube (17 / 20)) :
    jacobianWithin univ (Y b) p * k.B b p = 1 := by
  rw [h.inv b hp, Matrix.mul_nonsing_inv _ (h.chart.det17 b hp)]

variable (hw : w.OK e)
include hw

lemma motion_jac (b) {p} (hp : p ∈ tube (17 / 20)) :
    jacobianWithin univ (motion Y w b) p = k.J w b p := by
  rw [h.chart.motion_jac hw, hw.X_jac, J, h.jac b ((hw.X_mem b (by norm_num)).mpr hp)]

lemma warp_jac (b) {p} (hp : p ∈ tube (4 / 5)) :
    jacobianWithin univ (warp Y w) (Y b p) = 1 + k.Z w b p := by
  rw [h.chart.warp_jac hw b hp, h.motion_jac hw b (tube45 hp), ← h.inv b (tube45 hp),
    Z, sub_mul, h.jac b (tube45 hp), h.jac_B b (tube45 hp), add_sub_cancel]

lemma warp_pull (b) {p} (hp : p ∈ tube (4 / 5)) :
    (jacobianWithin univ (warp Y w) (Y b p))ᵀ *ᵥ impulse (motion Y w) w.N (motion Y w b p) =
      k.m w b p := by
  rw [h.chart.warp_jac hw b hp, Matrix.transpose_mul, ← Matrix.mulVec_mulVec,
    (h.chart.motion_chart hw).pull_impulse hw b (tube45 hp), m, h.inv b (tube45 hp)]

lemma feed_at (b) {p} (hp : p ∈ tube (4 / 5)) :
    feed Y w (Y b p) = k.source w (actual Y w) b p := by
  rw [feed, Physical.load, Physical.stream, Physical.slip,
    h.chart.warp_at hw b (tube45 hp), Matrix.mulVec_sub, h.warp_pull hw b hp,
    h.warp_jac hw b hp, sub_sub_eq_add_sub, add_comm, add_sub_assoc, ← Matrix.sub_mulVec]
  rw [source, adj, sub_sub, Matrix.transpose_add, Matrix.transpose_one]
  rfl

lemma actual_fixed [NearlyInternal.ColKernelTheory] (b) {p} (hp : p ∈ tube (4 / 5)) :
    actual Y w b p =
      NearlyInternal.cLeray (feed Y w) (Y b p) - k.adj w b p *ᵥ actual Y w b p := by
  rw [eq_sub_iff_add_eq, (h.chart.feed_spec hw).2.2, Physical.stream,
    h.chart.warp_at hw b (tube45 hp), h.warp_jac hw b hp, adj, Matrix.sub_mulVec,
    Matrix.one_mulVec, add_sub_cancel]
  rfl

end Realizes

/-! ## Compare through Leray -/

variable [NearlyInternal.ColKernelTheory]

/-- Compare synthetic projection of f with actual Leray of g. -/
lemma Realizes.compare (h : k.Realizes e Y) {f A} (hf : Source e f A)
    {g} (hg : Regular g) (hs : Function.support g ⊆ Chart.image Y (3 / 4))
    {D} (hD : 0 ≤ D)
    (he : ∀ b, ∀ p ∈ tube (3 / 4), ‖f b p - g (Y b p)‖ ≤ D)
    (b) {p} (hp : p ∈ tube (17 / 20)) :
    ‖k.P f b p - NearlyInternal.cLeray g (Y b p)‖ ≤ D := by
  have hper b i (hi : i ∈ cInt) := (hf.band b).periodic_int hi
  have hr := h.chart.regular_push (fun b => (hf.band b).reg.mono (subset_univ _)) hper
    (fun b _ hp => hf.supp b hp.2)
  have hs' := supp_push (Y := Y) hf.supp
  have bf := BoundedSupport.iff_isBounded.mpr ((h.chart.bounded_image _).subset hs')
  have bg := BoundedSupport.iff_isBounded.mpr ((h.chart.bounded_image _).subset hs)
  rw [h.project hf hr hs' (fun b _ => h.chart.push_at hper b) b hp, ← Pi.sub_apply,
    ← NearlyInternal.cLeray_op.sub hr hg bf bg]
  refine NearlyInternal.cLeray_op.contraction (hr.sub hg) (bf.sub bg) (fun x => ?_) _
  change ‖push Y f x - g x‖ ≤ D
  by_cases hx : x ∈ Chart.image Y (3 / 4)
  · obtain ⟨b, p, hp, rfl⟩ := mem_image_iff.mp hx
    rw [h.chart.push_at hper b (tube34 hp)]
    exact he b p hp
  · rw [show push Y f x = 0 from by_contra fun h => hx (hs' h),
      show g x = 0 from by_contra fun h => hx (hs h), sub_self, norm_zero]
    exact hD

namespace Realizes

variable (h : k.Realizes e Y) (hk : k.OK e) (hw : w.OK e)
include h hk hw

lemma improve {M} (hm : 0 ≤ M)
    (he : ∀ b, ∀ p ∈ tube (4 / 5), ‖k.velocity w b p - actual Y w b p‖ ≤ M)
    (b) {p} (hp : p ∈ tube (4 / 5)) :
    ‖k.velocity w b p - actual Y w b p‖ ≤ e.L⁻¹ * M := by
  rw [hk.fixed hw, step, h.actual_fixed hw b hp, sub_sub_sub_comm, ← Matrix.mulVec_sub]
  refine le_trans (um_sub ?_ (norm_mulVec_le_of_le ((hk.bAdj hw b).bound p) (he b p hp)))
    (by eval_bound e hm)
  obtain ⟨hg, hs, _⟩ := h.chart.feed_spec hw
  refine h.compare (hk.bSource hw (hk.bVelocity hw)) hg hs
    (mul_nonneg (e.Lneg_pos _).le hm) ?_ b (tube45 hp)
  intro b p hp
  have hp' : p ∈ tube (4 / 5) := tube_mono (by norm_num) hp
  rw [h.feed_at hw b hp', source_sub]
  exact norm_mulVec_le_of_le ((hk.bFb hw b).bound p) (he b p hp')

theorem velocity_actual (b) {p} (hp : p ∈ tube (4 / 5)) :
    k.velocity w b p = actual Y w b p := by
  refine e.eq_of_decay (C := e.L ^ 2 * e.R) fun n => ?_
  induction n generalizing b p with
  | zero =>
    rw [pow_zero, one_mul]
    exact um_sub ((hk.bVelocity hw b).bound p)
      ((((h.sized hk).move hw).vel_bound hw (fun b => (hw.bN b).bound) _).trans (by eval_bound e))
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    exact h.improve hk hw (mul_nonneg (e.Lneg_pos _).le (mul_nonneg (sq_nonneg _) e.R_pos.le))
      (fun b _ => ih b) b hp

theorem actual_drive (b) {p} (hp : p ∈ tube (4 / 5)) :
    actual Y w b p = jacobianWithin univ (Y b) (w.X b p) *ᵥ k.drive w b p := by
  rw [drive, Matrix.mulVec_mulVec, h.jac_B b ((hw.X_mem b (by norm_num)).mpr (tube45 hp)),
    Matrix.one_mulVec, h.velocity_actual hk hw b hp]

end Realizes
end Scene

end Physical

/-!
## Physical interpretation up to rigid motion

Velocity and stress in any placement related to a realizing chart
by a common rotation/reflection and translation. This flexibility
allows a local normalization of the chart while actual placements
carry global positions.
-/

variable {e : EvalParams} {w : State} {Q : AsymptoticMatrix3} {c : AsymptoticVector3}
variable {Y Y' : Bool → AsymptoticVector3 → AsymptoticVector3}

private lemma jac_rotate {f g : AsymptoticVector3 → AsymptoticVector3}
    {p : AsymptoticVector3} (hr : RegularAt f p)
    (he : g =ᶠ[𝓝 p] (fun x => Q *ᵥ f x + c)) :
    jacobianWithin univ g p = Q * jacobianWithin univ f p := by
  have hu : RegularAt (fun y => Q *ᵥ y) (f p) := (RegularAt.const _).mulVec RegularAt.id
  rw [jacobianWithin_congr he, jacobianWithin_add_const]
  exact (jacobianWithin_comp hu.diff hr.diff).trans (by rw [jacobianWithin_mulVec_id])

namespace Chart

/-- Normalizing a tangent after push. Used where the tangent is nonzero. -/
def tangent (Y : Bool → AsymptoticVector3 → AsymptoticVector3)
    (W : Bool → AsymptoticVector3 → AsymptoticVector3)
    (b : Bool) (p : AsymptoticVector3) : AsymptoticVector3 :=
  Raw.dir (jacobianWithin univ (Y b) p *ᵥ W b p)

theorem tangent_regularAt (hY : Chart Y)
    {W : Bool → AsymptoticVector3 → AsymptoticVector3} {b p} (hp : p ∈ tube (9 / 10))
    (hw : RegularAt (W b) p) (hn : W b p ≠ 0) :
    RegularAt (tangent Y W b) p := by
  have hv : jacobianWithin univ (Y b) p *ᵥ W b p ≠ 0 :=
    fun hz => hn (hY.mulVec_injective b hp (by rwa [Matrix.mulVec_zero]))
  let f x := jacobianWithin univ (Y b) x *ᵥ W b x
  change f p ≠ 0 at hv
  exact (Raw.reg_dir hv).comp ((hY.regular_jac b).atPoint.mulVec hw)

structure Aligned (Y Y' : Bool → AsymptoticVector3 → AsymptoticVector3)
    (Q : AsymptoticMatrix3) (c : AsymptoticVector3) : Prop where
  left : Chart Y
  right : Chart Y'
  orth : Qᵀ * Q = 1
  pos (b) : ∀ p ∈ tube (9 / 10), Y' b p = Q *ᵥ Y b p + c

namespace Aligned

variable (h : Aligned Y Y' Q c)
include h

lemma move (hw : w.OK e) : Aligned (motion Y w) (motion Y' w) Q c where
  left := h.left.motion_chart hw
  right := h.right.motion_chart hw
  orth := h.orth
  pos b _ hp := h.pos b _ ((hw.X_mem b (by norm_num)).mpr hp)

lemma clen_rot (v) : clen (Q *ᵥ v) = clen v := by
  unfold clen
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
    h.orth, Matrix.one_mulVec]

lemma norm_rot (v) : ‖Q *ᵥ v‖ = ‖v‖ := by
  rw [← norm_clen, h.clen_rot, norm_clen]

lemma norm_Q : ‖Q‖ ≤ 1 :=
  norm_matrix_le_iff_asymptoticUnitVec.mpr fun j => (h.norm_rot _).trans_le
    (norm_asymptoticUnitVec j).le

lemma inv_Q : Q⁻¹ = Qᵀ := Matrix.inv_eq_left_inv h.orth

lemma jac (b) {p} (hp : p ∈ tube (17 / 20)) :
    jacobianWithin univ (Y' b) p = Q * jacobianWithin univ (Y b) p :=
  jac_rotate (h.left.reg b).atPoint
    (mem_of_superset (tube_nhds (by norm_num) hp) (fun _ => h.pos b _))

lemma sized (hs : Sized e Y) : Sized e Y' where
  chart := h.right
  center := by
    obtain ⟨c', hc'⟩ := hs.center
    refine ⟨Q *ᵥ c' + c, fun b p hp => ?_⟩
    rw [h.pos b p (tube17 hp), add_sub_add_right_eq_sub, ← Matrix.mulVec_sub, h.norm_rot]
    exact hc' b p hp
  jac b p hp := by
    rw [h.jac b hp]
    exact (norm_matMul_le_of_le h.norm_Q (hs.jac b _ hp)).trans (one_mul _).le
  inv b p hp := by
    rw [h.jac b hp, Matrix.mul_inv_rev, h.inv_Q]
    exact (norm_matMul_le_of_le (hs.inv b _ hp)
      ((Matrix.norm_transpose _).trans_le h.norm_Q)).trans (mul_one _).le

lemma impulse_rot (hw : w.OK e) (x) :
    impulse Y' w.N (Q *ᵥ x + c) = Q *ᵥ impulse Y w.N x := by
  by_cases hx : x ∈ image Y (3 / 4)
  · obtain ⟨b, p, hp, rfl⟩ := mem_image_iff.mp hx
    rw [← h.pos b p (tube17 (tube34 hp)), h.right.impulse_at hw b (tube34 hp),
      h.left.impulse_at hw b (tube34 hp), h.jac b (tube34 hp), Matrix.mul_inv_rev,
      h.inv_Q, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mulVec_mulVec]
  · rw [impulse_off hw hx, Matrix.mulVec_zero]
    refine impulse_off hw fun hx' => hx ?_
    obtain ⟨b, p, hp, he⟩ := mem_image_iff.mp hx'
    rw [h.pos b p (tube17 (tube34 hp)), add_left_inj] at he
    have he' := congrArg (Qᵀ.mulVec) he
    simp only [Matrix.mulVec_mulVec, h.orth, Matrix.one_mulVec] at he'
    exact mem_image_iff.mpr ⟨b, p, hp, he'⟩

lemma velocity_rot [NearlyInternal.ColKernelTheory] (hw : w.OK e) (x) :
    velocity Y' w.N (Q *ᵥ x + c) = Q *ᵥ velocity Y w.N x := by
  simpa only [velocity, one_smul] using NearlyInternal.cLeray_rigid h.orth c 1
    (h.left.regular_impulse hw) (h.left.boundedSupport_impulse hw)
    (h.right.regular_impulse hw) (h.right.boundedSupport_impulse hw)
    (fun y => by rw [one_smul, h.impulse_rot hw]) x

end Aligned
end Chart

namespace Scene

open Chart (Aligned motion tangent)

variable {k : Scene}

structure FitStory (e : EvalParams) (k : Scene) (Y : Bool → AsymptoticVector3 → AsymptoticVector3)
    (w : State) : Prop extends Chart.Sized e (motion Y w) where
  vel (b) : ∀ p ∈ tube (4 / 5),
    Chart.velocity (motion Y w) w.N (motion Y w b p) =
      jacobianWithin univ (Y b) (w.X b p) *ᵥ k.drive w b p
  stress {F : Force} (hF : F.OK e) (b) {p} : p ∈ tube (4 / 5) →
      (∀ᶠ q in 𝓝 p, F.d b q = 0) →
    k.stress w F b p = (jacobianWithin univ (motion Y w b) p)ᵀ *ᵥ
      dirDerivWithin univ (F.W b p) (Chart.tangent (motion Y w) F.W b) p

lemma dir_plain (hk : k.OK e) {F : Force} (b) {p} (hd : F.d b p = 0) :
    k.dir w F b p = Raw.dir (k.J w b p *ᵥ F.W b p) := by
  rw [dir, den, hd, zero_pow (by decide : 2 ≠ 0), add_zero, pushW]
  exact Raw.dir_smul (inv_pos.mpr hk.h_pos) _

namespace Realizes

variable (h : k.Realizes e Y) (ha : Aligned Y Y' Q c) (hk : k.OK e) (hw : w.OK e)
include h ha hw

lemma aligned_jac (b) {p} (hp : p ∈ tube (17 / 20)) :
    jacobianWithin univ (motion Y' w b) p = Q * k.J w b p := by
  rw [(ha.move hw).jac b hp, h.motion_jac hw b hp]

include hk

lemma aligned_dir {F : Force} (b) {p} (hp : p ∈ tube (17 / 20)) (hd : F.d b p = 0) :
    tangent (motion Y' w) F.W b p = Q *ᵥ k.dir w F b p := by
  rw [tangent, h.aligned_jac ha hw b hp, ← Matrix.mulVec_mulVec, dir_plain hk b hd,
    Raw.dir, ← clen, ha.clen_rot, Raw.dir, Matrix.mulVec_smul]
  rfl

lemma aligned_stress {F : Force} (hF : F.OK e) (b) {p} (hp : p ∈ tube (4 / 5))
    (hd : ∀ᶠ q in 𝓝 p, F.d b q = 0) :
    k.stress w F b p = (jacobianWithin univ (motion Y' w b) p)ᵀ *ᵥ
      dirDerivWithin univ (F.W b p) (tangent (motion Y' w) F.W b) p := by
  have he : tangent (motion Y' w) F.W b =ᶠ[𝓝 p] (fun q => Q *ᵥ k.dir w F b q + 0) := by
    have ht : tube (17 / 20) ∈ 𝓝 p := tube_nhds (by norm_num) hp
    filter_upwards [ht, hd] with q hq hdq
    rw [add_zero, h.aligned_dir ha hk hw b hq hdq]
  rw [h.aligned_jac ha hw b (tube45 hp), ← jacobianWithin_mulVec,
    jac_rotate (hk.bDir hw hF b).reg.atPoint he, Matrix.mulVec_mulVec,
    Matrix.transpose_mul, mul_assoc, ← mul_assoc Qᵀ, ha.orth, one_mul, ← Matrix.mulVec_mulVec,
    jacobianWithin_mulVec]
  rfl

lemma story [NearlyInternal.ColKernelTheory] : FitStory e k Y' w := by
  have hs := (ha.sized (h.sized hk)).move hw
  exact {
    toSized := hs
    vel b p hp := by
      rw [(ha.move hw).pos b p (tube17 (tube45 hp)), (ha.move hw).velocity_rot hw,
        ← Chart.actual, h.actual_drive hk hw b hp,
        ha.jac b ((hw.X_mem b (by norm_num)).mpr (tube45 hp)), Matrix.mulVec_mulVec]
    stress := h.aligned_stress ha hk hw }

end Realizes

theorem FitsChart.story [NearlyInternal.ColKernelTheory]
    (h : k.FitsChart e Y) (hk : k.OK e) (hw : w.OK e) : FitStory e k Y w := by
  obtain ⟨hY, Y', Q, c, hr, hQ, he⟩ := h
  exact hr.story ⟨hr.chart, hY, hQ, he⟩ hk hw

end Scene

end VorticityPreparation.LaunchDepth

end

end OAI.MathematicalPhysics.NavierStokes
