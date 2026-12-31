module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Way.Lanes
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.PathFlightAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.PathWayDrift
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Flight.PathGout
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Sky.Flight
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIFT
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodize
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSOutwardPlaceFacts
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEBanach
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Jets
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# Proof of the lane geometry

Proofs in three parts.

1. Build optics on lanes. The ray map and contact law yield the phase
covector; the ray Jacobian governs expansion of the flow. Also
establish compactness and local finiteness properties.
2. Match all data after an echo, and between systems that agree in metric
germs along the packet to finite age.
3. Protect a system's finite range. Its points remain occupied after
small perturbations; this gives clearance even against new packets,
and yields a cutoff.

See PRS III.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Way

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

noncomputable section

section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter Stab.Port Stab.Laser.Ray EAlg
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

/-! ## Part 1: Optics -/

section

/-! ### Local inversion of coordinates -/

lemma jac_ne_bijective {F : V 4 → V 4} {z}
    (hd : (jacmat F z).det ≠ 0) : Function.Bijective (fderiv ℝ F z) := by
  rw [← funext (jacmat_mulVec F z)]
  have hu := (Matrix.isUnit_iff_isUnit_det _).mpr hd.isUnit
  exact ⟨Matrix.mulVec_injective_iff_isUnit.mpr hu, Matrix.mulVec_surjective_iff_isUnit.mpr hu⟩

lemma inverse {F : V 4 → V 4} {z x} (he : F z = x)
    (hc : ContDiffAt ℝ ∞ F z) (hd : (jacmat F z).det ≠ 0) :
    ∃ G, ContDiffAt ℝ ∞ G x ∧ G x = z ∧ ∀ᶠ y in 𝓝 x, F (G y) = y := by
  subst x
  have hb := jac_ne_bijective hd
  let e := ContinuousLinearEquiv.ofBijective (fderiv ℝ F z)
    (LinearMap.ker_eq_bot.mpr hb.1) (LinearMap.range_eq_top.mpr hb.2)
  have hn : (∞ : ℕ∞ω) ≠ 0 := by decide
  have he : HasFDerivAt F (e : V 4 →L[ℝ] V 4) z :=
    (hc.differentiableAt hn).hasFDerivAt
  exact ⟨_, hc.to_localInverse he hn, hc.localInverse_apply_image he hn,
    (hc.hasStrictFDerivAt' he hn).eventually_right_inverse⟩

variable {W : Way} {b : Bool} {i : UnitID} {l : Label} {x : V 4}

lemma On.map (hx : W.On b i l x) :
    W.map b i (l.pack (x 0)) = x := (W.map_pack ..).trans hx.eq

namespace Rays
variable (G : W.Rays)
include G

lemma near_pass (hx : W.On b i l x) :
    ∀ᶠ z in 𝓝 (l.pack (x 0)), W.Pass b i (Label.unpack z) (z 0) :=
  ((Label.cd_unpack (m := ∞)).continuous.prodMk (continuous_apply _)).continuousAt.eventually
    ((G.pass_open b i).mem_nhds (show W.Pass b i (Label.unpack _) _ from by
      simpa using hx.toPass))

lemma map_cd (hx : W.On b i l x) :
    ContDiffAt ℝ ∞ (W.map b i) (l.pack (x 0)) := by
  have h := (G.near_pass hx).self_of_nhds
  exact (G.place_cd h.has h.small h.after.le).comp (f := fun z => (Label.unpack z, z 0)) _
    (Label.cd_unpack.prodMk (contDiff_apply ..)).contDiffAt

lemma map_ne (hx : W.On b i l x) :
    (jacmat (W.map b i) (l.pack (x 0))).det ≠ 0 :=
  G.jac_ne hx.has (size_le hx.small) hx.after hx.off

lemma in_field (hx : W.On b i l x) : x ∈ field := by
  rw [← hx.eq]; exact G.place_mem hx.has hx.small hx.after

lemma label_eq (hx : W.On b i l x) : W.label b x = l := by
  obtain ⟨_, h⟩ := Classical.epsilon_spec (show ∃ l i, W.On b i l x from ⟨_, _, hx⟩)
  exact (G.unique h hx).2

lemma index_eq (hx : W.On b i l x) : W.index b x = i := by
  obtain ⟨_, h⟩ := Classical.epsilon_spec (show ∃ i l, W.On b i l x from hx.lanes)
  exact (G.unique h hx).1

lemma proper_eq (hx : W.On b i l x) : W.proper b x = l.1 := congrArg _ (G.label_eq hx)

lemma phase_eq (hx : W.On b i l x) : W.phase b x = l.1 / W.ζ i := by
  rw [phase, G.proper_eq hx, G.index_eq hx]

lemma inv_eq (hx : W.On b i l x) : W.inv b x = l.pack (x 0) := by rw [inv, G.label_eq hx]

lemma inversion (hx : W.On b i l x) :
    ContDiffAt ℝ ∞ (W.label b) x ∧ ∀ᶠ y in 𝓝 x, W.On b i (W.label b y) y := by
  obtain ⟨g, hg, he, hf⟩ := inverse hx.map (G.map_cd hx) (G.map_ne hx)
  have ht := hg.continuousAt.tendsto
  rw [he] at ht
  have hn : ∀ᶠ y in 𝓝 x, W.On b i (Label.unpack (g y)) y := by
    filter_upwards [hf, ht.eventually (G.near_pass hx)] with y hy hp
    have h : W.On b i _ (W.map b i (g y)) := hp.on
    rwa [hy] at h
  constructor
  · exact (Label.cd_unpack.contDiffAt.comp x hg).congr_of_eventuallyEq
      (hn.mono fun _ hy => G.label_eq hy)
  · filter_upwards [hn] with y hy
    rwa [G.label_eq hy]

lemma proper_cd (hx : W.On b i l x) : ContDiffAt ℝ ∞ (W.proper b) x :=
  (G.inversion hx).1.fst

lemma phase_germ (hx : W.On b i l x) :
    W.phase b =ᶠ[𝓝 x] fun y => (W.ζ i)⁻¹ * W.proper b y := by
  filter_upwards [(G.inversion hx).2] with y hy
  rw [phase, G.index_eq hy, div_eq_inv_mul]

lemma phase_cd (hx : W.On b i l x) : ContDiffAt ℝ ∞ (W.phase b) x :=
  (contDiffAt_const.mul (G.proper_cd hx)).congr_of_eventuallyEq (G.phase_germ hx)

lemma grad_phase (hx : W.On b i l x) : grad (W.phase b) x = (W.ζ i)⁻¹ • W.k b x := by
  funext j
  rw [grad, (G.phase_germ hx).pd_eq, pd_const_mul]; rfl

lemma k_cd (hx : W.On b i l x) : ContDiffAt ℝ ∞ (W.k b) x :=
  contDiffAt_pi.mpr fun j => (G.proper_cd hx).pd j (by decide)

lemma inv_cd (hx : W.On b i l x) : ContDiffAt ℝ ∞ (W.inv b) x :=
  Label.cd_pack.contDiffAt.comp x ((G.inversion hx).1.prodMk (contDiff_apply ..).contDiffAt)

lemma clk_cd (hx : W.On b i l x) : ContDiffAt ℝ ∞ (W.clock i ∘ W.proper b) x :=
  ContDiffAt.comp x (by rw [G.proper_eq hx]; exact G.clock_cd hx.has hx.small) (G.proper_cd hx)

lemma near_on (hx : W.On b i l x) :
    ∀ᶠ y in 𝓝 x, W.On b i (W.label b y) y ∧
      (W.Out b i (W.label b y) (y 0) ↔ W.Out b i l (x 0)) := by
  apply (G.inversion hx).2.and
  by_cases he : b = i.origin
  swap
  · simp [Out, he]
  have h := (G.clk_cd hx).continuousAt.tendsto
  rw [Function.comp_apply, G.proper_eq hx] at h
  have ht := (continuous_apply (0 : Fin 4)).tendsto x
  rcases (hx.off he).lt_or_gt with hn | hp
  · filter_upwards [ht.eventually_lt h hn] with y hy
    exact iff_of_false (fun ho => hy.not_gt ho.2) (fun ho => hn.not_gt ho.2)
  · filter_upwards [h.eventually_lt ht hp] with y hy
    exact iff_of_true ⟨he, hy⟩ ⟨he, hp⟩

/-! ### Phase covector and velocity -/

lemma k_sky (c : W.Contact) (hx : W.On b i l x) :
    W.k b x = orientation b i • Sky.cov (W.met b) (W.sky b i l (x 0)) := by
  let L : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  have he : W.proper b ∘ W.map b i =ᶠ[𝓝 (l.pack (x 0))] L :=
    (G.near_pass hx).mono fun _ hp => G.proper_eq hp.on
  funext j
  rw [← dotProduct_single_one (orientation b i • _) j]
  obtain ⟨v, hv⟩ := (jac_ne_bijective (G.map_ne hx)).2 (Pi.single j 1)
  rw [k, grad, pd, ← hv, c _ _ _ _ hx.has hx.small hx.after.le]
  have h := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ _ ((G.map_cd hx).differentiableAt (by decide)), hx.map, L.fderiv] at h
  · exact DFunLike.congr_fun h v
  · rw [hx.map]; exact (G.proper_cd hx).differentiableAt (by decide)

omit G in
lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Way.On.sky_eq (hx : W.On b i l x) :
    (W.sky b i l (x 0)).1 = x := (W.sky_place ..).trans hx.eq

lemma lives (hx : W.On b i l x) :
    Sky.LivesTo (W.met b) (W.sky b i l (x 0)) (x 0) := by
  rw [Sky.LivesTo, W.sky_t]
  exact (G.through hx.has hx.small hx.after hx.after).lives

lemma slices (hx : W.On b i l x) : Sliced (W.met b (W.sky b i l (x 0)).1) :=
  (G.lives hx).start.1.sliced_near.self_of_nhds

lemma det_ne (hx : W.On b i l x) : (W.met b x).det ≠ 0 := by
  rw [← hx.sky_eq]; exact (G.slices hx).det_ne

lemma null_cd (hx : W.On b i l x) : ContDiffAt ℝ ∞ (W.nullVec b) x :=
  (isBoundedBilinearMap_matrix_mulVec.contDiffAt_comp
    ((G.met_cd b).contDiffAt.matrix_inv (G.det_ne hx)) (G.k_cd hx)).neg

variable (c : W.Contact)
include c

lemma k_null (hx : W.On b i l x) :
    bil ((W.met b x)⁻¹) (W.k b x) (W.k b x) = 0 := by
  have h := (Sky.cov_wav (G.slices hx) (G.lives hx).start.2).null
  rw [hx.sky_eq] at h
  rw [G.k_sky c hx, bil_smul_left, bil_smul_right, h, mul_zero, mul_zero]

lemma null_sky (hx : W.On b i l x) :
    W.nullVec b x = orientation b i • Sky.nullVec (W.met b) (W.sky b i l (x 0)) := by
  rw [nullVec, G.k_sky c hx, Matrix.mulVec_smul, Sky.nullVec, hx.sky_eq, smul_neg]

lemma null_pos (hx : W.On b i l x) : 0 < orientation b i * W.nullVec b x 0 := by
  have h : orientation b i * orientation b i = 1 := by unfold orientation; split <;> norm_num
  rw [G.null_sky c hx, Pi.smul_apply, smul_eq_mul, ← mul_assoc, h, one_mul]
  exact Sky.nullVec_pos (G.slices hx) (G.lives hx).start.2

lemma null_ne (hx : W.On b i l x) : W.nullVec b x 0 ≠ 0 :=
  right_ne_zero_of_mul (G.null_pos c hx).ne'

lemma k_ne (hx : W.On b i l x) : W.k b x ≠ 0 := by
  intro h
  apply G.null_ne c hx
  simp [nullVec, h]

lemma velocity_cd (hx : W.On b i l x) : ContDiffAt ℝ ∞ (W.velocity b) x :=
  ((contDiffAt_pi.mp (G.null_cd hx) 0).inv (G.null_ne c hx)).smul (G.null_cd hx)

lemma velocity_eq (hx : W.On b i l x) :
    W.velocity b x = (Sky.rayGen (W.met b) (W.sky b i l (x 0))).1 := by
  rw [velocity, inv_smul_eq_iff₀ (G.null_ne c hx),
    G.null_sky c hx, Pi.smul_apply, smul_eq_mul, ← smul_smul]
  exact congrArg _ (Sky.nullVec_eq (G.slices hx) (G.lives hx).start.2)

lemma velocity_sky (hx : W.On b i l x) :
    W.velocity b x = tx 1 (Bichar.vel (W.met b x) (W.sky b i l (x 0)).2) := by
  rw [G.velocity_eq c hx, Sky.fst_rayGen, hx.sky_eq]; rfl

lemma deriv_place (hx : W.On b i l x) :
    HasDerivAt (W.place b i l) (W.velocity b x) (x 0) := by
  rw [G.velocity_eq c hx]
  have hd := (G.lives hx).deriv
  rw [← G.follows hx.has hx.small hx.after hx.after] at hd
  refine ((ContinuousLinearMap.fst ℝ _ _).hasFDerivAt.comp_hasDerivAt _ hd).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hx.after] with t ht
  change W.place b i l t = (_ : Sky).1
  rw [← G.follows hx.has hx.small hx.after ht, W.sky_place]

end Rays

lemma deriv_pack (l : Label) (t) : HasDerivAt l.pack (Pi.single 0 1) t := by
  rw [← tx_single_zero]
  exact (hasDerivAt_id' _).tx (hasDerivAt_const _ _)

namespace Rays

lemma vel_pd (G : W.Rays) (c : W.Contact) (hx : W.On b i l x) :
    pd 0 (W.map b i) (l.pack (x 0)) = W.velocity b x := by
  have hd := ((G.map_cd hx).differentiableAt (by decide)).hasFDerivAt
  have he : W.map b i ∘ l.pack = W.place b i l := funext (W.map_pack b i l)
  have h := hd.comp_hasDerivAt _ (deriv_pack ..)
  rw [he] at h
  exact h.unique (G.deriv_place c hx)

/-! ### Density smoothness -/

abbrev jac (W : Way) (b : Bool) (i : UnitID) (x : V 4) :=
  (jacmat (W.map b i) (W.inv b x)).det

abbrev denominator (W : Way) (b : Bool) (i : UnitID) (x : V 4) :=
  W.vol b x * |W.nullVec b x 0| * |jac W b i x|

variable (G : W.Rays)
include G

lemma jac_ne_inv (hx : W.On b i l x) : jac W b i x ≠ 0 := by
  rw [jac, G.inv_eq hx]; exact G.map_ne hx

lemma vol_pos (hx : W.On b i l x) : 0 < W.vol b x :=
  Real.sqrt_pos.mpr (abs_pos.mpr (G.det_ne hx))

lemma jac_cd (hx : W.On b i l x) : ContDiffAt ℝ ∞ (jac W b i) x := by
  apply ContDiffAt.comp (g := fun z => (jacmat (W.map b i) z).det) x _ (G.inv_cd hx)
  rw [G.inv_eq hx]
  exact ((G.map_cd hx).jacmat (by decide)).matrix_det

lemma vol_cd (hx : W.On b i l x) : ContDiffAt ℝ ∞ (W.vol b) x :=
  ((G.met_cd b).contDiffAt.matrix_det.abs (G.det_ne hx)).sqrt (abs_ne_zero.mpr (G.det_ne hx))

variable (c : W.Contact)
include c

lemma denominator_pos (hx : W.On b i l x) : 0 < denominator W b i x :=
  mul_pos (mul_pos (G.vol_pos hx) (abs_pos.mpr (G.null_ne c hx))) (abs_pos.mpr (G.jac_ne_inv hx))

lemma flux_pos (hx : W.On b i l x) : 0 < W.flux b x := by
  rw [flux, G.index_eq hx]
  exact div_pos (Real.exp_pos _) (G.denominator_pos c hx)

lemma flux_cd (hx : W.On b i l x) : ContDiffAt ℝ ∞ (W.flux b) x := by
  have hd : ContDiffAt ℝ ∞ (denominator W b i) x :=
    ((G.vol_cd hx).mul ((contDiffAt_pi.mp (G.null_cd hx) 0).abs (G.null_ne c hx))).mul
      ((G.jac_cd hx).abs (G.jac_ne_inv hx))
  have hn := (((G.clk_cd hx).sub (contDiff_apply ℝ ℝ 0).contDiffAt).const_smul (2 : ℝ)).exp
  apply (hn.div hd (G.denominator_pos c hx).ne').congr_of_eventuallyEq
  filter_upwards [(G.inversion hx).2] with y hy
  rw [flux, G.index_eq hy]
  rfl

abbrev wt (W : Way) (b : Bool) (x : V 4) := W.current b x 0

lemma wt_cd (hx : W.On b i l x) : ContDiffAt ℝ ∞ (wt W b) x :=
  contDiffAt_pi.mp (show ContDiffAt ℝ ∞ (W.current b) x from
    ((((contDiff_apply ..).contDiffAt.const_smul (2 : ℝ)).exp.mul (G.vol_cd hx)).mul
      (G.flux_cd c hx)).smul (G.null_cd hx)) 0

lemma current_eq (hx : W.On b i l x) : W.current b x = wt W b x • W.velocity b x := by
  rw [wt, current, Pi.smul_apply, smul_eq_mul, velocity, smul_smul, mul_assoc _ (W.nullVec b x 0),
    mul_inv_cancel₀ (G.null_ne c hx), mul_one]

lemma weight (hx : W.On b i l x) :
    wt W b x * |(jacmat (W.map b i) (l.pack (x 0))).det| =
      orientation b i * Real.exp (2 * W.clock i l.1) := by
  have e : 2 * W.clock i l.1 =
      2 * x 0 + 2 * (W.clock i (W.proper b x) - x 0) := by rw [G.proper_eq hx]; ring
  have f : Real.exp (2 * (W.clock i (W.proper b x) - x 0)) =
      W.flux b x * denominator W b i x := by
    rw [flux, G.index_eq hx]
    exact (div_mul_cancel₀ _ (G.denominator_pos c hx).ne').symm
  have p : W.nullVec b x 0 = orientation b i * |W.nullVec b x 0| := by
    have h := G.null_pos c hx
    unfold orientation at *
    split at h <;> rename_i he
    · rw [ite_eq_left he, one_mul]; rw [one_mul] at h; rw [abs_of_pos h]
    · rw [ite_eq_right he, neg_one_mul]; rw [neg_one_mul, neg_pos] at h; rw [abs_of_neg h, neg_neg]
  rw [wt, current, Pi.smul_apply, smul_eq_mul, p, ← G.inv_eq hx,
    e, Real.exp_add, f, denominator, jac]
  ring

end Rays

/-! ### Divergence

As in `Stab/Laser/Ray/Local/Density` (we borrow some short lemmas).
For a ray map `F` and a current written `w v`, with `v` the ray velocity,
it suffices that `w(F) |det DF|` is constant along the first coordinate.
Indeed `div v` measures expansion, i.e. the log derivative of the Jacobian.
-/

namespace Divergence

lemma pd_jac {F : V 4 → V 4} {z : V 4} (hc : ContDiffAt ℝ ∞ F z) :
    pd 0 (jacmat F) z = jacmat (pd 0 F) z := by
  ext i j
  have hj := (hc.jacmat (r := 1) (by decide)).differentiableAt (by decide)
  have hp := (hc.pd j (by decide : (1 : ℕ∞ω) + 1 ≤ _)).differentiableAt (by decide)
  rw [← pd_matrix_elem hj]
  simp only [jacmat_apply]
  rw [pd_apply hp, pd_comm (hc.of_le (by decide))]

lemma abs_deriv {a : ℝ → ℝ} {u b : ℝ} (ha : a u ≠ 0)
    (hd : HasDerivAt a (a u * b) u) :
    HasDerivAt (fun t => |a t|) (|a u| * b) u := by
  rcases ha.lt_or_gt with hn | hp
  · simpa only [abs_of_neg hn, neg_mul, one_mul] using! ((hasDerivAt_abs_neg hn).comp u hd)
  · simpa only [abs_of_pos hp, one_mul] using! ((hasDerivAt_abs_pos hp).comp u hd)

lemma div_smul {w : V 4 → ℝ} {v : V 4 → V 4}
    (hw : DifferentiableAt ℝ w x) (hv : DifferentiableAt ℝ v x) :
    ∑ i, pd i (fun x => w x • v x) x i =
      fderiv ℝ w x (v x) + w x * (jacmat v x).trace := by
  rw [fderiv_apply_eq_sum_pd, Matrix.trace, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pd_fun_smul hw hv, smul_eq_mul, mul_comm (v x i)]
  rfl

/-- Absolute map Jacobian. -/
def J (F : V 4 → V 4) (z : V 4) := |(jacmat F z).det|

variable {F v : V 4 → V 4} {p : ℝ → V 4} {t : ℝ}
  (hp : HasDerivAt p (Pi.single 0 1) t)
  (hc : ContDiffAt ℝ ∞ F (p t))
  (hn : (jacmat F (p t)).det ≠ 0)
  (he : pd 0 F =ᶠ[𝓝 (p t)] v ∘ F)
  (hv : DifferentiableAt ℝ v (F (p t)))

include hp hc hn he hv

lemma expansion : HasDerivAt (J F ∘ p)
    (J F (p t) * (jacmat v (F (p t))).trace) t := by
  have hj := (hc.jacmat (r := 1) (by decide)).differentiableAt (by decide)
  have hd : pd 0 (fun z => (jacmat F z).det) (p t) =
      (jacmat F (p t)).det * (jacmat v (F (p t))).trace := by
    rw [pd_det hj hn, pd_jac hc, he.jacmat_eq, jacmat_comp hv (hc.differentiableAt (by decide)),
      ← mul_assoc _ _ (jacmat F _), Matrix.trace_mul_cycle,
      Matrix.mul_nonsing_inv _ hn.isUnit, one_mul]
  apply abs_deriv (a := fun u => (jacmat F (p u)).det) hn
  rw [← hd]
  exact hj.matrix_det.hasFDerivAt.comp_hasDerivAt _ hp

lemma conserved {w : V 4 → ℝ} {C : ℝ}
    (hw : DifferentiableAt ℝ w (F (p t)))
    (hC : ∀ᶠ u in 𝓝 t, w (F (p u)) * J F (p u) = C) :
    ∑ j, pd j (fun x => w x • v x) (F (p t)) j = 0 := by
  have hd : HasDerivAt (F ∘ p) (v (F (p t))) t := by
    rw [← show pd 0 F (p t) = v (F (p t)) from he.eq_of_nhds]
    exact (hc.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt _ hp
  have h := (hw.hasFDerivAt.comp_hasDerivAt t hd).mul (expansion hp hc hn he hv)
  have hz := h.unique ((hasDerivAt_const t C).congr_of_eventuallyEq hC)
  simp only [Function.comp_apply] at hz
  rw [mul_comm (J F _) _, ← mul_assoc, ← add_mul] at hz
  rw [div_smul hw hv]
  exact (mul_eq_zero.mp hz).resolve_right (abs_ne_zero.mpr hn)

end Divergence

namespace Rays

variable (G : W.Rays)
include G

lemma current_div (c : W.Contact) (hx : W.On b i l x) :
    ∑ j, pd j (W.current b) x j = 0 := by
  have h : W.current b =ᶠ[𝓝 x] fun y => wt W b y • W.velocity b y :=
    (G.inversion hx).2.mono fun _ hy => G.current_eq c hy
  simp_rw [h.pd_eq]
  rw [← hx.map]
  refine Divergence.conserved (deriv_pack ..) (G.map_cd hx) (G.map_ne hx) ?_ ?_ ?_
    (C := orientation b i * Real.exp (2 * W.clock i l.1)) ?_
  · filter_upwards [G.near_pass hx] with z hp
    have e := G.vel_pd c hp.on
    rw [W.place_time, Label.pack_unpack] at e
    exact e
  · rw [hx.map]; exact (G.velocity_cd c hx).differentiableAt (by decide)
  · rw [hx.map]; exact (G.wt_cd c hx).differentiableAt (by decide)
  · have ht : ∀ᶠ u in 𝓝 (x 0), W.Pass b i l u :=
      (continuous_const.prodMk continuous_id).continuousAt.eventually
        ((G.pass_open b i).mem_nhds hx.toPass)
    filter_upwards [ht] with u hu
    rw [W.map_pack]
    exact G.weight c hu.on

end Rays

/-! ### Chamber overlap -/

open Cyl in
lemma overlap :
    putAt b x ∈ putAt (!b) '' field ↔ Flight.invR 0.138 < rad (sp x) := by
  have hr : (0.138 : ℝ) ∈ Icc 0.110 0.1425 := by constructor <;> norm_num
  calc
    _ ↔ putAt b x ∈ port (!b) ∧ rad (sp (getAt (!b) (putAt b x))) < 0.138 := by
      constructor
      · rintro ⟨y, hy, e⟩
        rw [← e, getAt_putAt]
        exact ⟨putAt_mem .., hy⟩
      · rintro ⟨hp, hr⟩; exact ⟨_, hr, putAt_getAt hp⟩
    _ ↔ _ := by rw [putAt, getAt, sp_taus, other_lt hr, sp_taus, Flight.invR]

lemma inv_sleeve {r : ℝ} (l : Flight.invR 0.138 < r) (u : r < 0.138) :
    Flight.invR r ∈ sleeve ∧ Flight.invR r < 0.138 := by
  have p : 0 < r := (lt_trans (by norm_num) sleeve_lo.1).trans l
  have lo : Flight.invR 0.138 < Flight.invR r := div_lt_div_of_pos_left (by norm_num) p u
  have hi : Flight.invR r < 0.138 :=
    (div_lt_iff₀ p).mpr ((div_lt_iff₀' (by norm_num)).mp l)
  exact ⟨⟨lo.le, hi.le⟩, hi⟩

namespace Rays
variable (G : W.Rays)
include G

lemma on_swap {y} (hx : W.On b i l x) (hy : y ∈ field) (e : putAt b x = putAt (!b) y) :
    W.On (!b) i l y ∧ ¬ W.Out b i l (x 0) := by
  have lo := overlap.mp ⟨y, hy, e.symm⟩
  have hi : rad (sp x) < 0.138 := G.in_field hx
  have hr : rad (sp x) ∈ sleeve := ⟨lo.le, hi.le⟩
  obtain ⟨h₁, h₂⟩ := G.on_reach hx hr
  have t := (le_of_not_gt (h₁.not.mpr (lt_irrefl _))).antisymm
    (le_of_not_gt (h₂.not.mpr (lt_irrefl _)))
  constructor
  · have he := G.reach_swap b hx.has hx.small hr
    rw [t, hx.eq, e] at he
    rw [putAt_injective _ he]
    obtain ⟨hs, hu⟩ := inv_sleeve lo hi
    exact (G.reach_pass (!b) hx.has hx.small hs hu).on
  · rintro ⟨rfl, ho⟩
    rw [← t] at ho
    exact ((G.reach_seam hx.has hx.small hr).trans (G.seams hx.has hx.small).1).not_gt ho

lemma tile_own {j} (hi : W.has i) (hb : b = i.origin) (hx : x ∈ W.tile i)
    (hon : W.On b j l x) : i = j := by
  by_contra e
  refine disjoint_left.mp (G.clearance hi hon.has e) (show putAt b x ∈ _ from ?_) ?_
  · subst b
    exact .inl ⟨x, le_trans (show ‖W.zoom i x‖ ≤ 1 from hx) (by norm_num : (1 : ℝ) ≤ 2), rfl⟩
  · exact .inr ⟨b, l, _, (size_le hon.small).trans (by norm_num), hon.after.le, congrArg _ hon.eq⟩

lemma on_lane (hx : x ∈ W.lanes b) : W.On b (W.index b x) (W.label b x) x := by
  obtain ⟨i, l, h⟩ := hx
  rw [G.index_eq h, G.label_eq h]; exact h

theorem optics (c : W.Contact) : W.Optics where
  toRays := G
  lanes_field _ _ hx := G.in_field (G.on_lane hx)
  lanes_open _ := isOpen_iff_mem_nhds.mpr fun _ hx =>
    ((G.inversion (G.on_lane hx)).2.mono fun _ hy => hy.lanes)
  on_lane := G.on_lane
  label_eq := G.label_eq
  index_eq := G.index_eq
  proper_eq := G.proper_eq
  phase_eq := G.phase_eq
  near_on := G.near_on
  label_cd hx := (G.inversion (G.on_lane hx)).1
  proper_cd hx := G.proper_cd (G.on_lane hx)
  phase_cd hx := G.phase_cd (G.on_lane hx)
  k_cd hx := G.k_cd (G.on_lane hx)
  null_cd hx := G.null_cd (G.on_lane hx)
  velocity_cd hx := G.velocity_cd c (G.on_lane hx)
  flux_cd hx := G.flux_cd c (G.on_lane hx)
  k_sky := G.k_sky c
  grad_phase := G.grad_phase
  k_ne hx := G.k_ne c (G.on_lane hx)
  k_null hx := G.k_null c (G.on_lane hx)
  null_ne hx := G.null_ne c (G.on_lane hx)
  null_pos := G.null_pos c
  velocity_sky := G.velocity_sky c
  deriv_place := G.deriv_place c
  flux_pos hx := G.flux_pos c (G.on_lane hx)
  current_div hx := G.current_div c (G.on_lane hx)
  overlap_iff _ := overlap
  on_swap := G.on_swap
  phase_swap hx hy e := by
    obtain ⟨_, _, h⟩ := hx
    rw [G.phase_eq h, G.phase_eq (G.on_swap h hy e).1]
  tile_own := G.tile_own

end Rays

/-! ### Compactness at bounded aperture and age -/

namespace Patches

open Cyl
variable (G : W.Patches) {q H : ℝ}

/-- Even on the edge of the aperture we have continuity. -/
lemma closed_place (g : W.Patches) (hi : W.has i) {t}
    (hl : W.size i l ≤ 16) (ht : W.start b i l ≤ t) :
    ContDiffAt ℝ ∞ (Function.uncurry (W.place b i)) (l, t) := by
  have e : Function.uncurry (W.place b i) = fun z => (W.sky b i z.1 z.2).1 :=
    funext fun _ => (W.sky_place ..).symm
  rw [e]; exact (g.sky_cd hi hl ht).fst

/-- Bounded ray extent, in one chamber. -/
def Catch (W : Way) (b) (i : UnitID) (q H) :=
  Function.uncurry (W.place b i) ''
    {z | (W.size i z.1 ≤ q ∧ W.start b i z.1 ≤ z.2) ∧ i.age z.2 ≤ H}

lemma catch_on (hx : W.On b i l x) (hl : W.size i l ≤ q) (ht : i.age (x 0) ≤ H) :
    x ∈ Catch W b i q H :=
  ⟨(l, x 0), ⟨⟨hl, hx.after.le⟩, ht⟩, hx.eq⟩

include G

lemma cont_start (hi : W.has i) (b) (hq : q ≤ 16) :
    ContinuousOn (W.start b i) {l | W.size i l ≤ q} :=
  fun _ hl => (G.start_cd b hi (le_trans hl hq)).continuousAt.continuousWithinAt

lemma catch_compact (hi : W.has i) (b) (hq : q ≤ 16) (H) :
    IsCompact (Catch W b i q H) := by
  apply IsCompact.image_of_continuousOn
  · have hk := G.compact_labels hi q
    have hc := G.cont_start hi b hq
    obtain ⟨a, ha⟩ := hk.bddBelow_image hc
    apply (hk.prod (isCompact_Icc (a := a) (b := H + shift i.slot))).of_isClosed_subset
    · exact (hk.isClosed.epigraph hc).inter
        (isClosed_le (continuous_snd.sub continuous_const) continuous_const)
    · rintro _ ⟨⟨hl, ht⟩, hu⟩
      exact ⟨hl, le_trans (ha ⟨_, hl, rfl⟩) ht, sub_le_iff_le_add.mp hu⟩
  · rintro ⟨_, _⟩ ⟨⟨hl, ht⟩, -⟩
    exact (G.closed_place hi (hl.trans hq) ht).continuousAt.continuousWithinAt

lemma range_compact (hi : W.has i) (H) : IsCompact (W.range i H) := by
  have e : W.range i H =
      putAt i.origin '' W.tile i ∪ ⋃ b, putAt b '' Catch W b i 16 H := by
    unfold range
    congr 1
    ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨b, l, t, hl, ht, ha, he⟩; exact ⟨b, _, ⟨(l, t), ⟨⟨hl, ht⟩, ha⟩, rfl⟩, he⟩
    · rintro ⟨b, _, ⟨⟨l, t⟩, ⟨⟨hl, ht⟩, ha⟩, rfl⟩, he⟩; exact ⟨b, l, t, hl, ht, ha, he⟩
  rw [e]
  exact ((G.tile_compact hi).image (contDiff_putAt _).continuous).union
    (isCompact_iUnion fun b => (G.catch_compact hi b le_rfl H).image (contDiff_putAt b).continuous)

lemma off_through (hi : W.has i) (hx : x ∈ field) (hq : q < 16)
    (hv : b = i.origin → ∀ l, W.size i l ≤ q → x ≠ W.center i l.1)
    (hn : ∀ l, W.size i l ≤ q → i.age (x 0) ≤ H → ¬ W.On b i l x) :
    ∀ᶠ y in 𝓝 x, ∀ l, W.size i l ≤ q → i.age (y 0) ≤ H → ¬ W.On b i l y := by
  have ho : x ∉ Catch W b i q H := by
    rintro ⟨⟨l, t⟩, ⟨⟨hl, ht⟩, ha⟩, rfl⟩
    change W.start b i l ≤ t at ht
    have hm : l ∈ W.labels i := hl.trans_lt hq
    apply hn l hl ha
    refine Pass.on ⟨hi, hm, ht.lt_of_ne ?_, ?_⟩
    · rintro rfl; exact (G.start_rad b hi hm).not_lt hx
    · rintro rfl rfl; exact hv rfl l hl (G.vertex hi hm)
  filter_upwards [(G.catch_compact hi b hq.le H).isClosed.isOpen_compl.mem_nhds ho] with y hy
  exact fun _ hl ht hon => hy (catch_on hon hl ht)

lemma off (hi : W.has i) (hx : x ∈ field) (hq : q < 16)
    (hv : b = i.origin → ∀ l, W.size i l ≤ q → x ≠ W.center i l.1)
    (hn : ∀ l, W.size i l ≤ q → ¬ W.On b i l x) :
    ∀ᶠ y in 𝓝 x, ∀ l, W.size i l ≤ q → ¬ W.On b i l y := by
  obtain ⟨H, hH⟩ := exists_gt (i.age (x 0))
  have hc : Continuous (fun y : V 4 => i.age (y 0)) :=
    (continuous_apply _).sub continuous_const
  filter_upwards [G.off_through (H := H) hi hx hq hv (fun l hl _ => hn l hl),
    (hc.tendsto x).eventually (gt_mem_nhds hH)] with y hy ha
  exact fun l hl => hy l hl ha.le

/-! #### Finitely many indices in a slot window -/

lemma ticks_pos : 0 < W.ticks := (by decide : 0 < 2).trans_le G.ticks_two

lemma has_home (hi : W.has i) : W.has (i.reduce W.ticks) ∧ (i.reduce W.ticks).Home W.ticks :=
  ⟨(G.has_echo _ (i.epoch W.ticks)).mp (by rwa [i.shift_reduce]), i.reduce_home G.ticks_pos⟩

lemma locally_finite (x : V 4) (a b : ℝ) :
    ∃ S : Set UnitID, S.Finite ∧ ∀ᶠ y in 𝓝 x, ∀ i, W.has i → i.age (y 0) ∈ Icc a b → i ∈ S := by
  obtain ⟨u, hu⟩ := exists_lt (x 0)
  obtain ⟨v, hv⟩ := exists_gt (x 0)
  obtain ⟨l, hl⟩ := exists_int_lt ((u - b) / Real.log 2)
  obtain ⟨r, hr⟩ := exists_int_gt ((v - a) / Real.log 2)
  let f (p : UnitID × ℤ) : UnitID :=
    { p.1 with toTag := { p.1.toTag with slot := p.2 } }
  refine ⟨_, (G.finite.prod (finite_Icc l r)).image f, ?_⟩
  filter_upwards [((continuous_apply 0).tendsto x).eventually (Ioo_mem_nhds hu hv)] with y hy
  rintro i hi ⟨ha, hb⟩
  refine ⟨(i.reduce W.ticks, i.slot), ⟨G.has_home hi, ?_⟩, rfl⟩
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  change i.slot ∈ Icc l r
  constructor
  · apply Int.cast_le (R := ℝ) |>.mp
    exact hl.le.trans ((div_le_iff₀ hp).mpr
      (sub_le_iff_le_add'.mpr (hy.1.le.trans (sub_le_iff_le_add.mp hb))))
  · apply Int.cast_le (R := ℝ) |>.mp
    apply le_trans _ hr.le
    exact (le_div_iff₀ hp).mpr (le_sub_iff_add_le'.mpr
      ((le_sub_iff_add_le.mp ha).trans hy.2.le))

lemma hole_compact (hi : W.has i) : IsCompact (W.hole i) := by
  have hd : L ≤ 2 := by norm_num [L]
  apply IsCompact.image_of_continuousOn
  · apply (isCompact_closedBall (0 : V 4) (2 * L)).of_isClosed_subset
    · exact (isClosed_le (continuous_apply _).abs continuous_const).inter
        (isClosed_le (continuous_rad.comp continuous_sp) continuous_const)
    · rintro z ⟨ht, hz⟩
      rw [Metric.mem_closedBall, dist_zero_right, ← tx_sp z, norm_tx, Real.norm_eq_abs, max_le_iff]
      exact ⟨ht.trans (by norm_num [L]), (norm_le_rad _).trans hz⟩
  · exact fun _ hz => (G.chart_cd hi (hz.1.trans hd)).continuousAt.continuousWithinAt

lemma exterior_open (b) : IsOpen (W.exterior b) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨S, hs, he⟩ := G.locally_finite x 0.11 (Real.log 2 - 0.11)
  have hn : ∀ᶠ y in 𝓝 x, ∀ i ∈ S, W.has i → b = i.origin → y ∉ W.hole i := by
    refine hs.eventually_all.mpr fun i _ => ?_
    rw [eventually_imp_distrib_left]
    intro hi
    rw [eventually_imp_distrib_left]
    exact fun e => (G.hole_compact hi).isClosed.isOpen_compl.mem_nhds (hx.2 i hi e)
  filter_upwards [he, hn, isOpen_field.mem_nhds hx.1] with y h hy hf
  refine ⟨hf, fun i hi he ht => ?_⟩
  exact hy i (h i hi (Ioo_subset_Icc_self (G.tile_slot hi (G.hole_tile hi ht)))) hi he ht

/-! #### Segments -/

def side (s : Half) (u : ℝ) : Set ℝ :=
  match s with
  | .out => Ioi u
  | .back => Iio u

def Segment (S : Set ℝ) := IsOpen S ∧ S.OrdConnected

omit G in
lemma side_segment (s u) : Segment (side s u) := by
  cases s
  · exact ⟨isOpen_Ioi, ordConnected_Ioi⟩
  · exact ⟨isOpen_Iio, ordConnected_Iio⟩

omit G in
lemma Segment.inter {S T} (hs : Segment S) (ht : Segment T) : Segment (S ∩ T) :=
  ⟨hs.1.inter ht.1, hs.2.inter ht.2⟩

omit G in
lemma passage_segment (b i l s) : Segment (W.passage b i l s) := by
  have h : Segment (Ioi (W.start b i l)) := ⟨isOpen_Ioi, ordConnected_Ioi⟩
  rcases (W.passage b i l s).eq_empty_or_nonempty with e | ⟨t₀, hp, he⟩
  · rw [e]; exact ⟨isOpen_empty, ordConnected_empty⟩
  by_cases hb : b = i.origin
  swap
  · have f t := (W.leg_back i b l t).mpr (fun h => hb h.1)
    have e : W.passage b i l s = Ioi (W.start b i l) :=
      ext fun t => ⟨fun ht => ht.1.after,
        fun ht => ⟨⟨hp.has, hp.small, ht, fun h => (hb h).elim⟩,
          (f t).trans ((f t₀).symm.trans he)⟩⟩
    exact e.symm ▸ h
  have e : W.passage b i l s = Ioi (W.start b i l) ∩ side s (W.clock i l.1) := by
    ext t
    constructor
    · rintro ⟨ht, hs⟩
      refine ⟨ht.after, ?_⟩
      cases s
      · exact ((W.leg_out ..).mp hs).2
      · exact lt_of_le_of_ne (le_of_not_gt (fun h => (W.leg_back ..).mp hs ⟨hb, h⟩)) (ht.off hb)
    · rintro ⟨ht, hs⟩
      cases s
      · change _ < t at hs
        exact ⟨⟨hp.has, hp.small, ht, fun _ => hs.ne'⟩, (W.leg_out ..).mpr ⟨hb, hs⟩⟩
      · change t < _ at hs
        exact ⟨⟨hp.has, hp.small, ht, fun _ => hs.ne⟩, (W.leg_back ..).mpr (fun h => hs.not_gt h.2)⟩
  rw [e]
  exact h.inter (side_segment ..)

lemma stretch_segment (b i l s) : Segment (W.stretch b i l s) := by
  by_cases hb : b = i.origin
  swap
  · have e : W.stretch b i l s = W.passage b i l s :=
      ext fun _ => ⟨fun ht => ht.1, fun ht => ⟨ht, G.away_exterior ht.1.on hb⟩⟩
    rw [e]
    exact passage_segment ..
  subst b
  have e : W.stretch i.origin i l s = W.passage i.origin i l s ∩ side s (W.cut i s) := by
    refine ext fun t => and_congr_right fun ht => ?_
    rw [G.cut_iff ht.1.on, W.place_time, ht.2]
    cases s <;> simp [Half.sign, side]
  rw [e]
  exact (passage_segment ..).inter (side_segment ..)

/-! #### Finite age -/

omit G in
lemma age_shift (i : UnitID) (d t) : (i.shift d).age (t + shift d) = i.age t := by
  simp [UnitID.age, shift_add]

variable (r : ∀ z : ℤ, W.Repeat (z * W.ticks))
include r

lemma age_lower : ∃ c, ∀ i, W.has i → ∀ b l, l ∈ W.labels i → c ≤ i.age (W.start b i l) := by
  have hk : IsCompact (⋃ i ∈ {i | W.has i ∧ i.Home W.ticks},
      ⋃ b, (i.age ∘ W.start b i) '' {l | W.size i l ≤ 16}) :=
    G.finite.isCompact_biUnion fun _ hi => isCompact_iUnion fun b =>
      (G.compact_labels hi.1 16).image_of_continuousOn
        ((G.cont_start hi.1 b le_rfl).sub continuousOn_const)
  obtain ⟨c, hc⟩ := hk.bddBelow
  refine ⟨c, ?_⟩
  intro i hi b l hl
  obtain ⟨hj, hh⟩ := G.has_home hi
  rw [← i.shift_reduce W.ticks] at hl ⊢
  rw [(r _).labels hj] at hl
  rw [(r _).start hj (size_le hl), age_shift]
  exact hc (mem_iUnion₂.mpr ⟨_, ⟨hj, hh⟩, mem_iUnion.mpr ⟨b, l, size_le hl, rfl⟩⟩)

lemma finite_age (x : V 4) (C : ℝ) :
    ∃ S : Set UnitID, S.Finite ∧ ∀ᶠ y in 𝓝 x, ∀ b i l, W.On b i l y → i.age (y 0) ≤ C → i ∈ S := by
  obtain ⟨c, hc⟩ := G.age_lower r
  obtain ⟨S, hs, h⟩ := G.locally_finite x c C
  refine ⟨S, hs, h.mono fun _ hy _ _ _ hon ha => hy _ hon.has ⟨?_, ha⟩⟩
  exact (hc _ hon.has _ _ hon.small).trans (sub_le_sub_right hon.after.le _)

lemma off_exterior {f : UnitID → ℝ} (hf : ∃ C, ∀ i, W.has i → f i ≤ C)
    (hx : x ∈ W.exterior b) (hq : q < 16)
    (hn : ∀ i l, W.size i l ≤ q → i.age (x 0) ≤ f i → ¬ W.On b i l x) :
    ∀ᶠ y in 𝓝 x, ∀ i l, W.size i l ≤ q → i.age (y 0) ≤ f i → ¬ W.On b i l y := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨S, hs, h⟩ := G.finite_age r x C
  have he : ∀ᶠ y in 𝓝 x, ∀ i ∈ S, W.has i →
      ∀ l, W.size i l ≤ q → i.age (y 0) ≤ f i → ¬ W.On b i l y := by
    refine hs.eventually_all.mpr fun i _ => ?_
    rw [eventually_imp_distrib_left]
    intro hi
    refine G.off_through hi hx.1 hq ?_ (hn i)
    rintro hb l hl rfl
    exact hx.2 i hi hb (G.vertex_hole hi (hl.trans_lt hq))
  filter_upwards [h, he] with y hy he i l hl ha hon
  exact he i (hy _ _ _ hon (ha.trans (hC i hon.has))) hon.has l hl ha hon

theorem good : W.Good where
  toPatches := G
  repeat_echo := r
  exterior_open := G.exterior_open
  passage_open _ _ _ _ := (passage_segment ..).1
  passage_interval _ _ _ _ := (passage_segment ..).2
  stretch_open _ _ _ _ := (G.stretch_segment ..).1
  stretch_interval _ _ _ _ := (G.stretch_segment ..).2
  range_compact := G.range_compact
  off hi _ _ hx := G.off hi hx
  off_exterior := G.off_exterior r
  finite_age := G.finite_age r
  age_lower := G.age_lower r

end Patches

end

/-! ## Part 2: Symmetries -/

section
open Cyl (shift)

variable {A B W : Way} {i j : UnitID} {b : Bool} {l : Label} {x y : V 4} {t : ℝ}

/-! ### Tools for comparing data -/

lemma pass_iff : W.Pass b i l t ↔ W.has i ∧ l ∈ W.labels i ∧ W.start b i l < t ∧
    (b = i.origin → t ≠ W.clock i l.1) :=
  ⟨fun h => ⟨h.has, h.small, h.after, h.off⟩, fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩⟩

lemma on_iff : W.On b i l x ↔ W.Pass b i l (x 0) ∧ W.place b i l (x 0) = x :=
  ⟨fun h => ⟨h.toPass, h.eq⟩, fun ⟨a, b⟩ => ⟨a, b⟩⟩

lemma Optics.k_on (G : W.Optics) (hx : W.On b i l x) :
    W.k b x = orientation b i • Bichar.wav (W.met b x) (W.sky b i l (x 0)).2 := by
  rw [G.k_sky hx, Sky.cov, hx.sky_eq]

lemma Optics.flux_on (G : W.Optics) (hx : W.On b i l x) :
    W.flux b x = Real.exp (2 * (W.clock i l.1 - x 0)) /
      (Real.sqrt |(W.met b x).det| * |(-((W.met b x)⁻¹ *ᵥ W.k b x)) 0| *
        |(jacmat (W.map b i) (l.pack (x 0))).det|) := by
  rw [flux, G.index_eq hx, G.proper_eq hx, G.inv_eq hx]
  rfl

lemma Optics.emission_agree (F : A.Optics) (G : B.Optics) (Z)
    (hon : ∀ l, A.On i.origin i l x ↔ B.On j.origin j l y)
    (h : ∀ l, A.On i.origin i l x →
      (A.clock i l.1 < x 0 ↔ B.clock j l.1 < y 0) ∧
      A.flux i.origin x = B.flux j.origin y ∧
      A.met i.origin x = B.met j.origin y ∧
      A.k i.origin x = B.k j.origin y) :
    A.emission i Z x = B.emission j Z y := by
  by_cases e : ∃ l, A.On i.origin i l x ∧ A.clock i l.1 < x 0
  · obtain ⟨l, hx, hout⟩ := e
    obtain ⟨hc, hf, hm, hk⟩ := h l hx
    rw [F.emission_on hx hout, G.emission_on ((hon _).mp hx) (hc.mp hout),
      hf, hk, base, hm]; rfl
  · have ha : ∀ l, A.On i.origin i l x → ¬ A.clock i l.1 < x 0 :=
      fun l hx ho => e ⟨l, hx, ho⟩
    rw [emission_off ha, emission_off]
    intro l hy
    have hx := (hon l).mpr hy
    exact fun ho => ha l hx ((h l hx).1.mpr ho)

lemma sleeve_ring : sleeve ⊆ Flight.ringSet :=
  Icc_subset_Icc (by norm_num [Flight.enter, Flight.invR, Flight.radius])
    (by norm_num [Flight.radius])

lemma sleeve_kick' : (0.137 : ℝ) ∈ sleeve := sleeve_mem (by norm_num) (by norm_num)

lemma Rays.ok₁₆ (G : W.Rays) (hi : W.has i) (hl : W.size i l ≤ 16) :
    Flight.OK W.g i.origin (W.spot i l) :=
  G.ok hi (hl.trans (by norm_num))

lemma Rays.lane_profile [Flight.API] (G : W.Rays) (hi : W.has i) (hl : W.size i l ≤ 16) :
    Flight.Profile W.g i.origin (W.spot i l) :=
  G.course.laws.profile (G.ok₁₆ hi hl)

lemma Rays.lane_start [Flight.API] (G : W.Rays) (hi : W.has i) (hl : W.size i l ≤ 16) (b) :
    W.reach b i l Flight.radius ≤ W.start b i l :=
  ((G.lane_profile hi hl).crosses b (sleeve_ring sleeve_top)).ge

/-! ### Echo -/

lemma shift_surjective (d : ℤ) : Function.Surjective (fun i : UnitID => i.shift d) :=
  fun i => ⟨i.shift (-d), by dsimp only; rw [← i.shift_add, neg_add_cancel, i.shift_zero]⟩

structure Rattle (W : Way) (d : ℤ) : Prop extends W.Tock d where
  law : Flight.EchoLaw W.g (shift d)
  optics : W.Optics

namespace Rattle

variable {d : ℤ} (h : Rattle W d)
include h

lemma reach (hi : W.has i) (hl : W.size i l ≤ 16) {r} (hr : r ∈ sleeve) (b) :
    W.reach b (i.shift d) l r = W.reach b i l r + shift d := by
  rw [Way.reach, h.spot hi]
  exact h.law.cross (h.optics.ok₁₆ hi hl) b r (sleeve_ring hr)

lemma start (hi : W.has i) (hl : W.size i l ≤ 16) (b) :
    W.start b (i.shift d) l = W.start b i l + shift d := h.reach hi hl sleeve_top b

lemma kick (hi : W.has i) (b) :
    W.kick b (i.shift d) = W.kick b i + shift d :=
  h.reach hi (size_le (W.zero_label i)) sleeve_kick' b

lemma pass : W.Pass b (i.shift d) l (t + shift d) ↔ W.Pass b i l t := by
  rw [pass_iff, pass_iff, h.has]
  refine and_congr_right fun hi => ?_
  rw [h.labels hi, h.clock hi, UnitID.shift_origin, Ne, add_left_inj]
  refine and_congr_right fun hl => ?_
  rw [h.start hi (size_le hl), add_lt_add_iff_right]

lemma exterior : x + tx (shift d) 0 ∈ W.exterior b ↔ x ∈ W.exterior b := by
  unfold Way.exterior field
  simp only [mem_ofPred_eq, sp_add, sp_tx, add_zero]
  refine and_congr_right fun _ => ?_
  rw [(shift_surjective d).forall]
  refine forall_congr' fun i => ?_
  rw [h.has, UnitID.shift_origin]
  exact forall_congr' fun hi => forall_congr' fun _ => (h.hole hi x).not

variable [Flight.API]

lemma sky (hi : W.has i) (hl : W.size i l ≤ 16) (ht : W.start b i l ≤ t) :
    W.sky b (i.shift d) l (t + shift d) = (W.sky b i l t).shift (shift d) := by
  rw [Way.sky, h.spot hi]
  exact h.law.sky (h.optics.ok₁₆ hi hl) b t ((h.optics.lane_start hi hl b).trans ht)

lemma place (hi : W.has i) (hl : W.size i l ≤ 16) (ht : W.start b i l ≤ t) :
    W.place b (i.shift d) l (t + shift d) = W.place b i l t + tx (shift d) 0 := by
  rw [← W.sky_place, ← W.sky_place, h.sky hi hl ht]; rfl

lemma on : W.On b (i.shift d) l (x + tx (shift d) 0) ↔ W.On b i l x := by
  rw [on_iff, on_iff, Pi.add_apply, tx_zero, h.pass]
  refine and_congr_right fun hp => ?_
  rw [h.place hp.has (size_le hp.small) hp.after.le, add_left_inj]

lemma lanes : x + tx (shift d) 0 ∈ W.lanes b ↔ x ∈ W.lanes b := by
  simp only [Way.lanes, mem_ofPred_eq]
  rw [(shift_surjective d).exists]
  exact exists_congr fun _ => exists_congr fun _ => h.on

lemma phase (hx : x ∈ W.lanes b) : W.phase b (x + tx (shift d) 0) = W.phase b x := by
  obtain ⟨i, l, hx⟩ := hx
  rw [h.optics.phase_eq hx, h.optics.phase_eq (h.on.mpr hx), h.ζ hx.has]

lemma k (hx : x ∈ W.lanes b) : W.k b (x + tx (shift d) 0) = W.k b x := by
  obtain ⟨i, l, hx⟩ := hx
  rw [h.optics.k_on hx, h.optics.k_on (h.on.mpr hx), h.met,
    Pi.add_apply, tx_zero, h.sky hx.has (size_le hx.small) hx.after.le]
  rfl

lemma jacobian (hx : W.On b i l x) :
    jacmat (W.map b (i.shift d)) (l.pack (x 0 + shift d)) =
      jacmat (W.map b i) (l.pack (x 0)) := by
  let a : V 4 := tx (shift d) 0
  have hpack : l.pack (x 0 + shift d) = l.pack (x 0) + a := by
    simp [a, Label.pack, ← tx_add]
  have he : (fun z => W.map b (i.shift d) (z + a)) =ᶠ[𝓝 (l.pack (x 0))]
      (fun z => W.map b i z + a) := by
    filter_upwards [h.optics.near_pass hx] with z hp
    have hl : Label.unpack (z + a) = Label.unpack z := by simp [Label.unpack, sp_add, a]
    rw [map, hl]
    exact h.place hp.has (size_le hp.small) hp.after.le
  refine Matrix.ext_iff_mulVec.mpr fun v => ?_
  rw [jacmat_mulVec, jacmat_mulVec, hpack, ← fderiv_comp_add_right, he.fderiv_eq,
    fderiv_add_const]

lemma flux (hx : x ∈ W.lanes b) : W.flux b (x + tx (shift d) 0) = W.flux b x := by
  obtain ⟨i, l, hx⟩ := hx
  rw [h.optics.flux_on hx, h.optics.flux_on (h.on.mpr hx), Pi.add_apply, tx_zero,
    h.met, h.k hx.lanes, h.jacobian hx, h.clock hx.has, add_sub_add_right_eq_sub]

lemma emission (hi : W.has i) (Z x) :
    W.emission (i.shift d) Z (x + tx (shift d) 0) = W.emission i Z x := by
  refine (h.optics.emission_agree h.optics Z (fun _ => h.on.symm) ?_).symm
  intro l hx
  refine ⟨?_, (h.flux hx.lanes).symm, (h.met ..).symm, (h.k hx.lanes).symm⟩
  simp [h.clock hi]

lemma zoomFlux (hi : W.has i) : W.zoomFlux (i.shift d) = W.zoomFlux i := by
  classical
  funext X
  dsimp only [Way.zoomFlux]
  refine if_ctx_congr ?_ ?_ (fun _ => rfl)
  · simp only [UnitID.shift_origin, h.blow hi, h.diamond hi, h.on]
  · rintro ⟨-, l, hx⟩
    rw [UnitID.shift_origin, h.blow hi, h.ζ hi, h.flux hx.lanes]

lemma inlet (hi : W.has i) : W.inlet (i.shift d) = W.inlet i := by
  funext p
  rw [Way.inlet, h.zoomBase hi, h.zoomG hi, h.zoomModel hi, h.w hi, h.zoomFlux hi]
  rfl

lemma repeats : W.Repeat d where
  has := h.has
  met := h.met
  event := h.event
  time := h.time
  w := h.w
  ζ := h.ζ
  size := h.size
  labels := h.labels
  zoomLabel := h.zoomLabel
  relabel := h.relabel
  basis := h.basis
  span := h.span
  center := h.center
  clock := h.clock
  blow := h.blow
  zoom := h.zoom
  turn := h.turn
  chart := h.chart
  loc := h.loc
  diamond := h.diamond
  hole := h.hole
  seam := h.seam
  inlet := h.inlet
  kick := h.kick
  pass := h.pass
  on := h.on
  out hi := h.out hi
  lanes := h.lanes
  exterior := h.exterior
  phase := h.phase
  k := h.k
  flux := h.flux
  emission := h.emission
  reach hi _ _ hl hr := h.reach hi hl hr
  start hi _ hl := h.start hi hl
  sky hi _ _ _ hl := h.sky hi hl
  place hi _ _ _ hl := h.place hi hl
  index hx := h.optics.index_eq (h.on.mpr (h.optics.on_lane hx))
  label hx := h.optics.label_eq (h.on.mpr (h.optics.on_lane hx))

end Rattle

theorem Patches.finish [Flight.API] [Node.Theory] (G : W.Patches) : W.Good :=
  G.good fun z =>
    Rattle.repeats ⟨G.tock z (fun b x => G.met_shift b x z), G.course.laws.echo z, G.toOptics⟩

/-! ### Near the vertex -/

/-- Also valid on the aperture rim. -/
lemma Sound.label_bounds (G : W.Sound) (hi : W.has i) (hl : W.size i l ≤ 16) :
    |l.1| ≤ W.ζ i * 0.5 ∧ rad l.2 < 1 := by
  unfold size at hl
  have hs : Real.sqrt 16 = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  constructor
  · have h := Real.sqrt_le_sqrt ((le_add_of_nonneg_right (sq_nonneg _)).trans hl)
    rw [Real.sqrt_sq_eq_abs, hs, abs_div, abs_div, abs_of_pos tw_pos, abs_of_pos (G.ζ_pos hi),
      div_le_iff₀ tw_pos, div_le_iff₀' (G.ζ_pos hi)] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by norm_num [tw, L]) (G.ζ_pos hi).le)
  · have h := Real.sqrt_le_sqrt ((le_add_of_nonneg_left (sq_nonneg _)).trans hl)
    rw [Real.sqrt_sq (div_nonneg (rad_nonneg _) (G.w_pos hi).le), hs,
      div_le_iff₀ (G.w_pos hi)] at h
    exact h.trans_lt ((mul_lt_mul_of_pos_left (G.w_small hi) (by norm_num)).trans
      (by norm_num [tw, L]))

lemma Foot.half_window (G : W.Foot) (hi : W.has i) (ht : |t| ≤ W.ζ i * 0.5) :
    (W.node i).Axis (W.met i.origin) t ∧ W.center i t ∈ W.tile i := by
  let s := t / W.ζ i
  have e : W.ζ i * s = t := mul_div_cancel₀ _ (G.ζ_pos hi).ne'
  have hs : |s| ≤ 0.5 := by
    rwa [abs_div, abs_of_pos (G.ζ_pos hi), div_le_iff₀' (G.ζ_pos hi)]
  rw [← e, ← W.chart_center]
  refine ⟨G.axis hi (hs.trans (by norm_num)), ?_⟩
  have hn : ‖(tx s 0 : V 4)‖ ≤ 0.5 := by
    rw [norm_tx, Real.norm_eq_abs, norm_zero]; exact max_le hs (by norm_num)
  exact (G.chart_bound hi (hn.trans (by norm_num))).trans (by linarith only [hn])

/-! ### Finite-age matching -/

structure Tack (A B : Way) (i : UnitID) (H : ℝ) : Prop extends A.Stitch B i H where
  src : A.Patches
  dst : B.Patches
  covers : A.Covers i H

namespace Tack

variable {H : ℝ} (h : Tack A B i H)
include h

lemma event : A.event i = B.event i := by rw [Way.event, h.node]; rfl
lemma time : A.time i = B.time i := congrArg (· 0) h.event
lemma ζ : A.ζ i = B.ζ i := by rw [Way.ζ, h.width]; rfl

lemma met (hx : putAt b x ∈ A.range i H) : A.met b x = B.met b x := by
  rw [Way.met, gout, Cyl.met, (h.germ _ hx).self_of_nhds]; rfl

lemma event_met : A.met i.origin (A.event i) = B.met i.origin (B.event i) := by
  rw [← h.event]
  apply h.met (tile_range ?_ _)
  show ‖A.zoom i (A.event i)‖ ≤ 1
  simp

lemma basis : A.basis i = B.basis i := by rw [Way.basis, h.event_met]; rfl
lemma span : A.span i = B.span i := by rw [Way.span, h.ζ, h.basis]; rfl

lemma blow : A.blow i = B.blow i := by
  funext; rw [Way.blow, h.event, h.ζ, h.basis]; rfl

lemma zoom : A.zoom i = B.zoom i := by
  funext; rw [Way.zoom, h.event, h.ζ, h.basis]; rfl

lemma tile : A.tile i = B.tile i := by rw [Way.tile, h.zoom]; rfl

/-! #### The node charts

The first center solves the second center's ODE, since it stays in the tile.
We get exact agreement on a time window sufficient to capture all vertices and
the diamond.
-/

lemma met_center (ht : |t| ≤ A.ζ i * 0.5) :
    A.met i.origin (A.center i t) = B.met i.origin (A.center i t) :=
  h.met (tile_range (h.src.half_window h.has ht).2 _)

lemma center (ht : |t| ≤ A.ζ i * 0.5) :
    A.center i t = B.center i t := by
  have hs : (Node.drift (B.met i.origin)).Sol (A.center i)
      (Icc (-(A.ζ i * 0.5)) (A.ζ i * 0.5)) := by
    intro u hu
    have he := h.met_center (abs_le.mpr hu)
    have a := (h.src.half_window h.has (abs_le.mpr hu)).1
    constructor
    · have hm : Sliced (B.met i.origin (A.center i u)) := he ▸ a.sliced
      exact ((((h.dst.met_cd _).of_le (show (1 : ℕ∞ω) ≤ ∞ by decide)).comp
        contDiff_snd).contDiffAt.sliceNormal hm)
    · change HasDerivWithinAt _ (sliceNormal (B.met i.origin (A.center i u))) _ _
      rw [← he]
      exact a.center_velocity.hasDerivWithinAt
  have hg : (Node.drift (B.met i.origin)).Good := odeC_good _
  have hz : |(0 : ℝ)| ≤ A.ζ i * 0.5 := by rw [abs_zero]; exact (abs_nonneg t).trans ht
  have hsol := hg.eq_of_sol isPreconnected_Icc hs (abs_le.mp hz) (abs_le.mp ht)
  rw [A.center_zero, h.event] at hsol
  exact hsol.symm

lemma rot : (A.node i).rot (A.met i.origin) = (B.node i).rot (B.met i.origin) := by
  have he : A.met i.origin (A.node i).event = B.met i.origin (B.node i).event := h.event_met
  simp only [Node.rot, Node.reference, Node.pole, he]
  rw [h.node]

lemma mat (ht : |t| ≤ A.ζ i * 0.5) :
    (A.node i).mat (A.met i.origin) t = (B.node i).mat (B.met i.origin) t := by
  rw [Node.mat, h.rot]
  change Node.base (A.met i.origin (A.center i t)) * _ = _
  rw [h.met_center ht, h.center ht]; rfl

lemma chart (z : V 4) (hz : |z 0| ≤ 0.5) : A.chart i z = B.chart i z := by
  have ht : |(A.ζ i • z) 0| ≤ A.ζ i * 0.5 := by
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (h.src.ζ_pos h.has)]
    exact mul_le_mul_of_nonneg_left hz (h.src.ζ_pos h.has).le
  rw [Way.chart, Node.place, h.mat ht]
  change A.center i _ + _ = _
  rw [h.center ht, h.ζ]; rfl

lemma loc (x : V 4) (hx : |A.zoomTime i (x 0)| ≤ 0.4) : A.loc i x = B.loc i x := by
  have hx' : |A.zoomTime i (x 0)| ≤ 1.2 := hx.trans (by norm_num)
  have ht : |A.loc i x 0| ≤ 0.5 := by
    have he := abs_sub_abs_le_abs_sub (A.loc i x 0) (A.zoomTime i (x 0))
    linarith only [he, hx, h.src.loc_time_err h.has hx']
  have e := h.dst.loc_chart h.has' (ht.trans (by norm_num))
  rw [← h.chart _ ht, h.src.chart_loc h.has hx'] at e
  exact e.symm

lemma turn : A.turn i = B.turn i := by
  have he : A.zoom i ∘ A.chart i =ᶠ[𝓝 0] B.zoom i ∘ B.chart i := by
    have hm : ∀ᶠ z : V 4 in 𝓝 0, |z 0| < 0.5 :=
      ((continuous_apply 0).abs.tendsto 0).eventually (gt_mem_nhds (by norm_num))
    filter_upwards [hm] with z hz
    rw [Function.comp_apply, h.chart _ hz.le, h.zoom]
    rfl
  exact he.jacmat_eq

lemma diamond {T} (ht : T ≤ maxT) : A.diamond i T = B.diamond i T :=
  image_congr fun _ hz =>
    h.chart _ (((dia_time hz).le.trans ht).trans (by norm_num [maxT, L]))

lemma hole : A.hole i = B.hole i :=
  image_congr fun _ hz => h.chart _ (hz.1.trans (by norm_num [L]))

lemma seam : A.seam i = B.seam i := by
  funext s
  have he : |s.sign * (2 * L)| ≤ 0.5 := by rw [abs_mul, s.abs_sign]; norm_num [L]
  have e := congrArg (· 0) (h.chart (tx (s.sign * (2 * L)) 0) he)
  simpa only [A.chart_time, B.chart_time, tx_zero, Way.seam] using e

lemma clock (hl : l ∈ A.labels i) : A.clock i l.1 = B.clock i l.1 :=
  congrArg (· 0) (h.center (h.src.label_bounds h.has (size_le hl)).1)

lemma spot (hl : A.size i l ≤ 16) : A.spot i l = B.spot i l := by
  have ht := (h.src.label_bounds h.has hl).1
  apply Prod.ext (h.center ht)
  change (A.node i).momentum _ _ _ = _
  rw [Node.momentum, h.mat ht]; rfl

lemma size : A.size i = B.size i := by
  funext; rw [Way.size, h.width, h.ζ]; rfl

lemma labels : A.labels i = B.labels i := by rw [Way.labels, h.size]; rfl

lemma out (hl : l ∈ A.labels i) : A.Out b i l t ↔ B.Out b i l t := by
  rw [Out, h.clock hl]; rfl

lemma zoomG : A.zoomG i = B.zoomG i := by
  funext X
  rw [Way.zoomG, Way.zoomG]
  split
  · rename_i hx
    rw [h.met (tile_range ((h.src.blow_mem_tile_iff h.has X).mpr hx) _), h.basis, h.blow]
  · rfl

lemma zoomBase : A.zoomBase i = B.zoomBase i := by
  funext; rw [Way.zoomBase, h.zoomG]; rfl

lemma zoomModel : A.zoomModel i = B.zoomModel i := by
  rw [Way.zoomModel, h.zoomG, Way.zoomNode, h.event_met, h.node]; rfl

/-! #### Through the ray

Use through-ray agreement with outer radius 0.138. Through age H both
branches together are determined by the metric germs on their ranges.
-/

lemma tile_age (hx : x ∈ A.tile i) : i.age (x 0) ≤ H := by
  have hu := (h.src.tile_slot h.has hx).2
  exact (hu.le.trans ((sub_le_self _ (by norm_num)).trans
    ((Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num : (2 : ℝ) - 1 ≤ 1)))).trans
      h.covers.one_le

variable [Flight.API]

lemma ray (hl : A.size i l ≤ 16) (b) :
    (∀ r ∈ Icc Flight.enter 0.138, A.reach b i l r = B.reach b i l r) ∧
    (∀ t, A.start b i l ≤ t → i.age t ≤ H → A.sky b i l t = B.sky b i l t) := by
  have pa := h.src.lane_profile h.has hl
  have pb := h.dst.lane_profile h.has' (show B.size i l ≤ 16 from h.size ▸ hl)
  rw [← h.spot hl] at pb
  have hr : (0.138 : ℝ) ∈ Icc 0.125 Flight.radius := by constructor <;> norm_num [Flight.radius]
  have ht : (A.spot i l).t ≤ H + shift i.slot :=
    sub_le_iff_le_add.mp (h.tile_age
      (h.src.half_window h.has (h.src.label_bounds h.has hl).1).2)
  have hc : A.reach (!i.origin) i l Flight.enter ≤ H + shift i.slot :=
    sub_le_iff_le_add.mp (h.covers.reached _ l hl).le
  have he : ∀ d, ∀ t ∈ Icc (A.start d i l) (H + shift i.slot),
      A.g =ᶠ[𝓝 (putAt d (A.sky d i l t).1)] B.g := by
    rintro d t ⟨hs, ha⟩
    rw [A.sky_place]
    exact h.germ _ (.inr ⟨d, l, t, hl, hs, sub_le_iff_le_add.mpr ha, rfl⟩)
  obtain ⟨hx, hy⟩ := pa.agree pb hr ht hc he b
  unfold Way.reach Way.sky
  rw [← h.spot hl]
  exact ⟨hx, fun t hs ha => hy t ⟨hs, sub_le_iff_le_add.mp ha⟩⟩

lemma reach (hl : A.size i l ≤ 16) (b) (r) (hr : r ∈ sleeve) :
    A.reach b i l r = B.reach b i l r :=
  (h.ray hl b).1 r ⟨(sleeve_ring hr).1, hr.2⟩

lemma start (hl : A.size i l ≤ 16) (b) : A.start b i l = B.start b i l :=
  h.reach hl b _ sleeve_top

lemma kick (b) : A.kick b i = B.kick b i :=
  h.reach (size_le (A.zero_label i)) b _ sleeve_kick'

lemma sky (hl : A.size i l ≤ 16) (ht : A.start b i l ≤ t) (ha : i.age t ≤ H) :
    A.sky b i l t = B.sky b i l t :=
  (h.ray hl b).2 t ht ha

lemma place (hl : A.size i l ≤ 16) (ht : A.start b i l ≤ t) (ha : i.age t ≤ H) :
    A.place b i l t = B.place b i l t := by
  rw [Way.place, h.sky hl ht ha]; rfl

lemma pass : A.Pass b i l t ↔ B.Pass b i l t := by
  rw [pass_iff, pass_iff, and_iff_right h.has, and_iff_right h.has', ← h.labels]
  refine and_congr_right fun hl => ?_
  rw [h.start (size_le hl), h.clock hl]

lemma on (ha : i.age (x 0) ≤ H) : A.On b i l x ↔ B.On b i l x := by
  rw [on_iff, on_iff, ← h.pass]
  refine and_congr_right fun hp => ?_
  rw [h.place (size_le hp.small) hp.after.le ha]

lemma range : A.range i H = B.range i H := by
  ext x
  simp only [Way.range, h.tile, mem_union, mem_ofPred_eq, ← h.size]
  refine or_congr Iff.rfl (exists_congr fun b => exists_congr fun l => exists_congr fun t =>
    and_congr_right fun hl => ?_)
  rw [← h.start hl]
  refine and_congr_right fun hs => and_congr_right fun ha => ?_
  rw [h.place hl hs ha]

lemma covers' : B.Covers i H where
  one_le := h.covers.one_le
  sleeve_age b l hl r hr := by
    rw [← h.size] at hl
    rw [← h.reach hl b r hr]
    exact h.covers.sleeve_age b l hl r hr
  reached b l hl := by
    rw [← h.size] at hl
    rw [← (h.ray hl b).1 _ ⟨le_rfl, (sleeve_ring sleeve_top).1⟩]
    exact h.covers.reached b l hl

lemma reverse : Tack B A i H where
  has := h.has'
  has' := h.has
  node := h.node.symm
  width := h.width.symm
  germ _ hx := (h.germ _ (h.range.symm ▸ hx)).symm
  src := h.dst
  dst := h.src
  covers := h.covers'

/-! #### Optics -/

lemma label (hx : A.On b i l x) (ha : i.age (x 0) ≤ H) :
    A.label b x = B.label b x := by
  rw [h.src.label_eq hx, h.dst.label_eq ((h.on ha).mp hx)]

lemma phase (hx : A.On b i l x) (ha : i.age (x 0) ≤ H) :
    A.phase b x = B.phase b x := by
  rw [h.src.phase_eq hx, h.dst.phase_eq ((h.on ha).mp hx), h.ζ]

lemma k (hx : A.On b i l x) (ha : i.age (x 0) ≤ H) :
    A.k b x = B.k b x := by
  rw [h.src.k_on hx, h.dst.k_on ((h.on ha).mp hx),
    h.met (hx.in_range ha), h.sky (size_le hx.small) hx.after.le ha]

lemma exterior (hx : A.On b i l x) (ha : i.age (x 0) ≤ H) :
    x ∈ A.exterior b ↔ x ∈ B.exterior b := by
  have hy := (h.on ha).mp hx
  by_cases hb : b = i.origin
  · subst b
    rw [h.src.home_exterior hx, h.dst.home_exterior hy, h.hole]
  · exact iff_of_true (h.src.away_exterior hx hb) (h.dst.away_exterior hy hb)

lemma flux_interior (hx : A.On b i l x) (ha : i.age (x 0) < H) :
    A.flux b x = B.flux b x := by
  have hc : Continuous (fun y : V 4 => i.age (y 0)) :=
    (continuous_apply 0).sub continuous_const
  have he : A.map b i =ᶠ[𝓝 (l.pack (x 0))] B.map b i := by
    filter_upwards [h.src.near_pass hx,
      (hc.tendsto (l.pack (x 0))).eventually (gt_mem_nhds ha)] with y hp hy
    exact h.place (size_le hp.small) hp.after.le hy.le
  rw [h.src.flux_on hx, h.dst.flux_on ((h.on ha.le).mp hx),
    h.clock hx.small, h.met (hx.in_range ha.le), h.k hx ha.le, he.jacmat_eq]

lemma flux (hx : A.On b i l x) (ha : i.age (x 0) ≤ H) : A.flux b x = B.flux b x := by
  -- Also at the endpoint, by continuity.
  have hy := (h.on ha).mp hx
  have ht : Tendsto (A.place b i l) (𝓝[<] x 0) (𝓝 x) := by
    have hc := (h.src.deriv_place hx).continuousAt.tendsto
    rw [hx.eq] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  apply tendsto_nhds_unique_of_eventuallyEq
    ((h.src.flux_cd hx.lanes).continuousAt.tendsto.comp ht)
    ((h.dst.flux_cd hy.lanes).continuousAt.tendsto.comp ht)
  filter_upwards [ht.eventually (h.src.near_on hx), self_mem_nhdsWithin] with u hu hlt
  exact h.flux_interior hu.1 ((sub_lt_sub_right hlt _).trans_le ha)

lemma emission (Z x) (ha : i.age (x 0) ≤ H) :
    A.emission i Z x = B.emission i Z x :=
  h.src.emission_agree h.dst.toOptics Z (fun _ => h.on ha) fun _ hx =>
    ⟨by rw [h.clock hx.small], h.flux hx ha, h.met (hx.in_range ha), h.k hx ha⟩

lemma zoomFlux : A.zoomFlux i = B.zoomFlux i := by
  classical
  funext X
  symm
  dsimp only [Way.zoomFlux]
  refine if_ctx_congr ?_ ?_ (fun _ => rfl)
  · rw [← h.blow, ← h.diamond le_rfl]
    exact and_congr_right fun hx => exists_congr fun _ =>
      (h.on (h.tile_age (h.src.diamond_tile h.has le_rfl hx))).symm
  · rintro ⟨hx, l, hon⟩
    have ha := h.tile_age (h.src.diamond_tile h.has le_rfl hx)
    rw [← h.blow, h.ζ, h.flux hon ha]

lemma inlet : A.inlet i = B.inlet i := by
  funext p
  rw [Way.inlet, h.zoomBase, h.zoomG, h.zoomModel, h.width, h.zoomFlux]; rfl

lemma patch : A.Patch B i H where
  toStitch := h.toStitch
  range := h.range
  ζ := h.ζ
  time := h.time
  event := h.event
  basis := h.basis
  span := h.span
  blow := h.blow
  zoom := h.zoom
  tile := h.tile
  chart := h.chart
  loc := h.loc
  diamond := h.diamond
  hole := h.hole
  seam := h.seam
  turn := h.turn
  inlet := h.inlet
  covers := h.covers
  size := h.size
  labels := h.labels
  clock := h.clock
  reach := h.reach
  start := h.start
  kick := h.kick
  sky := h.sky
  place := h.place
  pass := h.pass
  out := h.out
  on := h.on
  label := h.label
  phase := h.phase
  k := h.k
  flux := h.flux
  exterior := h.exterior
  emission := h.emission

end Tack

theorem stitch_both [Flight.API] {H}
    (h : A.Stitch B i H) (ha : A.Good) (hb : B.Good) (hc : A.Covers i H) :
    A.Patch B i H ∧ B.Patch A i H :=
  let ht : Tack A B i H := ⟨h, ha.toPatches, hb.toPatches, hc⟩
  ⟨ht.patch, ht.reverse.patch⟩

end

/-! ## Part 3: Protection -/

section
open Ultra Cyl

namespace Protection
open Ultra.Extensions

/-! ### Stable occupancy -/

structure Adds (A B : Way) : Prop where
  good : B.Good
  ticks : B.ticks = A.ticks
  packet (i) : A.has i → B.has i ∧ B.node i = A.node i ∧ B.w i = A.w i

structure Vary (A : Way) (B : Hy Way) : Prop where
  good : A.Good
  adds : Ev (Adds A B)
  tendsto : (cdGauge 5).Tendsto (fun j => (@B j).g) uf A.g

def Occupied (B : Hy Way) (i : UnitID) (x : V 4) : Prop :=
  ∀ᶠ z in uf ×ˢ 𝓝 x, z.2 ∈ (@B z.1).footprint i

variable {A : Way} {B : Hy Way} {i : UnitID} {x : V 4} {H : ℝ}
variable {b : Bool} {l : Label} {t : ℝ}

namespace Vary
variable (D : Vary A B)
include D

lemma cd : IsCd 5 A.g := D.good.cd.of_le (by decide)

lemma drift : Flight.Drift 5 A.ticks B.g A.g :=
  ⟨D.adds.mono (fun h => by rw [← h.ticks]; exact h.good.echo), D.tendsto⟩

lemma steady [Flight.API] : Flight.Steady 0 A.ticks 5 B.g A.g :=
  Flight.API.steady D.drift le_rfl D.good.course D.cd

lemma met (b x) : TendsCAt 5 uf (fun _ => B.met b) (A.met b) x :=
  D.drift.goutC' D.cd b x

lemma node (hi : A.has i) : Ev (B.node i = A.node i) :=
  D.adds.mono fun h => (h.packet i hi).2.1

lemma width (hi : A.has i) : Ev (B.w i = A.w i) :=
  D.adds.mono fun h => (h.packet i hi).2.2

lemma size (hi : A.has i) : Ev (B.size i = A.size i) := by
  filter_upwards [D.width hi] with j hj
  funext
  rw [Way.size, ζ, hj]
  rfl

lemma spot (hi : A.has i) (hl : A.size i l ≤ 16) :
    TendsCAt 4 uf (fun _ => B.spot i) (A.spot i) l := by
  obtain ⟨hu, hv⟩ := D.good.label_bounds hi hl
  have hn : Near (𝓝 (A.node i)) (B.node i) :=
    (Near.const _).congr ((D.node hi).mono fun h => h.symm)
  refine Shooting.tends_spot (D.good.node_good hi).toValid hn (show 2 ≤ 4 by decide)
    hv ?_ (fun _ _ => (D.met ..).of_le (by decide))
  intro s hs
  have hs' : |s| ≤ |l.1| := abs_le.mpr <|
    uIcc_subset_Icc ⟨neg_nonpos.mpr (abs_nonneg _), abs_nonneg _⟩ (abs_le.mp le_rfl) hs
  exact (D.good.half_window hi (hs'.trans hu)).1

omit D in
lemma of_chamber (h : ∀ᶠ z in uf ×ˢ 𝓝 x, putAt b z.2 ∈ (@B z.1).footprint i) :
    Occupied B i (putAt b x) := by
  unfold Occupied
  rw [← (isOpenMap_putAt b).map_nhds_eq (contDiff_putAt b).continuous.continuousAt,
      ← Filter.map_id (f := uf), prod_map_map_eq, eventually_map]
  exact h

lemma tile (hi : A.has i) (hx : x ∈ A.tile i) :
    Occupied B i (putAt i.origin x) := by
  -- Under small perturbations still in the *larger* zoom box.
  have he : Tendsto (fun j => (@B j).event i) uf (𝓝 (A.event i)) :=
    tendsto_const_nhds.congr' ((D.node hi).mono fun h => congrArg Node.event h.symm)
  have hr := D.good.near hi (A.event i) (by rw [zoom_event, norm_zero]; norm_num)
  have hs := D.good.sliced i.origin (hr.le.trans (by norm_num))
  have hb : Tendsto (fun j => (@B j).basis i) uf (𝓝 (A.basis i)) :=
    (Mesh.basisMatrix_cd hs).continuousAt.tendsto.comp ((D.met ..).tendsto_apply he)
  have hc : Tendsto (fun j => ((@B j).ζ i)⁻¹) uf (𝓝 (A.ζ i)⁻¹) :=
    tendsto_const_nhds.congr'
      ((D.width hi).mono fun h => congrArg (fun w => (w ^ 2)⁻¹) h.symm)
  have hz : Tendsto (fun z => (@B z.1).zoom i z.2) (uf ×ˢ 𝓝 x) (𝓝 (A.zoom i x)) :=
    (hc.comp tendsto_fst).smul
      (((hb.matrix_inv (D.good.basis_det hi)).comp tendsto_fst).matrix_mulVec
        (tendsto_snd.sub (he.comp tendsto_fst)))
  apply of_chamber
  filter_upwards [hz.norm.eventually_lt_const (lt_of_le_of_lt hx (by norm_num : (1 : ℝ) < 2))]
    with z hz'
  exact .inl ⟨_, hz'.le, rfl⟩

variable [Flight.API]

lemma start (hi : A.has i) (hl : A.size i l ≤ 16) (b) :
    TendsCAt 4 uf (fun _ => B.start b i) (A.start b i) l :=
  ((D.spot hi hl).prodMk contDiffAt_const.tendsCAt).andThen
    (D.steady.crossC (D.good.ok₁₆ hi hl) b _ (sleeve_ring sleeve_top))

lemma map (hi : A.has i) (hl : A.size i l ≤ 16) (ht : A.start b i l < t) :
    TendsCAt 4 uf (fun _ => B.map b i) (A.map b i) (l.pack t) := by
  have eq (W : Way) : W.map b i =
      fun z => (W.sky b i (Label.unpack z) (z 0)).1 :=
    funext fun _ => (W.sky_place ..).symm
  simp only [eq]
  have hs := D.spot hi hl
  have hk := D.steady.skyC (D.good.ok₁₆ hi hl) b t
    ((D.good.lane_start hi hl b).trans ht.le)
  rw [← Label.unpack_pack l t] at hs hk
  exact (((Label.cd_unpack.contDiffAt.tendsCAt.andThen hs).prodMk
    (contDiff_apply ℝ ℝ 0).contDiffAt.tendsCAt).andThen hk).fst

/-- At an interior time. The only exceptional point for the inverse
argument is a vertex, and that's covered by the tile. -/
lemma ray (hi : A.has i) (hl : A.size i l ≤ 16) (ht : A.start b i l < t) :
    Occupied B i (putAt b (A.place b i l t)) := by
  by_cases hv : b = i.origin ∧ t = A.clock i l.1
  · obtain ⟨rfl, rfl⟩ := hv
    have hw := D.good.half_window hi (D.good.label_bounds hi hl).1
    rw [← A.sky_place, ← A.spot_time, Way.sky, (D.good.lane_profile hi hl).vertex]
    exact D.tile hi hw.2
  rw [← A.map_pack]
  apply of_chamber
  have hj := D.good.jac_ne hi hl ht (fun h ht => hv ⟨h, ht⟩)
  rw [← (D.map hi hl ht).map_eq_of_surjective (by decide)
    (jac_ne_bijective hj).surjective, eventually_map]

  -- The perturbed ray parameters are admissible for the larger footprint.
  let f := uf ×ˢ 𝓝 (l.pack t)
  have hu : Tendsto (fun z => Label.unpack z.2) f (𝓝 l) := by
    simpa only [Function.comp_def, Label.unpack_pack] using
      ((Label.cd_unpack (m := 1)).continuous.tendsto _).comp
        (show Tendsto Prod.snd f (𝓝 (l.pack t)) from tendsto_snd)
  have hy : Tendsto (fun z => z.2 0) f (𝓝 t) :=
    ((continuous_apply _).tendsto (l.pack t)).comp tendsto_snd
  have hs := ((A.cd_size i).continuous.tendsto _).comp hu
  have hr := (D.start hi hl b).tendsto.comp (tendsto_fst.prodMk hu)
  filter_upwards [hs.eventually_lt_const (hl.trans_lt (by norm_num : (16 : ℝ) < 20)),
    tendsto_fst.eventually (D.size hi), hr.eventually_lt hy ht] with z h₁ h₂ h₃
  exact .inr ⟨b, _, _, by rw [h₂]; exact h₁.le, h₃.le, rfl⟩

lemma occupied (hi : A.has i) (hx : x ∈ A.range i H) : Occupied B i x := by
  rcases hx with ⟨y, hy, rfl⟩|⟨b, l, t, hl, ht, -, rfl⟩
  · exact D.tile hi hy
  rcases ht.lt_or_eq with ht|rfl
  · exact D.ray hi hl ht
  -- Endpoint itself is interior in the other chamber.
  let P := D.good.lane_profile hi hl
  have hr := sleeve_ring sleeve_top
  have e :
      putAt b (A.place b i l (A.start b i l)) =
      putAt (!b) (A.place (!b) i l (A.reach (!b) i l (Flight.invR 0.138))) := by
    rw [← A.sky_place, ← A.sky_place]
    exact (P.crosses b hr).put_eq
  rw [e]
  exact D.ray hi hl (P.anti _ (sleeve_ring ⟨le_rfl, sleeve_top.1⟩) hr
    (sleeve_lo.2.trans (by norm_num)))

end Vary

/-! ### Thickening the range -/

lemma range_ne (hx : x ∈ A.range i H) : x ≠ 0 := by
  rcases hx with ⟨y, _, rfl⟩|⟨b, l, t, _, _, _, rfl⟩ <;> exact putAt_ne _ _

lemma range_in (hx : x ∈ A.range i H) : x ∈ A.footprint i := by
  rcases hx with ⟨y, hy, rfl⟩|⟨b, l, t, hl, ht, -, rfl⟩
  · exact .inl ⟨_, le_trans (show ‖A.zoom i y‖ ≤ 1 from hy) (by norm_num), rfl⟩
  · exact .inr ⟨_, _, _, hl.trans (by norm_num), ht, rfl⟩

lemma dy_range {d} (hr : A.Repeat d) (hi : A.has i) (hx : x ∈ A.range i H) :
    dy d x ∈ A.range (i.shift d) H := by
  rcases hx with ⟨y, hy, rfl⟩|⟨b, l, t, hl, ht, ha, rfl⟩
  · refine .inl ⟨_, ?_, putAt_dy ..⟩
    simpa only [Way.tile, mem_ofPred_eq, hr.zoom hi] using hy
  · refine .inr ⟨b, l, t + shift d, ?_, ?_, ?_, ?_⟩
    · rwa [hr.size hi]
    · rw [hr.start hi hl]
      exact add_le_add_left ht _
    · rwa [Patches.age_shift]
    · rw [hr.place hi hl ht, putAt_dy]

/-- Fundamental finite extent. -/
def core (A : Way) (H : ℝ) :=
  ⋃ i ∈ {i | A.has i ∧ i.Home A.ticks}, A.range i H

lemma compact (ha : A.Good) (H) : IsCompact (core A H) :=
  ha.finite.isCompact_biUnion fun _ hi => ha.range_compact hi.1 H

lemma guard [Flight.API] (ha : A.Good) (H) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ B, Adds A B → cdGauge 5 (B.g - A.g) ε →
      ∀ y ∈ Metric.thickening ε (core A H), ∃ i, A.has i ∧ y ∈ B.footprint i := by
  refine eventually_iff_near.mpr fun ε he =>
    ev_forall.mpr fun B => ev_imp.mpr fun hb => ev_imp.mpr fun hg =>
    ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
  have D : Vary A B := by
    refine ⟨ha, hb, fun r hr => ?_⟩
    filter_upwards [hg, he.ev_lt (.const r) hr] with _ h₁ h₂ using CdBall.mono h₁ h₂.le
  obtain ⟨z, hz⟩ := ev_exists.mp (hy.mono fun h => Metric.mem_thickening_iff.mp h)
  obtain ⟨x, hx, hzx⟩ := (compact ha H).exists_near hz.left
  have hyx : Near (𝓝 x) y := by
    refine hzx.tendsto.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ he)
    filter_upwards [hz] with _ h
    rw [dist_comm]
    exact h.2.le
  obtain ⟨i, hi, hx⟩ := mem_iUnion₂.mp hx
  exact (hyx.index_pair.ev (D.occupied hi.1 hx)).mono fun h => ⟨i, hi.1, h⟩

/-! ### Smooth periodic cutoff -/

variable {p : ℕ} {a c : ℝ} {K U : Set (V 4)}

lemma ell_cts (hx : x ≠ 0) : ContinuousAt ell x :=
  (contDiffAt_ell (m := 1) hx).continuousAt

lemma finite_echo (hp : 0 < p) (hx : x ≠ 0) :
    ∃ s : Finset ℤ, ∀ᶠ y in 𝓝 x, ∀ k : ℤ, ell (dy (k * p) y) ∈ Ioo a c → k ∈ s := by
  have hp' : 0 < shift p := shift_pos (Int.natCast_pos.mpr hp)
  refine ⟨Finset.Icc ⌈(a - ell x - 1) / shift p⌉ ⌊(c - ell x + 1) / shift p⌋, ?_⟩
  filter_upwards [eventually_ne_nhds hx, (ell_cts hx).tendsto.eventually
    (Metric.ball_mem_nhds _ one_pos)] with y hy hy'
  intro k hk
  rw [Real.dist_eq, abs_lt] at hy'
  rw [ell_dy hy, shift_mul, mem_Ioo] at hk
  rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor, div_le_iff₀ hp', le_div_iff₀ hp']
  constructor <;> linarith only [hy'.1, hy'.2, hk.1, hk.2]

lemma annulus (hk : IsCompact K) (hn : ∀ x ∈ K, x ≠ 0) (hu : IsOpen U) (h : K ⊆ U) :
    ∃ V' a c, IsOpen V' ∧ K ⊆ V' ∧ V' ⊆ U ∧ (0 : V 4) ∉ V' ∧ ∀ x ∈ V', ell x ∈ Ioo a c := by
  have hc := hk.image_of_continuousOn fun x hx =>
    (ell_cts (hn x hx)).continuousWithinAt
  obtain ⟨a, ha⟩ := hc.bddBelow
  obtain ⟨c, hc⟩ := hc.bddAbove
  refine ⟨{x ∈ U | x ≠ 0 ∧ ell x ∈ Ioo (a - 1) (c + 1)}, a - 1, c + 1, ?_, ?_,
    fun _ hx => hx.1, fun hx => hx.2.1 rfl, fun _ hx => hx.2.2⟩
  · exact isOpen_iff_mem_nhds.mpr fun x hx => inter_mem (hu.mem_nhds hx.1)
      (inter_mem (eventually_ne_nhds hx.2.1) ((ell_cts hx.2.1) (isOpen_Ioo.mem_nhds hx.2.2)))
  · exact fun x hx => ⟨h hx, hn x hx, (sub_one_lt _).trans_le (ha ⟨x, hx, rfl⟩),
      (hc ⟨x, hx, rfl⟩).trans_lt (lt_add_one _)⟩

lemma mask (hp : 0 < p) (hk : IsCompact K) (hn : ∀ x ∈ K, x ≠ 0)
    (hu : IsOpen U) (h : K ⊆ U) :
    ∃ m : V 4 → ℝ, Echo p m ∧ IsCd ∞ m ∧
      (∀ x (k : ℤ), dy (k * p) x ∈ K → m =ᶠ[𝓝 x] 1) ∧
      (∀ x ≠ 0, (∀ k : ℤ, dy (k * p) x ∉ U) → m =ᶠ[𝓝 x] 0) := by
  obtain ⟨S, a, c, ho, hks, hsu, hn', he⟩ := annulus hk hn hu h
  obtain ⟨χ, hc, hb, h1, h0⟩ := PDE.exists_contDiff_cutoff_of_isClosed hk.isClosed
    ho.isClosed_compl (disjoint_left.mpr fun _ hx h' => h' (hks hx))
  have hz (x) (hx : x ∉ S) : χ x = 0 :=
    (h0.filter_mono (nhds_le_nhdsSet hx)).self_of_nhds
  let f (x : V 4) (k : ℤ) := χ (dy (k * p) x)
  let g x := ∑' k, f x k
  have hg (x) (hx : x ≠ 0) : ContDiffAt ℝ ∞ g x ∧ Summable (f x) := by
    obtain ⟨s, hs⟩ := finite_echo (a := a) (c := c) hp hx
    have hfin : ∀ᶠ y in 𝓝 x, ∀ k ∉ s, f y k = 0 :=
      hs.mono fun _ h k hk => hz _ fun hm => hk (h k (he _ hm))
    have hd : ContDiff ℝ ∞ (fun y => ∑ k ∈ s, f y k) :=
      .sum fun _ _ => hc.comp (contDiff_dy _)
    exact ⟨hd.contDiffAt.congr_of_eventuallyEq (hfin.mono fun _ hy => tsum_eq_sum hy),
      summable_of_ne_finset_zero hfin.self_of_nhds⟩
  have gz (x) (hx : ∀ k : ℤ, dy (k * p) x ∉ S) : g x = 0 := by
    simp only [g, f, fun k => hz _ (hx k), tsum_zero]
  have eg : Echo p g := by
    intro x
    refine Eq.trans ?_ ((Equiv.addRight (1 : ℤ)).tsum_eq (f x))
    simp [g, f, ← dy_add, add_mul]

  let ψ (s : ℝ) := Real.smoothTransition (3 * s - 1)
  have hψ : ContDiff ℝ ∞ ψ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  refine ⟨_, eg.post ψ, ⟨?_, fun hx => hψ.contDiffAt.comp _ (hg _ hx).1⟩, ?_, ?_⟩
  · rw [gz 0 (by simpa using hn')]
    exact Real.smoothTransition.zero_of_nonpos (by norm_num)
  · intro x k hx
    have hx' := mt (dy_eq_zero _).mpr (hn _ hx)
    have hf : f x k = 1 := (h1.filter_mono (nhds_le_nhdsSet hx)).self_of_nhds
    have hge : 1 ≤ g x := hf ▸ (hg x hx').2.le_tsum k (fun _ _ => (hb _).1)
    filter_upwards [(hg x hx').1.continuousAt.tendsto.eventually_const_lt
      (show 2 / 3 < g x from lt_of_lt_of_le (by norm_num) hge)] with y hy
    exact Real.smoothTransition.one_of_one_le (by linarith only [hy])
  · intro x hx hn
    have he : g x < 1 / 3 := by rw [gz x (fun k h => hn k (hsu h))]; norm_num
    filter_upwards [(hg x hx).1.continuousAt.tendsto.eventually_lt_const he] with y hy
    exact Real.smoothTransition.zero_of_nonpos (by linarith only [hy])

lemma core_ne (hx : x ∈ core A H) : x ≠ 0 := by
  obtain ⟨_, _, h⟩ := mem_iUnion₂.mp hx
  exact range_ne h

lemma echo_in_core (ha : A.Good) (hi : A.has i) (hx : x ∈ A.range i H) :
    dy (-i.epoch A.ticks * A.ticks) x ∈ core A H := by
  have h := dy_range (ha.repeat_echo (-i.epoch A.ticks)) hi hx
  have e : i.shift (-i.epoch A.ticks * A.ticks) = i.reduce A.ticks := by
    nth_rw 1 [← i.shift_reduce A.ticks]
    rw [← UnitID.shift_add, neg_mul, add_neg_cancel, UnitID.shift_zero]
  rw [e] at h
  exact mem_iUnion₂.mpr ⟨_, ha.has_home hi, h⟩

end Protection

/-! ### Conclusion -/

open Protection

public theorem furnishLanes [Flight.API] [Node.Theory] : LanesAPI where
  optics := Rays.optics
  finish := Patches.finish
  patches := stitch_both
  protect {A} ha H := by
    obtain ⟨ε, he, hg⟩ := ((frequently_gt_nhds _).and_eventually (Protection.guard ha H)).exists
    obtain ⟨m, hm, hc, h1, h0⟩ := mask ha.ticks_pos (compact ha H) (fun _ => core_ne)
      Metric.isOpen_thickening (Metric.self_subset_thickening he _)
    refine ⟨m, ε, he, hm, hc, fun i hi x hx => h1 x _ (echo_in_core ha hi hx), ?_⟩
    intro B hb ht hp hclose i hi hai h x hx
    apply h0 _ (range_ne hx)
    intro k hy
    obtain ⟨j, hj, hmem⟩ := hg B ⟨hb, ht, hp⟩ hclose _ hy
    have hr : B.Repeat (k * A.ticks) := ht ▸ hb.repeat_echo k
    have hne : j ≠ i.shift (k * A.ticks) := by
      rintro rfl
      exact hai ((ha.has_echo _ _).mp hj)
    exact disjoint_left.mp (hb.clearance (hp j hj).1 ((hr.has i).mpr hi) hne) hmem
      (range_in (dy_range hr hi hx))

end
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Way.furnishLanes

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Way
