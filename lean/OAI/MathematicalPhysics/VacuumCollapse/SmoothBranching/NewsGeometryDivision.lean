module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NewsGeometryPolar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchNewsAPI
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen

/-!
# Smooth divided Weyl at the past boundary

Confirms the regularity condition in CLK for the collars used here; see
`NewsDivisionAPI`. In fact we construct a single smooth
representative on a neighborhood of the entire boundary including the tip,
assuming the vacuum identity only on the physical side.

In the basin of the tip we use singular transport, as for the polar charts.
By the Bianchi identities in dimension four,
`∇_{grad Ω} Weyl = Ω times smooth`, and `Weyl = 0` at the tip by the
differentiated Cotton identity. This gives the smooth divisibility by an
ODE argument. Everything until applying to collars will work also e.g.
with a two-sided vacuum assumption.

For collars we verify that the entire marked boundary is in the basin
using tangency there, by the gradient condition on the marking.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff FastInstances FastInstances.Normed

namespace Sink.Chart

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

variable [FiniteDimensional ℝ E] [CompleteSpace F]
variable {v : E} {X : E → E} {D K : Set E} {L : E ≃L[ℝ] E}

/-- Suppose scalar `u` vanishes with positive integral transport weight,
`Xu = p u`, `p v = j`. And `W` vanishes at the tip `v` and satisfies a
transport equation with source divisible by `u`. Then `W` divides smoothly.
The equations need only hold on some of the rays. -/
public theorem divides (c : Chart ∞ v X D L) {u p : E → ℝ} {W b : E → F}
    {A : E → F →L[ℝ] F} {j : ℕ} (hj : j ≠ 0)
    (hp : ∀ x ∈ c.B, ContDiffAt ℝ ∞ p x) (hpv : p v = j)
    (ha : ∀ x ∈ c.B, ContDiffAt ℝ ∞ A x) (hav : A v = 0)
    (hb : ∀ x ∈ c.B, ContDiffAt ℝ ∞ b x)
    (hu : ∀ x ∈ c.B, DifferentiableAt ℝ u x)
    (hw : ∀ x ∈ c.B, DifferentiableAt ℝ W x)
    (huv : u v = 0) (hwv : v ∈ K → W v = 0)
    (eu : ∀ x ∈ c.B, x ∈ K → fderiv ℝ u x (X x) = p x * u x)
    (ew : ∀ x ∈ c.B, x ∈ K → fderiv ℝ W x (X x) = A x (W x) + u x • b x) :
    ∃ R : E → F, (∀ x ∈ c.B, ContDiffAt ℝ ∞ R x) ∧
      ∀ x ∈ c.B, (∀ t ∈ Icc (0 : ℝ) 1, c.ray x t ∈ K) → W x = u x • R x := by
  let a x := A x + ((j : ℝ) - p x) • ContinuousLinearMap.id ℝ F
  obtain ⟨R, hR, eR, _⟩ := c.solve ∞ (by decide) (by decide) j (A := a) (fun _ hx => (ha _ hx).add
    ((contDiffAt_const.sub (hp _ hx)).smul contDiffAt_const)) hb
    (by simp [a, hpv, hav]) fun h => (hj h).elim
  refine ⟨R, hR, ?_⟩
  let Z := W - u • R
  have dR y hy := (hR y hy).differentiableAt (by decide)
  have dZ y (hy : y ∈ c.B) : DifferentiableAt ℝ Z y :=
    (hw y hy).sub ((hu y hy).smul (dR y hy))
  have eZ y (hy : y ∈ c.B) (hk : y ∈ K) : fderiv ℝ Z y (X y) = A y (Z y) := by
    rw [fderiv_sub (hw _ hy) ((hu _ hy).smul (dR _ hy)),
      fderiv_smul (hu _ hy) (dR _ hy)]
    simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
    rw [eu y hy hk, ew y hy hk, eq_sub_iff_add_eq.mpr (eR y hy)]
    simp [a, Z]
    module
  intro x hx hk
  have hv : v ∈ K := by simpa using hk 0 (left_mem_Icc.mpr zero_le_one)
  suffices Z (c.ray x 1) = 0 by rw [c.ray_one hx] at this; exact sub_eq_zero.mp this
  refine singular_zero (w := fun t => Z (c.ray x t))
    (fun t ht => ((ha _ (c.ray_mem hx ht)).comp t (c.cd_ray' hx ht)).of_le (by decide))
    (by simp [hav]) ?_ (by simp [Z, hwv hv, huv]) ?_
  · exact ((dZ _ (c.ray_mem hx (left_mem_Icc.mpr zero_le_one))).continuousAt.comp
      (c.d_ray_zero x).continuousAt)
  · intro t ht
    have hm := c.ray_mem hx (Ioc_subset_Icc_self ht)
    exact ((c.track_ray hx ht).diff (dZ _ hm)).congr_deriv (by
      rw [eZ _ hm (hk _ (Ioc_subset_Icc_self ht)), Function.comp_apply])

end Sink.Chart

open scoped _root_.Matrix Matrix.Norms.Elementwise FastInstances.Elementwise
open Coord

sb_fix_matrix

namespace NP

variable {g : V 4 → Mat 4 4} {u : V 4 → ℝ} {D : Set (V 4)} {v x : V 4}
variable {b : ℝ} {L : V 4 ≃L[ℝ] V 4}

/-- Background for division, independently of any vacuum assumption. -/
public structure SmoothApex (g : V 4 → Mat 4 4) (u : V 4 → ℝ)
    (D : Set (V 4)) (v : V 4) (b : ℝ) : Prop where
  mem : v ∈ D
  isOpen : IsOpen D
  metric {x : V 4} : x ∈ D → IsMetricAt ∞ g x
  lorentz {x : V 4} : x ∈ D → Lorentz (g x)
  cd {x : V 4} : x ∈ D → ContDiffAt ℝ ∞ u x
  zero : u v = 0
  crit : fderiv ℝ u v = 0
  hess : hessian g u v = b • g v
  ne : b ≠ 0

namespace SmoothApex

variable (h : SmoothApex g u D v b)
include h

public lemma sink [CurvatureAPI] : Sink ∞ v (fun x => b⁻¹ • gradUp g u x) D :=
  ⟨h.mem, h.isOpen, fun hx => contDiffAt_const.fun_smul
    ((h.metric hx).gradUp_contDiffAt (h.cd hx)),
    by simp [grad_crit h.crit], d_grad_sink ((h.metric h.mem).of_le (by decide))
      ((h.cd h.mem).of_le (by decide)) h.crit h.hess h.ne, by decide, le_rfl⟩

local notation "K" => Cartan.einClosure g u 0
local notation "N" => gradUp g u
local notation "W" => weyl g

lemma freq (hx : x ∈ D) (hk : x ∈ K) :
    ∃ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 y, u z ≠ 0 ∧ RegVac g u z := by
  apply ((mem_closure_iff_frequently.mp hk).and_eventually
    (h.isOpen.eventually_mem hx)).mono
  rintro y ⟨hi, hy⟩
  filter_upwards [mem_interior_iff_mem_nhds.mp hi, h.isOpen.eventually_mem hy] with z hz hm
  exact ⟨hz.1, h.metric hm, h.lorentz hm, h.cd hm, subset_closure hz.1, fun _ => by simpa using hz.2⟩

section
variable [CurvatureAPI]

lemma norm (hx : x ∈ D) (hk : x ∈ K) :
    fderiv ℝ u x (N x) = 2 * scaleS g u x * u x :=
  RegVac.norm_of_freq (by decide) (h.metric hx) (h.cd hx)
    ((h.freq hx hk).mono fun _ => Eventually.self_of_nhds)

lemma freq_scale (hx : x ∈ D) (hk : x ∈ K) :
    ∃ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 y, u z ≠ 0 ∧ EinsteinScaleAt g u (scaleSlot g u 0) z := by
  apply (h.freq hx hk).mono
  intro y hy
  filter_upwards [hy, hy.eventually_nhds] with z hz he
  exact ⟨hz.1, hz.2.metric.of_le (by decide), hz.2.cd.of_le (by decide),
    (hz.2.metric.of_le (by decide)).scaleSlot_contDiffAt
      (hz.2.cd.of_le (by decide)) hz.1 0,
    he.mono fun _ hh => hh.2.slot_hessian (by decide) hh.1⟩

variable [BianchiAPI]

/-- At the tip the unscaled Weyl vanishes, by one derivative of the
Cotton identity. -/
public lemma weyl_zero (hk : v ∈ K) : W v = 0 := by
  funext i j k l
  let C x := cotton g x j k l
  let w x m := W x m j k l
  have hg := h.metric h.mem
  have hu := h.cd h.mem
  have hn := hg.gradUp_contDiffAt hu
  have hc : ContDiffAt ℝ ∞ C v := by
    have hc := hg.cotton_contDiffAt (t := ∞) le_rfl
    simp only [contDiffAt_pi] at hc
    exact hc j k l
  have hw : ContDiffAt ℝ ∞ w v := by
    have hw := hg.weyl_contDiffAt (s := ∞) le_rfl
    simp only [contDiffAt_pi] at hw
    exact contDiffAt_pi.mpr fun _ => hw _ j k l
  have e : pd i (fun x => u x * C x) v = pd i (fun x => w x ⬝ᵥ N x) v := by
    refine tendsto_nhds_unique_of_frequently_eq
      (((hu.mul hc).pd i (m := ∞) le_rfl).continuousAt.tendsto)
      (((hw.dotProduct hn).pd i (m := ∞) le_rfl).continuousAt.tendsto) ?_
    exact (h.freq_scale h.mem hk).mono fun _ hy =>
      Filter.EventuallyEq.pd_eq (hy.mono fun _ hz => hz.2.cotton_eq j k l)
  rw [pd_fun_mul (hu.differentiableAt (by decide)) (hc.differentiableAt (by decide)),
    pd_dotProduct (hw.differentiableAt (by decide)) (hn.differentiableAt (by decide)),
    grad_crit h.crit, h.zero] at e
  simpa [pd, h.crit, d_grad_crit (hg.of_le (by decide)) (hu.of_le (by decide)) h.crit h.hess, h.ne]
    using e.symm

end

local notation "Γ" => christ g

section
open scoped TensorRing.Gen
variable (g u)

/-- Connection terms. -/
def conn (x : V 4) (R : T4 4) : T4 4 := fun i j k l =>
  ∑ m, N x m * ∑ a, (Γ x a m i * R a j k l + Γ x a m j * R i a k l +
    Γ x a m k * R i j a l + Γ x a m l * R i j k a)

def A (x : V 4) : T4 4 →L[ℝ] T4 4 :=
  LinearMap.toContinuousLinearMap {
    toFun := conn g u x
    map_add' := by
      intro R S; funext i j k l
      simp only [conn, Pi.add_apply]
      tensor_ring
    map_smul' := by
      intro r R; funext i j k l
      simp only [conn, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      tensor_ring }

def B (x : V 4) : T4 4 := fun i j k l =>
  Transport.A g x i j k l - Transport.A g x i j l k

end

lemma A_tip : A g u v = 0 := by
  refine ContinuousLinearMap.ext fun R => ?_
  change conn g u v R = 0
  funext i j k l
  simp [conn, grad_crit h.crit]

lemma cdA (hx : x ∈ D) : ContDiffAt ℝ ∞ (A g u) x := by
  refine ContDiffOn.contDiffAt (contDiffOn_clm_apply.mpr ?_) (h.isOpen.mem_nhds hx)
  intro R y hy
  apply ContDiffAt.contDiffWithinAt
  change ContDiffAt ℝ ∞ (fun z => conn g u z R) y
  have hn := (h.metric hy).gradUp_contDiffAt (h.cd hy)
  have hc := (h.metric hy).christ_contDiffAt (s := ∞) le_rfl
  simp only [contDiffAt_pi] at hn hc ⊢
  intro i j k l
  exact ContDiffAt.sum fun m _ => (hn m).mul (ContDiffAt.sum fun a _ =>
    ((((hc a m i).mul contDiffAt_const).add ((hc a m j).mul contDiffAt_const)).add
      ((hc a m k).mul contDiffAt_const)).add ((hc a m l).mul contDiffAt_const))

lemma cdB (hx : x ∈ D) : ContDiffAt ℝ ∞ (B g) x := by
  have ha := Transport.A_contDiffAt (t := ∞) (h.metric hx) le_rfl
  simp only [contDiffAt_pi]
  exact fun i j k l => (ha i j k l).sub (ha i j l k)

lemma cdW (hx : x ∈ D) : ContDiffAt ℝ ∞ W x :=
  (h.metric hx).weyl_contDiffAt le_rfl

variable [CurvatureAPI] [BianchiAPI]

/-- Ordinary-coordinate form of `Transport.transport`. -/
lemma transport (hx : x ∈ D) (hk : x ∈ K) :
    fderiv ℝ W x (N x) = A g u x (W x) + u x • B g x := by
  refine tendsto_nhds_unique_of_frequently_eq
    ((((h.cdW hx).fderiv_right (m := ∞) le_rfl).clm_apply
      ((h.metric hx).gradUp_contDiffAt (h.cd hx))).continuousAt.tendsto)
    ((((h.cdA hx).clm_apply (h.cdW hx)).add
      ((h.cd hx).fun_smul (h.cdB hx))).continuousAt.tendsto) ?_
  apply (h.freq_scale hx hk).mono
  intro y hy
  obtain ⟨hn, he⟩ := hy.self_of_nhds
  change fderiv ℝ W y (N y) = conn g u y (W y) + u y • B g y
  funext i j k l
  rw [fderiv_apply_eq_sum_pd]
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, B]
  rw [← Transport.transport he hn]
  simp [conn, nabla4, mul_sub, Finset.sum_sub_distrib]

/-- Smooth divided Weyl on the basin, representing the quotient wherever
the whole incoming ray is in the closure of the physical vacuum region. -/
public theorem divide (c : Sink.Chart ∞ v (fun x => b⁻¹ • N x) D L) :
    ∃ R : V 4 → T4 4, (∀ x ∈ c.B, ContDiffAt ℝ ∞ R x) ∧
      ∀ x ∈ c.B, (∀ t ∈ Icc (0 : ℝ) 1, c.ray x t ∈ K) → W x = u x • R x := by
  refine c.divides (j := 2) (p := fun x => 2 * (b⁻¹ * scaleS g u x))
    (A := fun x => b⁻¹ • A g u x) (b := fun x => b⁻¹ • B g x) (by decide)
    (fun _ hx => contDiffAt_const.mul (contDiffAt_const.mul
      (cd_scaleS (h.metric (c.sub hx)) (h.cd (c.sub hx)) le_rfl))) ?_
    (fun _ hx => contDiffAt_const.fun_smul (h.cdA (c.sub hx))) (by simp [h.A_tip])
    (fun _ hx => contDiffAt_const.fun_smul (h.cdB (c.sub hx)))
    (fun _ hx => (h.cd (c.sub hx)).differentiableAt (by decide))
    (fun _ hx => (h.cdW (c.sub hx)).differentiableAt (by decide))
    h.zero h.weyl_zero ?_ ?_
  · simp [scaleS_apex (h.metric h.mem) h.zero h.hess, h.ne]
  · intro x hx hk
    rw [map_smul, h.norm (c.sub hx) hk, smul_eq_mul]
    ring
  · intro x hx hk
    rw [map_smul, h.transport (c.sub hx) hk, smul_add, smul_apply, smul_comm b⁻¹ (u x)]

end SmoothApex
end NP

/-! ## Application to collars -/

open NP
namespace News.Collar

variable {C : Collar} {f : News} {x y : V 4}

def dome (C : Collar) : Set (V 4) := C.U ∩ {y | y 0 < topTime}

/-- Optical here only for Minkowski. Used as smooth defining function
for the boundary away from the tip. -/
def gap (y : V 4) := y 0 - rad (sp y)

local notation "e" => (Pi.single 0 1 : V 4)

lemma sp_e : sp e = 0 := by
  funext i
  simp [sp]

lemma sp_shift (x : V 4) (t : ℝ) : sp (x + t • e) = sp x := by
  rw [sp_add, sp_smul, sp_e, smul_zero, add_zero]

lemma shift (x : V 4) (t : ℝ) : gap (x + t • e) = gap x + t := by
  rw [gap, gap, sp_shift]
  simp; ring

lemma hasDeriv_shift (x : V 4) :
    HasDerivAt (fun t : ℝ => x + t • e) e 0 := by
  simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add x

lemma norm_cone (hx : x ∈ cone) : ‖x‖ ≤ x 0 := by
  have hx' : ‖sp x‖ ≤ x 0 := (norm_le_rad _).trans hx
  calc
    _ = ‖tx (x 0) (sp x)‖ := by rw [tx_sp]
    _ ≤ _ := by
      rw [norm_tx, Real.norm_of_nonneg ((norm_nonneg _).trans hx')]
      exact max_le le_rfl hx'

lemma sp_ne (hx : x ∈ scri) (hn : x ≠ 0) : sp x ≠ 0 :=
  rad_pos_iff.mp (hx.1.symm ▸ (norm_pos_iff.mpr hn).trans_le (norm_cone hx.1.le))

lemma gap_cd (hx : sp x ≠ 0) : ContDiffAt ℝ ∞ gap x :=
  (contDiffAt_apply ℝ ℝ 0 x).sub
    ((contDiffAt_rad hx).comp x contDiff_sp.contDiffAt)

lemma gap_d (hx : sp x ≠ 0) : DifferentiableAt ℝ gap x :=
  (gap_cd hx).differentiableAt (by decide)

lemma gap_d_ne (hx : sp x ≠ 0) : fderiv ℝ gap x ≠ 0 := by
  have hd := (gap_d hx).hasFDerivAt.comp_hasDerivAt_of_eq 0 (hasDeriv_shift x) (by simp)
  simp only [Function.comp_def, shift] at hd
  have hh := hd.unique ((hasDerivAt_id' (0 : ℝ)).const_add (gap x))
  intro hz
  simp [hz] at hh

lemma gap_cont : Continuous gap :=
  (continuous_apply 0).sub (continuous_rad.comp continuous_sp)

lemma gap_zero (hx : x ∈ scri) : gap x = 0 :=
  sub_eq_zero.mpr hx.1.symm

lemma tip_mem : (0 : V 4) ∈ scri :=
  ⟨by simp, by simp [topTime]⟩

namespace Division
variable (h : C.Valid f)
include h

lemma dome_open : IsOpen C.dome :=
  h.isOpen.inter (isOpen_lt (continuous_apply 0) continuous_const)

lemma dome_mem (hx : x ∈ scri) : x ∈ C.dome := ⟨h.sub hx, hx.2⟩

lemma metric (hx : x ∈ C.dome) : IsMetricAt ∞ C.g x :=
  ⟨h.cdG.contDiffAt (h.isOpen.mem_nhds hx.1),
    (h.isOpen.eventually_mem hx.1).mono fun _ hy => (h.sliced _ hy).isSymm,
    (h.sliced _ hx.1).det_ne⟩

lemma apex : ∃ b < 0, SmoothApex C.g C.Ω C.dome 0 b := by
  obtain ⟨b, hb, hb'⟩ := h.hessian
  refine ⟨b, hb, dome_mem h tip_mem, dome_open h, fun hx => metric h hx,
    fun hx => (h.sliced _ hx.1).toLorentz,
    fun hx => h.cdΩ.contDiffAt (h.isOpen.mem_nhds hx.1),
    h.zero _ tip_mem, h.critical, ?_, hb.ne⟩
  ext i j
  have hv (a : Fin 4) : pd a C.Ω 0 = 0 := by simp [pd, h.critical]
  simp [hessian, hb', hv, h.flat]

lemma body_open : IsOpen C.body :=
  h.isOpen.inter ((isOpen_lt (continuous_rad.comp continuous_sp) (continuous_apply 0)).inter
    (isOpen_lt (continuous_apply 0) continuous_const))

lemma body_dense (hx : x ∈ C.dome) (hk : x ∈ cone) : x ∈ closure C.body := by
  have hc : Tendsto (fun t : ℝ => x + t • e) (𝓝[>] 0) (𝓝 x) := by
    simpa using ((hasDeriv_shift x).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
  refine mem_closure_of_tendsto hc ?_
  filter_upwards [hc.eventually ((dome_open h).eventually_mem hx), self_mem_nhdsWithin]
    with t ht (hp : 0 < t)
  refine ⟨ht.1, sub_pos.mp (show 0 < gap (x + t • e) from ?_), ht.2⟩
  rw [shift]
  exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hk) hp

lemma ein (hx : x ∈ C.dome) (hk : x ∈ cone) : x ∈ Cartan.einClosure C.g C.Ω 0 := by
  refine closure_mono ((body_open h).subset_interior_iff.mpr ?_) (body_dense h hx hk)
  intro y hy
  exact ⟨(h.positive _ hy).ne', by rw [mul_zero, zero_smul]; exact h.vacuum _ hy⟩

local notation "N" => gradUp C.g C.Ω

/-- The scale gradient is tangent along the boundary with strict time sign,
by differentiating through the marking. -/
lemma grad_tangent (hx : x ∈ scri) (hn : x ≠ 0) :
    N x 0 < 0 ∧ fderiv ℝ gap x (N x) = 0 := by
  obtain ⟨p, hp, rfl⟩ := h.parametrizes.bij.surjOn ⟨hx, hn⟩
  obtain ⟨w, v, σ, hr, -⟩ := h.mark
  have hg := metric h (dome_mem h hx)
  have grad : N (C.z p) = w p • pd 0 C.z p := by
    refine ext_bil_right hg.det_ne fun u => ?_
    rw [bil_grad hg, bil_smul_right, (hr p hp).gradient, hg.isSymm.bil_comm]
  rw [grad, map_smul]
  refine ⟨mul_neg_of_pos_of_neg (hr p hp).positive (h.parametrizes.decreasing p hp), ?_⟩
  have hz := ((h.parametrizes.cd p hp).differentiableAt (by decide)).hasFDerivAt
  have hd := ((gap_d (sp_ne hx hn)).hasFDerivAt.comp p hz).comp_hasDerivAt_of_eq 0
    (hasDeriv_shift p) (by simp)
  have he : ((gap ∘ C.z) ∘ fun t : ℝ => p + t • e) = fun _ => 0 := by
    funext t
    have hm : p + t • e ∈ cyl := by simpa only [cyl, mem_ofPred, sp_shift] using hp
    exact gap_zero (h.parametrizes.bij.mapsTo hm).1
  rw [he] at hd
  have : fderiv ℝ gap (C.z p) (pd 0 C.z p) = 0 := hd.unique (hasDerivAt_const _ _)
  rw [this, smul_zero]

variable {b : ℝ} {L : V 4 ≃L[ℝ] V 4} {γ : ℝ → V 4} {t : ℝ}
local notation "X" => fun x => b⁻¹ • N x
local notation "T" => fun y : V 4 => y 0
variable (c : Sink.Chart ∞ 0 (fun x => b⁻¹ • gradUp C.g C.Ω x) C.dome L)

lemma time_inc (hb : b < 0) (hx : x ∈ scri) (hn : x ≠ 0) :
    0 < fderiv ℝ T x (X x) := by
  rw [(hasFDerivAt_apply _ _).fderiv]
  exact mul_pos_of_neg_of_neg (inv_neg''.mpr hb) (grad_tangent h hx hn).1

include c in
lemma track_face (ht : Sink.Track X γ t) (hx : γ t ∈ scri) (hn : γ t ≠ 0) :
    ∀ᶠ r in 𝓝 t, gap (γ r) = 0 := by
  have hs := sp_ne hx hn
  have hm := dome_mem h hx
  refine ht.zero_regular ((gap_cd hs).of_le (by decide))
    ((c.sink.cd hm).of_le (by decide)) (gap_d_ne hs) ?_ (gap_zero hx)
  filter_upwards [(dome_open h).eventually_mem hm, eventually_ne_nhds hn] with y hy hn' hz
  have : y ∈ scri := ⟨(sub_eq_zero.mp hz).symm, hy.2⟩
  rw [map_smul, (grad_tangent h this hn').2, smul_zero]

/-- Entire marked face is in the basin: sweep each compact truncation. -/
lemma face (hb : b < 0) (hx : x ∈ scri) : x ∈ c.B := by
  let F := {y | gap y = 0} ∩ {y | y 0 ≤ x 0}
  have hf : F ⊆ scri := fun _ hy => ⟨(sub_eq_zero.mp hy.1).symm, hy.2.trans_lt hx.2⟩
  have hc : IsCompact F :=
    (isCompact_closedBall (0 : V 4) (x 0)).of_isClosed_subset
      ((isClosed_eq gap_cont continuous_const).inter
        (isClosed_le (continuous_apply 0) continuous_const))
      (fun y hy => by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (norm_cone (hf hy).1.le).trans hy.2)
  have hd y : DifferentiableAt ℝ T y := (hasFDerivAt_apply 0 y).differentiableAt
  refine c.sweep hc (fun _ hy => dome_mem h (hf hy)) ?_ T (fun y _ => hd y)
    (fun _ hy => time_inc h hb (hf hy)) ⟨gap_zero hx, le_refl (x 0)⟩
  intro γ t ht hy hn
  filter_upwards [(track_face h c ht (hf hy) hn).filter_mono nhdsWithin_le_nhds,
    ht.left_lt (hd _) (time_inc h hb (hf hy) hn)] with r hz hr
  exact ⟨hz, hr.le.trans hy.2⟩

lemma ray_cone (hx : x ∈ c.B) (hk : x ∈ cone) (ht : t ∈ Icc 0 1) :
    c.ray x t ∈ cone := by
  have hc : IsClosed cone :=
    isClosed_le (continuous_rad.comp continuous_sp) (continuous_apply 0)
  refine c.backward_rel hc ?_ hx hk ht
  intro γ r hr hm hy hn
  refine Eventually.filter_mono nhdsWithin_le_nhds ?_
  have hz : 0 ≤ gap (γ r) := sub_nonneg.mpr hy
  rcases hz.eq_or_lt with he|hp
  · have : γ r ∈ scri := ⟨(sub_eq_zero.mp he.symm).symm, hm.2⟩
    exact (track_face h c hr this hn).mono fun _ hs => sub_nonneg.mp hs.ge
  · filter_upwards [hr.cont.eventually (gap_cont.continuousAt.eventually
      (eventually_gt_nhds hp))] with s hs
    exact sub_nonneg.mp hs.le

end Division

/-- For a valid collar the divided Weyl has a smooth representative
around the face, including at the tip. -/
public theorem Valid.divided_weyl [CurvatureAPI] [BianchiAPI] (h : C.Valid f) :
    ∃ U : Set (V 4), IsOpen U ∧ scri ⊆ U ∧ U ⊆ C.U ∧
      ∃ R : V 4 → T4 4, ContDiffOn ℝ ∞ R U ∧
        ∀ x ∈ U ∩ cone, weyl C.g x = C.Ω x • R x := by
  obtain ⟨b, hb, ha⟩ := Division.apex h
  obtain ⟨c⟩ := ha.sink.chart (.refl _ _)
  obtain ⟨R, hR, eR⟩ := ha.divide c
  refine ⟨c.B, c.isOpen, fun _ => Division.face h c hb, fun _ hx => (c.sub hx).1,
    R, fun _ hx => (hR _ hx).contDiffWithinAt, ?_⟩
  rintro x ⟨hx, hk⟩
  exact eR x hx fun _ ht => Division.ein h (c.sub (c.ray_mem hx ht))
    (Division.ray_cone h c hx hk ht)

end News.Collar

public theorem makeNewsDivisionAPI [CurvatureAPI] [BianchiAPI] : NewsDivisionAPI where
  divided h _ hx := by
    obtain ⟨U, ho, hs, -, R, hR, eR⟩ := h.divided_weyl
    exact ⟨U, ho.mem_nhds (hs hx), R, hR, fun y hy => eR y ⟨hy.1, hy.2.2.1.le⟩⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.makeNewsDivisionAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
