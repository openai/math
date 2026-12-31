module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CbLowPass
import Mathlib.MeasureTheory.Integral.IntegrableOn
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraDominated
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.AnalysisCompactIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Taylor.Taylor
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.Average
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.PacketJets
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# A local low-pass lens

Implementation lemmas for `CbLow`. We can view the low pass in coordinates
scaled to a microscopic ball, taking the integral on a fixed disk. There is a
negligible variation of clock rate; for comparison with a fixed scale we want
complete uniformity through the alive window.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false

noncomputable section
open scoped Ultra.Grow

section
namespace LowProof
open SmoothBranching.Extensions

open Ultra Param _root_.Filter MeasureTheory Function
open scoped _root_.ContDiff Topology FastInstances FastInstances.Normed

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Building the low kernel

At the induction step dilate very slightly to remove the next homogeneous
moment, while remaining inside a given time interval.
-/

lemma expand (f : V 4 → E) {r : ℝ} (hr : 0 < r) :
    (∫ x, f x) = ∫ x, r ^ 4 • f (r • x) := by
  have d : Module.finrank ℝ (V 4) = 4 := by simp [V]
  rw [integral_smul, Measure.integral_comp_smul_of_nonneg _ _ _ (hR := hr.le),
    d, smul_inv_smul₀ (pow_ne_zero _ hr.ne')]

lemma dilate_moment {r : ℝ} (hr : 0 < r) (φ : V 4 → ℝ)
    (f : V 4 → E) (n : ℕ) (hf : ∀ x, f (r • x) = r ^ n • f x) :
    (∫ x, dilate φ r x • f x) = r ^ n • (∫ x, φ x • f x) := by
  rw [expand _ hr, ← integral_smul]
  apply integral_congr_ae (.of_forall ?_)
  intro x
  rw [dilate, inv_smul_smul₀ hr.ne', hf, mul_smul, smul_inv_smul₀ (pow_ne_zero _ hr.ne'),
    smul_comm]

abbrev Slice (a : ℝ) (φ : V 4 → ℝ) :=
  ∀ x, φ x ≠ 0 → 1 ≤ x 0 ∧ ‖x‖ ≤ a

lemma Slice.integrable {a : ℝ} {φ : V 4 → ℝ} (s : Slice a φ)
    (h : Continuous φ) {f : V 4 → E} (hf : Continuous f) :
    Integrable (fun x => φ x • f x) := by
  apply (h.smul hf).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 a)
  exact fun x g => mem_closedBall_zero_iff.mpr (s x (left_ne_zero_of_smul g)).2

lemma exists_slice (m : ℕ) {a : ℝ} (ha : 1 < a) :
    ∃ φ : V 4 → ℝ, ContDiff ℝ ∞ φ ∧ Slice a φ ∧
      ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
        (n : ℕ), n ≤ m → ∀ f : V 4 → F, Continuous f →
        (∀ (r : ℝ) x, f (r • x) = r ^ n • f x) → (∫ x, φ x • f x) = f 0 := by
  induction m generalizing a with
  | zero =>
    let c : V 4 := fun _ => (a + 1) / 2
    let b : ContDiffBump c := ⟨(a-1)/4, (a-1)/2, by linarith, by linarith⟩
    refine ⟨b.normed volume, b.contDiff_normed, fun x hx => ?_, ?_⟩
    · change x ∈ support _ at hx
      rw [b.support_normed_eq, mem_ball_iff_norm] at hx
      change ‖x - c‖ < (a-1)/2 at hx
      have l := norm_le_pi_norm (x - c) 0
      rw [Pi.sub_apply, Real.norm_eq_abs, abs_le] at l
      constructor
      · have : c 0 = (a+1)/2 := rfl
        linarith only [l.1, hx, this]
      · apply (norm_le_norm_sub_add x c).trans
        have : ‖c‖ ≤ ‖(a+1)/2‖ := pi_norm_const_le _
        rw [Real.norm_of_nonneg (by linarith : 0 ≤ (a+1)/2)] at this
        linarith
    · intro F _ _ _ n hn f _ hf
      have g (x) : f x = f 0 := by simpa [Nat.eq_zero_of_le_zero hn] using (hf 0 x).symm
      rw [funext g, integral_smul_const, b.integral_normed, one_smul]
  | succ m ih =>
    obtain ⟨b, hb, hba⟩ := exists_between ha
    obtain ⟨φ, hφ, s, moment⟩ := ih hb
    let r := a/b
    have bp := zero_lt_one.trans hb
    have hr : 1 < r := (one_lt_div bp).mpr hba
    have rp := zero_lt_one.trans hr
    let ψ := dilate φ r
    have hψ : ContDiff ℝ ∞ ψ := contDiff_const.mul
      (hφ.comp (contDiff_id.const_smul (r⁻¹)))
    have t : Slice a ψ := by
      intro x hx
      obtain ⟨l, u⟩ := s _ (right_ne_zero_of_mul hx)
      constructor
      · rw [Pi.smul_apply, smul_eq_mul, le_inv_mul_iff₀ rp, mul_one] at l
        exact hr.le.trans l
      · rw [norm_smul_of_nonneg (inv_pos.mpr rp).le, inv_mul_le_iff₀ rp] at u
        rwa [show r * b = a from div_mul_cancel₀ _ bp.ne'] at u
    let d := r ^ (m + 1)
    have pd : 1 < d := one_lt_pow₀ hr (Nat.succ_ne_zero _)
    refine ⟨fun x => (d-1)⁻¹ * (d * φ x - ψ x),
      contDiff_const.mul ((contDiff_const.mul hφ).sub hψ), fun x hx => ?_, ?_⟩
    · by_cases h : φ x = 0
      · exact t x (fun e => hx (by dsimp only; rw [h, e, mul_zero, sub_self, mul_zero]))
      · exact ⟨(s x h).1, (s x h).2.trans hba.le⟩
    · intro F _ _ _ n hn f cf hf
      simp only [mul_smul, sub_smul]
      have g : Integrable (fun x => d • φ x • f x) := (s.integrable hφ.continuous cf).smul d
      rw [integral_smul, integral_sub g
        (t.integrable hψ.continuous cf), integral_smul]
      dsimp only [ψ]
      rw [dilate_moment rp _ _ _ (hf r)]
      rcases hn.eq_or_lt with rfl|hn
      · have e : f 0 = 0 := by simpa using hf 0 0
        rw [sub_self, smul_zero, e]
      · have e : r ^ n • f 0 = (1:ℝ) • f 0 := by simpa using (hf r 0).symm
        rw [moment F n (Nat.le_of_lt_succ hn) f cf hf, e, ← sub_smul,
          inv_smul_smul₀ (sub_ne_zero.mpr pd.ne')]

lemma kernel : Ev (IsLowKernel (giant (YY + 1)) lowKernel) := .of_forall (by
  intro
  unfold lowKernel
  apply Classical.epsilon_spec
  obtain ⟨φ, hφ, s, m⟩ := exists_slice (giant (YY + 1)) (show (1:ℝ) < 2 by norm_num)
  refine ⟨φ, hφ, fun x h => ⟨(s x h).2.trans (by norm_num), (s x h).1, ?_⟩, m⟩
  exact le_trans (Real.le_norm_self _) ((norm_le_pi_norm _ _).trans (s x h).2))

lemma std_g : Std TicketLvl (giant (YY + 1)) :=
  (std_giant (Nat.zero_lt_succ YY)).mono (by decide)

lemma std_kernel : Std TicketLvl lowKernel := by
  unfold lowKernel
  exact std_g.map (fun m => Classical.epsilon (IsLowKernel m))

/-! ### Local disk formula and classical estimates -/

def disk := Metric.closedBall (0 : V 4) 10

lemma compact_disk : IsCompact disk := isCompact_closedBall _ _

lemma disk_bound {z} (hz : z ∈ disk) : ‖z‖ ≤ 10 := mem_closedBall_zero_iff.mp hz

def band := Set.Icc ((1:ℝ) / 2) 2
def pad := band ×ˢ Metric.closedBall (0 : V 4) 11

lemma band_one : 1 ∈ band := ⟨by norm_num, by norm_num⟩

lemma band_pos {a} (ha : a ∈ band) : 0 < a := lt_of_lt_of_le (by norm_num) ha.1

lemma mem_pad {a z} (ha : a ∈ band) (hz : z ∈ disk) : (a, z) ∈ pad :=
  ⟨ha, Metric.closedBall_subset_closedBall (by norm_num : (10:ℝ) ≤ 11) hz⟩

variable {φ : V 4 → ℝ}

def stamp (φ : V 4 → ℝ) (p : ℝ × V 4) : ℝ := dilate φ p.1 p.2

lemma stamp_cd (h : ContDiff ℝ ∞ φ) {p : ℝ × V 4} (hp : p.1 ∈ band) :
    ContDiffAt ℝ ∞ (stamp φ) p := by
  have e := (band_pos hp).ne'
  exact ((contDiffAt_fst.pow 4).inv (pow_ne_zero _ e)).mul
    (h.contDiffAt.comp p ((contDiffAt_fst.inv e).smul contDiffAt_snd))

lemma stamp_one (φ : V 4 → ℝ) (z : V 4) : stamp φ (1, z) = φ z := by
  simp [stamp, dilate]

def maxPad (φ : V 4 → ℝ) (k : ℕ) := sSup (jnorm k (stamp φ) '' pad)

lemma stamp_max (h : ContDiff ℝ ∞ φ) (k : ℕ) {p} (hp : p ∈ pad) :
    jnorm k (stamp φ) p ≤ maxPad φ k := by
  refine le_csSup ?_ ⟨p, hp, rfl⟩
  have c : IsCompact pad := isCompact_Icc.prod (isCompact_closedBall _ _)
  apply c.bddAbove_image
  intro p hp
  exact ((stamp_cd h hp.1).of_le (WithTop.coe_le_coe.mpr le_top)).continuousAt_jnorm.continuousWithinAt

lemma stamp_lip (h : ContDiff ℝ ∞ φ) {a z} (ha : a ∈ band) (hz : z ∈ disk) :
    ‖stamp φ (a, z) - stamp φ (1, z)‖ ≤ maxPad φ 1 * ‖a - 1‖ := by
  have c : Convex ℝ pad := (convex_Icc _ _).prod (convex_closedBall ..)
  have e : ‖(a,z) - (1,z)‖ = ‖a-1‖ := by simp [Prod.norm_def]
  rw [← e]
  apply c.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun p hp => (stamp_cd h hp.1).differentiableAt (by simp)) _
    (mem_pad band_one hz) (mem_pad ha hz)
  intro p hp
  apply le_trans _ (stamp_max h 1 hp)
  exact le_trans (norm_le_jnorm 0 ..) jnorm_fderiv_le

def piece (φ : V 4 → ℝ) (r : ℝ) (A : V 4 → ℝ) (x : V 4) (g : V 4 → E) (z u : V 4) :=
  stamp φ (A z, r⁻¹ • (u - x) + z) • g z

lemma piece_bound (h : ContDiff ℝ ∞ φ)
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) {A : V 4 → ℝ} {g : V 4 → E}
    {x z u : V 4} (hz : z ∈ disk) (ha : A z ∈ band) (hu : u ∈ Metric.ball x r)
    {B : ℝ} (hb : ‖g z‖ ≤ B) (k : ℕ) :
    ContDiffAt ℝ k (piece φ r A x g z) u ∧
    jnorm k (piece φ r A x g z) u ≤ B * ((r⁻¹)^k * maxPad φ k) := by
  let L := r⁻¹ • ContinuousLinearMap.inr ℝ ℝ (V 4)
  let c := (A z, z) - L x
  have affine (v : V 4) : (A z, r⁻¹ • (v-x) + z) = c + L v := by
    change _ = _ - _ + _
    rw [sub_add_eq_add_sub, add_sub_assoc, ← map_sub]
    ext <;> simp [L, add_comm]
  have p : c + L u ∈ pad := by
    rw [← affine]
    refine ⟨ha, mem_closedBall_zero_iff.mpr ((norm_add_le ..).trans ?_)⟩
    rw [norm_smul_of_nonneg (inv_pos.mpr hr).le]
    have : r⁻¹ * ‖u - x‖ < 1 :=
      (inv_mul_lt_one₀ hr).mpr (mem_ball_iff_norm.mp hu)
    linarith only [this, disk_bound hz]
  have d : ContDiffAt ℝ k (fun v => stamp φ (c + v)) (L u) :=
    ((stamp_cd h p.1).of_le (WithTop.coe_le_coe.mpr le_top)).comp _
      (contDiffAt_const.add contDiffAt_id)
  have d' := d.comp u L.contDiff.contDiffAt
  unfold piece
  simp only [affine]
  refine ⟨d'.smul contDiffAt_const, (jnorm_smul_const d' _).trans ?_⟩
  refine mul_le_mul hb ((jnorm_comp_clm L d).trans ?_) (jnorm_nonneg ..)
    ((norm_nonneg _).trans hb)
  rw [jnorm_comp_add_left]
  refine mul_le_mul (pow_le_pow_left₀ (by positivity) ?_ _) (stamp_max h k p)
    (jnorm_nonneg ..) (by positivity)
  refine max_le ((one_le_inv₀ hr).mpr hr') ?_
  unfold L
  rw [norm_smul_of_nonneg (inv_pos.mpr hr).le]
  exact mul_le_of_le_one_right (by positivity) (ContinuousLinearMap.norm_inr_le_one ..)

def GoodRatio (A : V 4 → ℝ) :=
  Continuous A ∧ Set.MapsTo A disk band

lemma good_one : GoodRatio (fun _ => 1) := ⟨continuous_const, fun _ _ => band_one⟩

def plate (φ : V 4 → ℝ) (r : ℝ) (A : V 4 → ℝ) (x : V 4) (g : V 4 → E) (u : V 4) :=
  ∫ z in disk, piece φ r A x g z u

def plateCost (φ : V 4 → ℝ) (k : ℕ) := (volume.real disk) * maxPad φ k

section
variable (h : ContDiff ℝ ∞ φ) {A : V 4 → ℝ} (ha : GoodRatio A)
  {g : V 4 → E} (hg : ContinuousOn g disk)
include h ha hg

lemma piece_int (r : ℝ) (x u : V 4) :
    IntegrableOn (fun z => piece φ r A x g z u) disk := by
  apply ContinuousOn.integrableOn_compact compact_disk
  intro z hz
  refine ContinuousWithinAt.smul ?_ (hg z hz)
  refine ContinuousAt.continuousWithinAt ?_
  exact (stamp_cd h (ha.2 hz)).continuousAt.comp
    ((ha.1.prodMk (continuous_const.add continuous_id)).continuousAt)

variable {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1)
include hr hr'

lemma plate_bound (x : V 4) {B : ℝ} (hb : ∀ z ∈ disk, ‖g z‖ ≤ B) (k : ℕ) :
    ContDiffAt ℝ k (plate φ r A x g) x ∧
    jnorm k (plate φ r A x g) x ≤ plateCost φ k * B * (r⁻¹)^k := by
  let b := B * ((r⁻¹)^k * maxPad φ k)
  have dom : JetDominated (volume.restrict disk) k (piece φ r A x g) x := by
    refine ⟨.of_forall fun u => (piece_int h ha hg r x u).aestronglyMeasurable,
      _, Metric.ball_mem_nhds x hr, fun _ => b,
      integrableOn_const compact_disk.measure_lt_top.ne, ?_⟩
    exact (ae_restrict_mem compact_disk.measurableSet).mono fun z hz u hu =>
      piece_bound h hr hr' hz (ha.2 hz) hu (hb z hz) k
  refine ⟨dom.contDiffAt, dom.jnorm_le.trans ((Real.le_norm_self _).trans ?_)⟩
  have est (z) (hz : z ∈ disk) :
      ‖jnorm k (piece φ r A x g z) x‖ ≤ b := by
    rw [Real.norm_of_nonneg (jnorm_nonneg ..)]
    exact (piece_bound h hr hr' hz (ha.2 hz) (Metric.mem_ball_self hr) (hb z hz) k).2
  apply (norm_setIntegral_le_of_norm_le_const compact_disk.measure_lt_top est).trans
  unfold b plateCost
  exact le_of_eq (by ring)

lemma plate_cd (x : V 4) : ContDiffAt ℝ ∞ (plate φ r A x g) x := by
  obtain ⟨B, hB⟩ := compact_disk.bddAbove_image hg.norm
  exact contDiffAt_infty.mpr fun k =>
    (plate_bound h ha hg hr hr' x (B := B) (fun z hz => hB ⟨z, hz, rfl⟩) k).1

end

/-! ### Applying the disk formula -/

def pull (x : V 4) (r : ℝ) (f : V 4 → E) (z : V 4) := f (x - r • z)

def blur {R : Type} [SMul R E] (φ : V 4 → R) (r : ℝ) (f : V 4 → E) (x : V 4) :=
  ∫ z in disk, φ z • f (x - r • z)

lemma plate_center (φ : V 4 → ℝ) (r : ℝ) (A : V 4 → ℝ) (x : V 4) (g : V 4 → E) :
    plate φ r A x g x = ∫ z in disk, stamp φ (A z, z) • g z := by
  simp [plate, piece]

variable {m : ℕ}

lemma dilate_support (h : IsLowKernel m φ) {r : ℝ} (hr : 0 < r) {v : V 4}
    (hv : dilate φ r v ≠ 0) : ‖v‖ ≤ r * 3 := by
  have b := (h.2.1 _ (right_ne_zero_of_mul hv)).1
  rwa [norm_smul_of_nonneg (inv_pos.mpr hr).le, inv_mul_le_iff₀ hr] at b

def raw (φ : V 4 → ℝ) (s : V 4 → ℝ) (f : V 4 → E) (u : V 4) :=
  ∫ y, dilate φ (s y) (u - y) • f y

def ratio (x : V 4) (r : ℝ) (s : V 4 → ℝ) (z : V 4) :=
  s (x - r • z) / r

lemma raw_germ (h : IsLowKernel m φ) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1)
    {s : V 4 → ℝ} (hs : ∀ y, 0 < s y ∧ s y ≤ 1)
    {x : V 4} (g : ∀ y, ‖y - x‖ ≤ 4 → s y / r ∈ band) (f : V 4 → E) :
    raw φ s f =ᶠ[𝓝 x] plate φ r (ratio x r s) x (pull x r f) := by
  filter_upwards [Metric.ball_mem_nhds x hr] with u hu
  unfold raw plate
  rw [← integral_sub_left_eq_self _ _ x, expand _ hr]
  have van (z) (hz : z ∉ disk) :
      dilate φ (s (x - r • z)) (u - (x - r • z)) = 0 := by
    by_contra nz
    apply hz
    let y := x - r • z
    have uy := dilate_support h (hs y).1 nz
    have yx : ‖y - x‖ ≤ s y * 3 + r := by
      rw [← sub_add_sub_cancel y u x]
      exact (norm_add_le ..).trans (add_le_add ((norm_sub_rev ..).trans_le uy)
        (mem_ball_iff_norm.mp hu).le)
    have sy := (div_le_iff₀ hr).mp (g y (by linarith only [yx, (hs y).2, hr'])).2
    have b : ‖y - x‖ ≤ r * 10 := by linarith only [sy, yx, hr]
    rw [show y - x = -(r • z) by dsimp [y]; abel,
      norm_neg, norm_smul_of_nonneg hr.le] at b
    exact mem_closedBall_zero_iff.mpr ((mul_le_mul_iff_right₀ hr).mp b)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := disk)]
  · apply integral_congr_ae (.of_forall ?_)
    intro z
    dsimp only [piece, pull, stamp, ratio, dilate]
    rw [div_pow, inv_div, div_eq_mul_inv, mul_assoc, ← mul_smul,
      inv_div, div_eq_inv_mul, mul_smul _ r, smul_add, smul_inv_smul₀ hr.ne', sub_add]
  · intro z hz
    rw [van z hz, zero_smul, smul_zero]

lemma blur_germ (h : IsLowKernel m φ) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1)
    (x : V 4) (f : V 4 → E) :
    blur φ r f =ᶠ[𝓝 x] plate φ r (fun _ => 1) x (pull x r f) := by
  have e (y) := raw_germ h hr hr' (s := fun _ => r) (fun _ => ⟨hr, hr'⟩)
    (x := y) (fun _ _ => by rw [div_self hr.ne']; exact band_one) f
  have g (y) : ratio y r (fun _ => r) = fun _ => 1 := funext fun _ => div_self hr.ne'
  simp only [g] at e
  refine EventuallyEq.trans ?_ (e x)
  apply Eventually.of_forall
  intro y
  rw [(e y).eq_of_nhds, plate_center]
  simp only [blur, pull, stamp_one]

/-! ### Lens: a local scale for low pass -/

section
variable [Clock] [Scale]

structure Lens (p c : Hy ℝ) (x : Hy (V 4)) : Prop where
  std : Std YY p
  pos : Ev (0 < p)
  anchor : Alive c
  near : x 0 - c ≲[powb] 1

abbrev radius : Hy (ℝ → ℝ → ℝ) := fun p c => hc c ^ p
abbrev actual : Hy (ℝ → V 4 → ℝ) := fun p x => lowScale p (x 0)
abbrev actualRatio : Hy (ℝ → ℝ → V 4 → V 4 → ℝ) :=
  fun p c x => ratio x (radius p c) (actual p)

end

variable {p c q a : Hy ℝ} {x y z : Hy (V 4)} {f g : Hy (V 4 → E)}

lemma huge_g : Huge YY ↑(giant (YY + 1)) :=
  huge_natCast_iff.mpr (not_std_giant (Nat.lt_succ_self YY))

variable [Clock] [ClockOK]

lemma actual_prop (p : Hy ℝ) :
    Ev (Continuous (actual p) ∧ ∀ y, 0 < actual p y ∧ actual p y ≤ 1) := by
  filter_upwards [ClockOK.hc_smooth, ClockOK.hc_positive, huge_g 1 (.const _)] with i h pos g
  refine ⟨Continuous.min ?_ continuous_const, fun y => ?_⟩
  · exact (h.continuous.comp (continuous_apply _)).rpow_const (fun _ => Or.inl (pos _).ne')
  · exact ⟨lt_min (Real.rpow_pos_of_pos (pos _) _) (inv_pos.mpr (zero_lt_one.trans g)),
      (min_le_right ..).trans (inv_le_one_of_one_le₀ g.le)⟩

variable [Scale]

omit [ClockOK] in
lemma Lens.self (sp : Std YY p) (pp : Ev (0 < p)) (ax : Alive (x 0)) : Lens p (x 0) x :=
  ⟨sp, pp, ax, by simp only [sub_self]; ugrow []⟩

namespace Lens
variable (h : Lens p c x)
include h

lemma alive : Alive (x 0) := h.anchor.shift h.near

omit [ClockOK] in
lemma shift (d : y 0 - x 0 ≲[powb] 1) : Lens p c y :=
  ⟨h.std, h.pos, h.anchor, by simpa only [sub_add_sub_cancel] using d.add h.near⟩

omit [ClockOK] in
lemma mic (d : Mic q x y) : Lens p c y :=
  letI := h.anchor.ok.fact
  h.shift (d.time.lim.mono level_le_powb)

lemma rpos : Ev (0 < radius p c) := by
  have l := h.anchor.late
  let : Scale := ⟨hc c⟩
  exact l.alive.ok.rpow_pos p

lemma rsame : radius p c ≐[sub] hh ^ p :=
  ⟨(h.anchor.same_rpow h.std).1.mono level_le_sub,
    (h.anchor.same_rpow h.std).2.mono level_le_sub⟩

lemma rle : Ev (radius p c ≤ 1) := by
  have e : radius p c ≺[sub] 1 := fun g => h.anchor.ok.strict_rpow h.std h.pos (g.trans h.rsame.1)
  simpa only [abs_one] using e.strict.lt.mono (fun l => (le_abs_self _).trans l.le)

lemma jump {w : Hy (V 4)} (d : ‖z‖ ≲[sub] 1) : Mic p w (w - radius p c • z) := by
  let := h.anchor.ok.fact
  apply Mic.of_pos h.std h.pos
  simp only [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs]
  ugrow [d, h.rsame.1]

lemma jump_disk {w : Hy (V 4)} (d : Ev (z ∈ disk)) : Mic p w (w - radius p c • z) :=
  h.jump (by ugrow [d.mono disk_bound])

lemma small (d : Std TicketLvl a) : a ≲[sub] 1 :=
  d.level_bound.mono h.anchor.ticket_le_sub

lemma uncapped : Ev (actual p x = hc (x 0) ^ p) := by
  have e : hc (x 0) ^ p * giant (YY + 1) ≺[sub] 1 := by
    ugrow [(h.alive.same_rpow h.std).1.mono level_le_sub,
      h.alive.ok.strict_rpow h.std h.pos, h.small (std_g.map (fun n => (n : ℝ)))]
  filter_upwards [e.strict.lt, huge_g.pos] with i t pos
  rw [abs_one] at t
  apply min_eq_left
  rw [← one_div]
  exact (le_div_iff₀ pos).mpr ((le_abs_self _).trans t.le)

lemma tiny : actual p x / radius p c - 1 ≺[powb] 1 := by
  have e : Ev (actual p x / radius p c - 1 = hc (x 0) ^ p / hc c ^ p - 1) :=
    h.uncapped.mono fun eq => by rw [eq]
  ugrow [e, h.anchor.hc_pow_shift h.std h.near]

lemma good : Ev (actual p x / radius p c ∈ band) := by
  have e : actual p x / radius p c - 1 ≺[powb] 1/2 := by ugrow [h.tiny]
  filter_upwards [e.strict.lt] with i l
  rw [abs_of_pos (by norm_num : (0:ℝ) < 1/2), abs_lt] at l
  constructor <;> linarith only [l]

lemma ratio_good : Ev (GoodRatio (actualRatio p c x)) := by
  refine ev_and.mpr ⟨?_, ev_forall.mpr fun z => ev_imp.mpr fun hz =>
    (h.mic (h.jump_disk hz)).good⟩
  filter_upwards [actual_prop p] with i g
  exact (g.1.comp (continuous_const.sub
    ((continuous_const (y := radius p c)).smul continuous_id))).div_const _

lemma raw_formula : Ev (raw lowKernel (actual p) f =ᶠ[𝓝 x]
    plate lowKernel (radius p c) (actualRatio p c x) x (pull x (radius p c) f)) := by
  have e : Ev (∀ y, ‖y - x‖ ≤ 4 → actual p y / radius p c ∈ band) := by
    refine ev_forall.mpr fun y => ev_imp.mpr fun d => (h.shift ?_).good
    have t : Ev (|y 0 - x 0| ≤ 4) := d.mono fun d => (norm_le_pi_norm (y-x) 0).trans d
    ugrow [t]
  filter_upwards [kernel, h.rpos, h.rle, actual_prop p, e] with i k r l g e
  exact raw_germ k r l g.2 e f

omit [NormedSpace ℝ E] in
lemma pull_cont (hf : MicCont p f x) : Ev (ContinuousOn (pull x (radius p c) f) disk) := by
  refine ev_forall.mpr fun z => ev_imp.mpr fun hz => ?_
  filter_upwards [hf _ (h.jump_disk hz)] with i f
  exact (f.comp (f := fun v => x - radius p c • v)
    (continuousAt_const.sub (continuousAt_id.const_smul (radius p c)))).continuousWithinAt

lemma raw_cd (hf : MicCont p f x) : Ev (ContDiffAt ℝ ∞ (raw lowKernel (actual p) f) x) := by
  filter_upwards [kernel, h.ratio_good, h.pull_cont hf, h.rpos, h.rle, h.raw_formula (f := f)]
    with i k a g r l e
  exact (plate_cd k.1 a g r l x).congr_of_eventuallyEq e

lemma low_formula (hf : MicCont p f x) : Ev (low p f =ᶠ[𝓝 x]
    plate lowKernel (radius p c) (actualRatio p c x) x (pull x (radius p c) f)) := by
  have e : Ev (low p f =ᶠ[𝓝 x] raw lowKernel (actual p) f) := by
    unfold low
    let := h.anchor.ok.fact
    exact full_eventually h.std h.alive fun y my =>
      (h.mic my).raw_cd (fun z mz => hf z (my.trans mz))
  exact (e.and h.raw_formula).mono fun g => g.1.trans g.2

lemma blur_formula : Ev (blur lowKernel (radius p c) f =ᶠ[𝓝 x]
    plate lowKernel (radius p c) (fun _ => 1) x (pull x (radius p c) f)) := by
  filter_upwards [kernel, h.rpos, h.rle] with i k r l
  exact blur_germ k r l _ _

/-! ### Bounds -/

lemma low_all (hf : MicCont p f x) {B : Hy ℝ}
    (hb : ∀ y : Hy (V 4), Mic p x y → Ev (‖f y‖ ≤ B)) :
    Ev (∀ j, jnorm j (low p f) x ≤ plateCost lowKernel j * B * (hc c ^ (p * j))⁻¹) := by
  have e : Ev (∀ z ∈ disk, ‖pull x (radius p c) f z‖ ≤ B) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun d => hb _ (h.jump_disk d)
  filter_upwards [kernel, h.ratio_good, h.pull_cont hf, h.rpos, h.rle,
    h.low_formula hf, e, hc_pos c] with i k a g r l eq e pos
  intro j
  rw [jnorm_congr eq, Real.rpow_mul_natCast pos.le, ← inv_pow]
  exact (plate_bound k.1 a g r l x e j).2

lemma plate_typed {A : Hy (V 4 → ℝ)} (ha : Ev (GoodRatio A)) (hf : MicCont p f x)
    (b : ∀ y : Hy (V 4), Mic p x y → ‖f y‖ ≲[sub] hh ^ a) :
    Typed p a (plate lowKernel (radius p c) A x (pull x (radius p c) f)) x := by
  intro k sk
  refine ⟨?_, fun j lj => ?_⟩
  · filter_upwards [kernel, ha, h.pull_cont hf, h.rpos, h.rle] with i K R g r l
    exact contDiffAt_infty.mp (plate_cd K.1 R g r l _) _
  obtain ⟨C, hC, -, e⟩ := sub.uniform (· ∈ disk) (fun z => ‖pull x (radius p c) f z‖)
    (fun _ => hh ^ a) (fun _ hz => b _ (h.jump_disk hz))
  let := h.anchor.ok.fact
  have sj := sk.of_le lj
  have hp := h.small (std_kernel.map₂ (sj.mono YY_le_TicketLvl) plateCost)
  have e' : Ev (‖iteratedFDeriv ℝ j
      (plate lowKernel (radius p c) A x (pull x (radius p c) f)) x‖ ≤
      plateCost lowKernel j * (C * |hh ^ a|) * (radius p c ^ j)⁻¹) := by
    filter_upwards [kernel, ha, h.pull_cont hf, h.rpos, h.rle, e] with i K R g r l e
    rw [← inv_pow]
    exact (iteratedFDeriv_le_jnorm le_rfl).trans
      (plate_bound K.1 R g r l x (fun z hz => (le_abs_self _).trans (e z hz)) j).2
  have rp : Ev (hh ^ (j * p : ℝ) = (hh ^ p)^j) :=
    scaleOk.pos.mono fun g => by rw [mul_comm, Real.rpow_mul_natCast g.le]
  ugrow [e', hp, hC, rp, h.rsame.2.pow_of_closed (sub_powers sj), scaleOk.pos]

lemma low_typed (hf : MicCont p f x)
    (b : ∀ y : Hy (V 4), Mic p x y → ‖f y‖ ≲[sub] hh ^ a) : Typed p a (low p f) x :=
  (h.plate_typed h.ratio_good hf b).congr (h.low_formula hf)

lemma blur_typed (hf : MicCont p f x)
    (b : ∀ y : Hy (V 4), Mic p x y → ‖f y‖ ≲[sub] hh ^ a) :
    Typed p a (blur lowKernel (radius p c) f) x :=
  (h.plate_typed (.of_forall good_one) hf b).congr h.blur_formula

/-! ### Algebra -/

lemma low_congr (hf : MicCont p f x)
    (e : ∀ y : Hy (V 4), Mic p x y → Ev (f y = g y)) :
    Ev (low p f =ᶠ[𝓝 x] low p g) := by
  let := h.anchor.ok.fact
  have hg : MicCont p g x := by
    intro y my
    have ey : Ev (f =ᶠ[𝓝 y] g) := Mic.eventuallyEq (fun z mz => e z (my.trans mz))
    filter_upwards [hf y my, ey] with i cf eq
    exact cf.congr eq
  have e' : Ev (Set.EqOn (pull x (radius p c) f) (pull x (radius p c) g) disk) :=
    ev_forall.mpr fun z => ev_imp.mpr fun hz => e _ (h.jump_disk hz)
  filter_upwards [h.low_formula hf, h.low_formula hg, e'] with i ef eg eq
  refine ef.trans (EventuallyEq.trans (.of_forall ?_) eg.symm)
  intro u
  apply setIntegral_congr_fun compact_disk.measurableSet
  intro z hz
  simp only [piece, eq hz]

lemma low_smul (hf : MicCont p f x) (s : Hy ℝ) :
    Ev (low p (s • f) =ᶠ[𝓝 x] s • low p f) := by
  have hf' : MicCont p (s • f) x := fun y my => (hf y my).mono fun g => g.const_smul _
  filter_upwards [h.low_formula hf, h.low_formula hf'] with i e e'
  filter_upwards [e, e'] with u eu eu'
  rw [Pi.smul_apply, eu', eu, plate, plate, ← integral_smul]
  apply integral_congr_ae (.of_forall ?_)
  intro z
  exact smul_comm ..

lemma low_sub (hf : MicCont p f x) (hg : MicCont p g x) :
    Ev (low p (f - g) =ᶠ[𝓝 x] low p f - low p g) := by
  have d : MicCont p (f - g) x :=
    fun y my => ((hf y my).and (hg y my)).mono fun e => e.1.sub e.2
  filter_upwards [h.low_formula hf, h.low_formula hg, h.low_formula d, kernel,
    h.ratio_good, h.pull_cont hf, h.pull_cont hg] with i ef eg ed k a cf cg
  filter_upwards [ef, eg, ed] with u eu eu' eu''
  rw [Pi.sub_apply, eu, eu', eu'', plate, plate, plate,
    ← integral_sub (piece_int k.1 a cf ..) (piece_int k.1 a cg ..)]
  apply integral_congr_ae (.of_forall ?_)
  intro z
  exact smul_sub ..

lemma max_small (j : ℕ) : maxPad lowKernel j ≲[sub] 1 :=
  h.small (std_kernel.map (fun φ => maxPad φ j))

lemma stamp_small {s : Hy ℝ} (hs : Ev (s ∈ band)) (hz : Ev (z ∈ disk)) :
    ‖stamp lowKernel (s,z)‖ ≲[sub] 1 := by
  have e : Ev (‖stamp lowKernel (s,z)‖ ≤ maxPad lowKernel 0) := by
    filter_upwards [kernel, hs, hz] with i k b d
    exact le_trans (norm_le_jnorm 0 ..) (stamp_max k.1 0 (mem_pad b d))
  ugrow [e, h.max_small 0]

lemma kernel_small (hz : Ev (z ∈ disk)) : ‖lowKernel z‖ ≲[sub] 1 := by
  simpa only [stamp_one] using h.stamp_small (.of_forall band_one) hz

lemma low_reg {u : Hy (ℝ → V 4 → E)}
    (cu : ∀ t : Hy ℝ, Lim t → MicCont p (u t) x)
    (reg : ∀ y : Hy (V 4), Mic p x y → RegularAt a (fun t => u t y)) :
    RegularAt a (fun t => low p (u t) x) := by
  let := h.anchor.ok.fact
  have g : RegularAt (0 + a + 0) (fun t => plate lowKernel (radius p c)
      (actualRatio p c x) x (pull x (radius p c) (u t)) x) := by
    refine .setIntegral ?_ (.of_forall compact_disk.measurableSet)
      (.of_forall compact_disk.measure_lt_top.ne) ?_ ?_
    · intro t ht
      filter_upwards [kernel, h.ratio_good, h.pull_cont (cu t ht)] with i k b g
      exact piece_int k.1 b g ..
    · simpa only [Real.rpow_zero] using h.small (Std.const (volume.real disk))
    · intro z hz
      simp only [piece, sub_self, smul_zero, zero_add (M := V 4)]
      exact (RegularAt.const (a := 0) (by
        simp only [Real.rpow_zero]
        exact h.stamp_small (h.mic (h.jump_disk hz)).good hz)).smul (reg _ (h.jump_disk hz))
  simp only [zero_add, add_zero] at g
  exact g.congr (fun t ht => (h.low_formula (cu t ht)).mono fun e => e.eq_of_nhds.symm)

/-! ### Freezing the scale -/

end Lens

omit [Clock] [ClockOK] in
lemma disk_est {w : Hy ℝ} (hf : ∀ z : Hy (V 4), Ev (z ∈ disk) → ‖f z‖ ≲[sub] w) :
    ‖∫ z in disk, f z‖ ≲[sub] w :=
  .norm_setIntegral (.of_forall compact_disk.measure_lt_top) (fun z hz => by ugrow [hf z hz])

namespace Lens
variable (h : Lens p c x)
include h

lemma stamp_compare (sq : Std YY q) (hz : Ev (z ∈ disk)) :
    ‖stamp lowKernel (actualRatio p c x z, z) - stamp lowKernel (1,z)‖ ≲[sub] hh ^ q := by
  let := h.anchor.ok.fact
  let s : Hy ℝ := actualRatio p c x z
  have d : s - 1 ≲[sub] hh ^ q := scaleOk.negl_iff.mp (h.mic (h.jump_disk hz)).tiny _ sq
  have e : Ev (‖stamp lowKernel (s,z) - stamp lowKernel (1,z)‖ ≤
      maxPad lowKernel 1 * |s - 1|) := by
    filter_upwards [kernel, hz, h.ratio_good] with i k z b
    exact stamp_lip k.1 (b.2 z) z
  change ‖stamp lowKernel (s,z) - stamp lowKernel (1,z)‖ ≲[sub] hh ^ q
  ugrow [e, d, h.max_small 1]

lemma freeze (sq : Std YY q) (hf : MicCont p f x)
    (b : ∀ y : Hy (V 4), Mic p x y → ‖f y‖ ≲[powb] hh ^ a) :
    ‖low p f x - blur lowKernel (radius p c) f x‖ ≲[sub] hh ^ (a + q) := by
  let := h.anchor.ok.fact
  let diff : Hy (V 4 → E) := fun z =>
    (stamp lowKernel (actualRatio p c x z, z) - stamp lowKernel (1,z)) • f (x - radius p c • z)
  have e : Ev (low p f x - blur lowKernel (radius p c) f x = ∫ z in disk, diff z) := by
    filter_upwards [kernel, h.pull_cont hf, h.ratio_good, h.low_formula hf,
      h.blur_formula (f := f)] with i k g s e e'
    rw [e.eq_of_nhds, e'.eq_of_nhds, plate, plate,
      ← integral_sub (piece_int k.1 s g ..) (piece_int k.1 good_one g ..)]
    simp only [piece, sub_self, smul_zero, zero_add, diff, pull, sub_smul]
  refine (Budget.Bound.of_le (.of_forall (norm_nonneg _))
    (e.mono fun g => (congrArg norm g).le)).trans (disk_est ?_)
  intro z hz
  dsimp only [diff]
  simp only [norm_smul]
  have n : ‖stamp lowKernel (actualRatio p c x z, z) - stamp lowKernel (1,z)‖ ≺[powb] 1 :=
    scaleOk.negl_iff.mpr fun _ s => h.stamp_compare s hz
  refine Budget.StrictBound.bound (fun bad => ?_)
  have bad' := bad.mono sub_le_powb
  apply n
  ugrow [bad', b _ (h.jump_disk hz), (scaleOk.powb_rpow sq).2, scaleOk.pos]

lemma freeze_typed (sq : Std YY q) (hf : MicCont p f x)
    (b : ∀ y : Hy (V 4), Mic p x y → ‖f y‖ ≲[sub] hh ^ a) :
    Typed p (a + q) (low p f - blur lowKernel (radius p c) f) x := by
  let := h.anchor.ok.fact
  let g : Hy (V 4 → E) := low p f - blur lowKernel (radius p c) f
  have both (y : Hy (V 4)) (my : Mic p x y) :
      Typed p a g y ∧ ‖g y‖ ≲[sub] hh ^ (a + q) :=
    let c : MicCont p f y := fun z mz => hf z (my.trans mz)
    let d := fun (z : Hy (V 4)) mz => b z (my.trans mz)
    let l := h.mic my
    ⟨(l.low_typed c d).sub (l.blur_typed c d), l.freeze sq c (fun z mz => (d z mz).mono sub_le_powb)⟩
  have sharpen : Typed p q (fun y => hh ^ (-a) • g y) x := by
    refine typed_sharpen (.const 0) sq (h.pos.mono le_of_lt) ?_ ?_
    · exact fun y m => ((both y m).1.const_smul_cost .rfl).congr_cost
        (.of_forall (neg_add_cancel _))
    · intro y m
      simp only [norm_smul, Real.norm_eq_abs]
      ugrow [(both y m).2, scaleOk.pos]
  change Typed p (a + q) g x
  refine (sharpen.const_smul_cost .rfl).congr ?_
  filter_upwards [scaleOk.pos, scaleOk.rpow_pos a] with i hp rp
  exact .of_forall (fun y => by dsimp only; rw [Real.rpow_neg hp.le, smul_inv_smul₀ rp.ne'])

end Lens

end LowProof
end

section
namespace LowProof

open Ultra Param Filter MeasureTheory Function
open scoped ContDiff Topology FastInstances FastInstances.Normed

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Vanishing moments and Taylor remainder -/

section
open SmoothBranching.Taylor
variable [CompleteSpace E] {m k : ℕ} {φ : V 4 → ℝ}

lemma moment_cut (h : IsLowKernel m φ) (hk : k ≤ m)
    (f : V 4 → E) (r : ℝ) :
    (∫ z in disk, φ z • cut k f (r • z)) = f 0 := by
  let g (j) (z : V 4) := SmoothBranching.Taylor.piece j f (r • z)
  have c (j) : Continuous (g j) :=
    isHom_piece.differentiable.continuous.comp (continuous_id.const_smul r)
  have mom (j) (le : j ≤ m) :
      (∫ z in disk, φ z • g j z) = g j 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · refine h.2.2 E j le _ (c j) (fun s z => ?_)
      unfold g
      rw [smul_comm]
      exact isHom_piece.scale ..
    · intro z hz
      have e : φ z = 0 := by
        by_contra ne
        exact hz (mem_closedBall_zero_iff.mpr ((h.2.1 z ne).1.trans (by norm_num)))
      rw [e, zero_smul]
  have e : (∑ j ∈ Finset.range (k+1), g j 0) = f 0 := by
    unfold g
    rw [← cut_sum, smul_zero, cut_at_zero]
  simp only [cut_sum, Finset.smul_sum]
  rw [integral_finsetSum, ← e]
  · exact Finset.sum_congr rfl fun j hj =>
      mom j ((Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans hk)
  · exact fun j _ =>
      (h.1.continuous.smul (c j)).continuousOn.integrableOn_compact compact_disk

lemma moment_error (h : IsLowKernel m φ) (hk : k ≤ m)
    {f : V 4 → E} {r B : ℝ}
    (hf : ∀ z ∈ disk, ContDiffAt ℝ k f (r • z))
    (hb : ∀ z ∈ disk, ‖iteratedFDeriv ℝ k f (r • z)‖ ≤ B) :
    ‖(∫ z in disk, φ z • f (r • z)) - f 0‖ ≤
      maxPad φ 0 * (2 * B * (|r| * 10)^k) * volume.real disk := by
  rw [← moment_cut h (show k - 1 ≤ m from (Nat.sub_le ..).trans hk) f r,
    ← integral_sub]
  · apply norm_setIntegral_le_of_norm_le_const compact_disk.measure_lt_top
    intro z hz
    rw [← smul_sub, norm_smul]
    have v : ‖φ z‖ ≤ maxPad φ 0 := by
      rw [← stamp_one φ z]
      exact (norm_le_jnorm 0 ..).trans (stamp_max h.1 0 (mem_pad band_one hz))
    refine mul_le_mul v ?_ (norm_nonneg _) ((norm_nonneg _).trans v)
    have d : (0 : V 4) ∈ disk := mem_closedBall_zero_iff.mpr (by norm_num)
    cases k with
    | zero =>
        simp only [norm_iteratedFDeriv_zero] at hb
        rw [pow_zero, mul_one, Nat.zero_sub, cut_zero, two_mul]
        exact (norm_sub_le ..).trans (add_le_add (hb z hz) (by simpa using hb 0 d))
    | succ k =>
        have mem (t) (ht : t ∈ Set.Icc (0:ℝ) 1) : t • z ∈ disk := by
          apply mem_closedBall_zero_iff.mpr
          rw [norm_smul_of_nonneg ht.1]
          exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (disk_bound hz)
        refine (norm_sub_cut_le (n := k)
          (fun t ht => by rw [smul_comm]; exact hf _ (mem t ht))
          (C := B) (fun t ht => by rw [smul_comm]; exact hb _ (mem t ht))).trans ?_
        have bp := (norm_nonneg _).trans (hb z hz)
        refine (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos _)).trans ?_
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (by linarith only [bp]) (pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_left (disk_bound hz) (abs_nonneg _)) _) (by positivity)
          (by positivity)
  · apply ContinuousOn.integrableOn_compact compact_disk
    refine h.1.continuous.continuousOn.smul (fun z hz => ?_)
    exact ((hf z hz).continuousAt.comp (f := (r • ·)) (continuousAt_id.const_smul r)).continuousWithinAt
  · apply ContinuousOn.integrableOn_compact compact_disk
    exact (h.1.continuous.smul
      (isPoly_cut.differentiable.continuous.comp (continuous_id.const_smul r))).continuousOn

lemma blur_value_le (h : IsLowKernel m φ) (hk : k ≤ m)
    {f : V 4 → E} {x : V 4} {r B : ℝ}
    (hf : ∀ z ∈ disk, ContDiffAt ℝ k f (x - r • z))
    (hb : ∀ z ∈ disk, ‖iteratedFDeriv ℝ k f (x - r • z)‖ ≤ B) :
    ‖blur φ r f x - f x‖ ≤
      maxPad φ 0 * (2 * B * (|r| * 10)^k) * volume.real disk := by
  have e := moment_error h hk (f := fun y => f (x+y)) (r := -r) (B := B)
    (fun z hz => by
      apply ContDiffAt.comp _ _ (contDiffAt_const.add contDiffAt_id)
      simpa [sub_eq_add_neg] using hf z hz)
    (fun z hz => by
      rw [iteratedFDeriv_comp_add_left, neg_smul, ← sub_eq_add_neg]
      exact hb z hz)
  simpa only [blur, neg_smul, sub_eq_add_neg, add_zero, abs_neg] using e

end

variable {R : Type} [NontriviallyNormedField R] [NormedAlgebra ℝ R]
  [NormedSpace R E] [IsScalarTower ℝ R E]

lemma blur_deriv {k : ℕ} {φ : V 4 → R} (h : ContDiff ℝ ∞ φ)
    {f : V 4 → E} {x : V 4} {r : ℝ}
    (hf : ∀ z ∈ disk, ContDiffAt ℝ k f (x - r • z)) :
    ContDiffAt ℝ k (blur φ r f) x ∧
    iteratedFDeriv ℝ k (blur φ r f) x =
      ∫ z in disk, φ z • iteratedFDeriv ℝ k f (x - r • z) := by
  have d (z) (hz : z ∈ disk) :
      ContDiffAt ℝ k (fun p : V 4 × V 4 => φ p.2 • f (p.1 - r • p.2)) (x,z) := by
    refine ((contDiffAt_infty.mp h.contDiffAt k).comp _ contDiffAt_snd).smul ?_
    exact (hf z hz).comp (x,z) (f := fun p => p.1 - r • p.2)
      (contDiffAt_fst.sub (contDiffAt_snd.const_smul r))
  unfold blur
  refine ⟨contDiffAt_setIntegral_compact compact_disk d (by simp), ?_⟩
  rw [iteratedFDeriv_setIntegral_compact compact_disk d]
  apply setIntegral_congr_fun compact_disk.measurableSet
  intro z hz
  have e : ContDiffAt ℝ k (fun y => f (y - r • z)) x :=
    (hf z hz).comp x (contDiffAt_id.sub contDiffAt_const)
  dsimp only
  refine (iteratedFDeriv_const_smul_apply (a := φ z) e).trans ?_
  simp only [sub_eq_add_neg, iteratedFDeriv_comp_add_right]

variable [Clock] [ClockOK] [Scale] {p c q r a : Hy ℝ} {x y : Hy (V 4)}
  {k : Hy ℕ} {f : Hy (V 4 → E)}

namespace Lens
variable (h : Lens p c x)
include h

omit [ClockOK] in
lemma reach (hr : r ≲[sub] hh ^ p) {z : Hy (V 4)} (hz : Ev (z ∈ disk)) :
    Mic p y (y - r • z) := by
  let := h.anchor.ok.fact
  apply Mic.of_pos h.std h.pos
  simp only [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs]
  ugrow [hr, hz.mono disk_bound]

omit [ClockOK] in
lemma blur_jet_any (hr : r ≲[sub] hh ^ p)
    {φ : Hy (V 4 → R)} (dφ : Ev (ContDiff ℝ ∞ φ))
    (bφ : ∀ z : Hy (V 4), Ev (z ∈ disk) → ‖φ z‖ ≲[sub] 1)
    (hf : ∀ u : Hy (V 4), Mic p y u → Jet k q a f u) :
    Jet k q a (blur φ r f) y := by
  have eqn (j : Hy ℕ) (lj : Ev (j ≤ k)) : Ev
      (ContDiffAt ℝ j (blur φ r f) y ∧
        ‖iteratedFDeriv ℝ j (blur φ r f) y‖ ≤
          ‖∫ z in disk, ‖φ z‖ * ‖iteratedFDeriv ℝ j f (y - r • z)‖‖) := by
    have cd : Ev (∀ z ∈ disk, ContDiffAt ℝ j f (y - r • z)) :=
      ev_forall.mpr fun _ => ev_imp.mpr fun hz => ((hf _ (h.reach hr hz)).of_le lj).cd
    filter_upwards [dφ, cd] with i k g
    refine ⟨(blur_deriv k g).1, ?_⟩
    rw [(blur_deriv k g).2]
    apply le_trans _ (Real.le_norm_self _)
    simpa only [norm_smul] using norm_integral_le_integral_norm
      (μ := volume.restrict disk) (fun z => φ z • iteratedFDeriv ℝ j f (y - r • z))
  refine ⟨(eqn k (.of_forall le_rfl)).mono And.left, fun j lj => ?_⟩
  refine (Budget.Bound.of_le (.of_forall (norm_nonneg _)) ((eqn j lj).mono And.right)).trans
    (disk_est ?_)
  intro z hz
  simp only [Real.norm_eq_abs]
  ugrow [bφ z hz, (hf _ (h.reach hr hz)).iter lj]

lemma blur_jet (hr : r ≲[sub] hh ^ p)
    (hf : ∀ u : Hy (V 4), Mic p y u → Jet k q a f u) :
    Jet k q a (blur lowKernel r f) y :=
  h.blur_jet_any hr (kernel.mono And.left) (fun _ => h.kernel_small) hf

variable [CompleteSpace E]

lemma blur_value (hr : r ≲[sub] hh ^ p) (sk : Std YY k)
    (hf : ∀ u : Hy (V 4), Mic p y u → Jet k q a f u) :
    ‖blur lowKernel r f y - f y‖ ≲[sub] hh ^ (a + k * (p - q)) := by
  let := h.anchor.ok.fact
  obtain ⟨C, hC, -, e⟩ := sub.uniform (· ∈ disk)
    (fun z => ‖iteratedFDeriv ℝ k f (y - r • z)‖) (fun _ => hh ^ (a - k * q))
    (fun _ hz => (hf _ (h.reach hr hz)).iter (.of_forall le_rfl))
  have cd : Ev (∀ z ∈ disk, ContDiffAt ℝ k f (y - r • z)) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hz => (hf _ (h.reach hr hz)).cd
  have e' : Ev (‖blur lowKernel r f y - f y‖ ≤ maxPad lowKernel 0 *
      (2 * (C * |hh ^ (a - k*q)|) * (|r| * 10)^k) * volume.real disk) := by
    filter_upwards [kernel, huge_g ↑k (sk.map _), cd, e] with i K l g b
    exact blur_value_le K ((Nat.cast_lt.mp l).le) g (fun z hz => (le_abs_self _).trans (b z hz))
  have t : |r| * 10 ≲[sub] hh ^ p := by ugrow [hr]
  have rp : Ev ((hh ^ p)^k = hh ^ (k * p : ℝ)) :=
    scaleOk.pos.mono fun g => by rw [mul_comm, Real.rpow_mul_natCast g.le]
  simp only [mul_sub]
  ugrow [e', h.max_small 0, hC, t.pow_of_closed (sub_powers sk), rp, scaleOk.pos]

lemma blur_error (hr : r ≲[sub] hh ^ p) (sk : Std YY k)
    (hf : ∀ u : Hy (V 4), Mic p y u → Jet k q a f u) :
    Jet k p (a + k * (p - q)) (blur lowKernel r f - f) y :=
  letI := h.anchor.ok.fact
  jet_interp sk (h.pos.mono le_of_lt)
    (fun _ m => (h.blur_jet hr (fun z n => hf z (m.trans n))).sub (hf _ m))
    (fun _ m => h.blur_value hr sk (fun z n => hf z (m.trans n)))
    (.of_forall (by intro; exact le_of_eq (by ring)))

lemma low_error (sk : Std YY k) (sq : Std YY q)
    (hf : ∀ y : Hy (V 4), Mic p x y → Jet k q a f y) :
    Jet k p (a + k * (p - q)) (low p f - f) x := by
  let := h.anchor.ok.fact
  have cf : MicCont p f x := fun _ m => (hf _ m).cd.mono (fun g => g.continuousAt)
  have s : Std YY ((k : ℝ) * (p - q)) := by ustd [sk, h.std, sq]
  simpa only [Pi.sub_apply, sub_add_sub_cancel] using!
    (h.freeze_typed s cf (fun _ m => (hf _ m).val) k sk).add (h.blur_error h.rsame.1 sk hf)

end Lens

end LowProof
end

/-!
### Low pass and detectors

At frozen scale, the adjoint simply blurs the modulated mask.
This both witnesses detections in the original signal and verifies
faithfulness below cutoff.
-/

section
namespace LowProof

open Ultra Param Filter MeasureTheory Micro
open scoped ContDiff Topology FastInstances FastInstances.Normed

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {𝕜 : Type} [RCLike 𝕜] [NormedAlgebra 𝕜 ℂ] [NormedSpace 𝕜 E]

lemma pairing {φ : V 4 → ℝ} (hφ : Continuous φ) (r : ℝ) {M : V 4 → ℂ} (hM : Continuous M)
    {s : Set (V 4)} (hs : IsCompact s) (supp : ∀ y ∉ s, M y = 0)
    {f : V 4 → E} (hf : ∀ y ∈ s, ∀ z ∈ disk, ContinuousAt f (y - r • z)) (m : E →L[𝕜] ℂ) :
    (∫ y, M y * m (blur φ r f y)) =
    ∫ y, blur φ (-r) M y * m (f y) := by
  let F (y z) := M y * m (φ z • f (y - r • z))
  have swap (t : ℝ) :
      (∫ y, ∫ z in disk, F (y + t • z) z) = ∫ z in disk, ∫ y, F y z := by
    rw [integral_integral_swap]
    · exact integral_congr_ae (.of_forall fun z =>
        integral_add_right_eq_self (fun y => F y z) (t • z))
    · let K := (fun p => (p.1 - t • p.2, p.2)) '' (s ×ˢ disk)
      have hc : ContinuousOn (fun p => F (p.1 + t • p.2) p.2) K := by
        rintro _ ⟨⟨y,z⟩, ⟨hy,hz⟩, rfl⟩
        apply ContinuousAt.continuousWithinAt
        unfold F
        have a : ContinuousAt f (y - t • z + t • z - r • z) := by
          rw [sub_add_cancel]
          exact hf y hy z hz
        fun_prop
      rw [← Measure.restrict_univ (μ := volume), Measure.prod_restrict]
      rw [Measure.restrict_univ]
      apply (hc.integrableOn_compact ((hs.prod compact_disk).image
        (by fun_prop))).of_forall_sdiff_eq_zero
          (MeasurableSet.univ.prod compact_disk.measurableSet)
      rintro ⟨y,z⟩ ⟨⟨-,hz⟩, hk⟩
      have e : y + t • z ∉ s := fun h =>
        hk ⟨(_, z), ⟨h,hz⟩, Prod.ext (add_sub_cancel_right ..) rfl⟩
      simp only [F, supp _ e, zero_mul]
  refine Eq.trans ?_ (Eq.trans ((swap 0).trans (swap r).symm) ?_)
  · apply integral_congr_ae
    refine .of_forall fun y => ?_
    simp only [blur, F, zero_smul, add_zero, integral_const_mul]
    by_cases hy : y ∈ s
    · rw [m.integral_comp_comm]
      apply ContinuousOn.integrableOn_compact compact_disk
      intro z hz
      apply ContinuousAt.continuousWithinAt
      have := hf y hy z hz
      fun_prop
    · rw [supp _ hy, zero_mul, zero_mul]
  · apply integral_congr_ae
    refine .of_forall fun y => ?_
    dsimp only
    rw [blur, ← integral_mul_const]
    apply integral_congr_ae
    refine .of_forall fun z => ?_
    dsimp only [F]
    rw [add_sub_cancel_right, neg_smul, sub_neg_eq_add, map_real_smul m m.continuous]
    rw [mul_smul_comm, smul_mul_assoc]

def packet (χ : V 4 → ℂ) (k : V 4) (y : V 4) := cis (-(k ⬝ᵥ y)) * χ y

def adj (φ : V 4 → ℝ) (r : ℝ) (χ : V 4 → ℂ) (k : V 4) :=
  blur (fun z => φ z • cis (-(k ⬝ᵥ (r • z)))) (-r) χ

lemma packet_adj (φ : V 4 → ℝ) (r : ℝ) (χ : V 4 → ℂ) (k : V 4) (y : V 4) :
    packet (adj φ r χ k) k y = blur φ (-r) (packet χ k) y := by
  rw [packet, adj, blur, blur, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun z => ?_)
  dsimp only
  rw [packet, neg_smul, sub_neg_eq_add, dotProduct_add, neg_add, cis_add, smul_eq_mul,
    ← smul_mul_assoc, ← mul_assoc, mul_smul_comm]

variable [Clock] [ClockOK] [Scale] {p c r a : Hy ℝ} {x k : Hy (V 4)} {f : Hy (V 4 → E)}
  {m : Hy (E →L[𝕜] ℂ)} {χ : Hy (V 4 → ℂ)}

namespace Lens
variable (h : Lens p c x)
include h

local notation "ρ" => radius p c

omit [CompleteSpace E] in
lemma blur_cont (rp : Ev (r ≤ p)) (hf : MicCont r f x) :
    MicCont r (blur lowKernel ρ f) x := by
  let := h.anchor.ok.fact
  intro y my
  have g := h.mic my
  have cf : MicCont p f y := fun z n => hf z (my.trans (n.mono rp))
  filter_upwards [kernel, g.pull_cont cf, h.rpos, h.rle, g.blur_formula (f := f)]
    with i k cf pos le e
  exact (plate_cd k.1 good_one cf pos le y).continuousAt.congr e.symm

lemma nr : -ρ ≲[sub] hh ^ p := by ugrow [h.rsame.1]

lemma adj_mask (rp : Ev (r ≤ p)) (hm : WFMask r x χ) :
    WFMask r x (adj lowKernel ρ χ k) := by
  let := h.anchor.ok.fact
  constructor
  · intro y j sj
    refine h.blur_jet_any h.nr ?_ ?_ (fun u _ => hm.1 u j sj)
    · filter_upwards [kernel] with i K
      exact K.1.smul (contDiff_cis.comp (by unfold dotProduct; fun_prop))
    · intro z hz
      simpa only [norm_smul, norm_cis, mul_one] using h.kernel_small hz
  · intro y hy
    by_contra n
    have z : Ev (∀ z ∈ disk, χ (y - -ρ • z) = 0) := by
      refine ev_forall.mpr fun z => ev_imp.mpr fun hz => ?_
      by_contra bad
      exact n ((hm.2 _ (ev_not.mpr bad)).trans ((h.reach h.nr hz).mono rp).symm)
    apply (ev_not.mp hy)
    filter_upwards [z] with i zero
    unfold adj blur
    rw [setIntegral_eq_zero_of_forall_eq_zero]
    intro z hz
    rw [zero z hz, smul_zero]

lemma detect (rp : Ev (r ≤ p)) (hm : WFMask r x χ) (hf : MicCont r f x) :
    Ev (detector m χ k (blur lowKernel ρ f) = detector m (adj lowKernel ρ χ k) k f) := by
  let := h.anchor.ok.fact
  have g : Ev (∀ y ∈ tsupport χ, ∀ z ∈ disk, ContinuousAt f (y - ρ • z)) :=
    ev_forall.mpr fun y => ev_imp.mpr fun hy => ev_forall.mpr fun z => ev_imp.mpr fun hz =>
      hf _ ((hm.micSupp.tsupport y hy).trans ((h.jump_disk hz).mono rp))
  filter_upwards [kernel, hm.continuous, hm.hasCompactSupport, g,
    hm.probe_eq_integral ((h.blur_cont rp hf).clm_comp m) k,
    (h.adj_mask (k := k) rp hm).probe_eq_integral (hf.clm_comp m) k]
    with i K c s g e e'
  rw [detector_apply, detector_apply, e, e']
  simp only [← mul_assoc]
  change (∫ y, packet χ k y * _) = ∫ y, packet (adj lowKernel ρ χ k) k y * _
  simp only [packet_adj]
  refine pairing K.1.continuous _ ?_ s ?_ g m
  · unfold packet cis dotProduct
    fun_prop
  · intro y hy
    rw [packet, image_eq_zero_of_notMem_tsupport hy, mul_zero]

lemma quiet (sr : Std YY r) (rp : Ev (r < p)) (hm : WFMask r x χ)
    (hk : ‖k‖ ≺[sub] hh ^ (-p)) (y : Hy (V 4)) :
    ‖packet (adj lowKernel ρ χ k) k y - packet χ k y‖ ≺[powb] 1 := by
  let := h.anchor.ok.fact
  obtain ⟨ε, sε, pε, he⟩ := scaleOk.strict_iff.mp hk
  let q : Hy ℝ := max r (p - ε)
  have qp : Ev (q < p) := (rp.and pε).mono fun ⟨u,v⟩ =>
    max_lt u (sub_lt_self _ v)
  have kc : ‖k‖ ≲[sub] hh ^ (-q) :=
    (Budget.Bound.of_le (.of_forall (norm_nonneg _))
      (he.mono fun l => (le_abs_self _).trans l.le)).trans
      (scaleOk.rpow_le (.of_forall (by
        intro
        have : p - ε ≤ q := le_max_right ..
        linarith only [this])))
  have ty (w : Hy (V 4)) : Typed q 0 (packet χ k) w := by
    have ct : Typed q 0 (fun y => cis (-(k ⬝ᵥ y))) w := by
      let m : V 4 →L[ℝ] V 4 →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
        (LinearMap.toContinuousLinearMap.toLinearMap.comp (dotProductBilin ℝ ℝ))
      apply Typed.cis
      have e := ((Typed.const (p := q) (x := w) kc).bilinear m Typed.id_sub).neg
      change Typed q _ (fun y => -(k ⬝ᵥ (y - w))) w at e
      simpa only [dotProduct_add, dotProduct_neg, sub_eq_add_neg, neg_add, neg_neg,
        neg_add_cancel] using e
    have m : Typed q 0 χ w :=
      (hm.1 w).mono (.of_forall (le_max_left ..)) (.of_forall le_rfl)
    simpa only [add_zero] using! ct.mul m
  simp only [packet_adj]
  refine scaleOk.negl_iff.mpr fun a sa => ?_
  let j : Hy ℕ := ⌈a / (p - q)⌉₊
  have sj : Std YY j := by unfold j q; ustd [sa,h.std,sr,sε]
  refine (h.blur_value h.nr sj (fun z _ => ty z _ sj)).trans (scaleOk.rpow_le ?_)
  filter_upwards [qp] with i q
  rw [zero_add]
  exact (div_le_iff₀ (sub_pos.mpr q)).mp (Nat.le_ceil _)

omit [CompleteSpace E] in
lemma tiny_freeze (rp : Ev (r ≤ p)) (hf : MicMod r f x) (y : Hy (V 4)) (my : Mic r x y) :
    ‖low p f y - blur lowKernel ρ f y‖ ≺[powb] 1 := by
  let := h.anchor.ok.fact
  refine scaleOk.negl_iff.mpr fun a sa => ?_
  have cf : MicCont p f y := fun z n => hf.1 z (my.trans (n.mono rp))
  simpa only [zero_add] using (h.mic my).freeze (a := 0) sa cf (fun z n => by
    simpa only [Real.rpow_zero] using hf.2 z (my.trans (n.mono rp)))

lemma found (g : FoundK 𝕜 r (low p f) x k a)
    (sr : Std YY r) (rp : Ev (r ≤ p)) (sa : Std YY a) (hf : MicMod r f x) :
    FoundK 𝕜 r f x k a := by
  have cl : MicCont r (low p f) x :=
    fun _ _ => (low_cd p f).mono fun z => z.continuous.continuousAt
  obtain ⟨m,b,χ,d,w⟩ := foundK_iff_detector.mp
    (g.of_tiny h.anchor.ok sr sa cl (h.blur_cont rp hf.1) (h.tiny_freeze rp hf))
  exact foundK_iff_detector.mpr ⟨m,b,_, h.adj_mask (k := k) rp d, w.trans
    (.of_ev_eq ((h.detect rp d hf.1).mono (congrArg norm)))⟩

lemma not_error (sr : Std YY r) (rp : Ev (r < p)) (sa : Std YY a) (hf : MicMod r f x)
    (hk : ‖k‖ ≺[sub] hh ^ (-p)) :
    ¬ FoundK 𝕜 r (low p f - f) x k a := by
  let := h.anchor.ok.fact
  intro g
  have le := rp.mono le_of_lt
  have b : FoundK 𝕜 r (blur lowKernel ρ f - f) x k a := by
    refine g.of_tiny scaleOk sr sa (fun y my => ?_) (fun y my => ?_) (fun y my => ?_)
    · filter_upwards [low_cd p f, hf.1 y my] with i l cf
      exact l.continuous.continuousAt.sub cf
    · filter_upwards [h.blur_cont le hf.1 y my, hf.1 y my] with i l cf
      exact l.sub cf
    · simpa only [Pi.sub_apply, sub_sub_sub_cancel_right] using h.tiny_freeze le hf y my
  obtain ⟨m, bm, χ, d, w⟩ := foundK_iff_detector.mp b
  let χ' : Hy (V 4 → ℂ) := adj lowKernel ρ χ k
  have d' : WFMask r x χ' := h.adj_mask le d
  let F : Hy (V 4 → ℂ) := fun y => (packet χ' k y - packet χ k y) * m (f y)
  have e : Ev (detector m χ k (blur lowKernel ρ f - f) = ∫ y, F y) := by
    have cf := hf.1.clm_comp m
    filter_upwards [h.detect (m := m) (k := k) le d hf.1,
      d.probe_eq_integral cf k, d'.probe_eq_integral cf k,
      d.integrable cf k, d'.integrable cf k] with i e z z' u u'
    rw [map_sub, e, detector_apply, detector_apply, z, z', ← integral_sub u' u]
    simp only [F, packet, sub_mul, mul_assoc]
  have s : MicSupp r x F := by
    intro y hy
    by_contra ny
    apply ev_not.mp hy
    filter_upwards [d.micSupp.zero_nhds ny, d'.micSupp.zero_nhds ny] with i e e'
    simp only [F, packet, e.eq_of_nhds, e'.eq_of_nhds, sub_self, zero_mul]
  obtain ⟨y,my,v⟩ := s.integral_witness scaleOk
  have pay := (w.trans ((Budget.Bound.of_ev_eq (e.mono (congrArg norm))).trans v)).mono
    sub_le_powb
  simp only [F, norm_mul] at pay
  apply h.quiet sr rp d hk y
  have vs : Std YY (((4 : ℕ):ℝ) * r) := by ustd [sr]
  have vm : Ev (‖m (f y)‖ ≤ ‖m‖ * ‖f y‖) := .of_forall (m.le_opNorm _)
  ugrow [pay, vm, hf.2 y my, bm.mono sub_le_powb, (scaleOk.powb_rpow sa).2,
    (scaleOk.powb_rpow vs).1]

lemma low_at : LowAt p x E where
  ok := h.anchor.ok
  typed := h.low_typed
  regular := h.low_reg
  congr := h.low_congr
  sub := h.low_sub
  smul s hf := h.low_smul hf s
  jet_error sk sq _ := h.low_error sk sq
  found g sr _ := h.found g sr
  not_found_error sr _ := h.not_error sr

end Lens

end LowProof
end

open CPU CPU.LowProof

public section

theorem cbLow : CbLow where
  low_at sp pp ax := (Lens.self sp pp ax).low_at
  low_all_orders _ := by
    intro _ _ _ _ _ _ sp pp
    exact ⟨plateCost lowKernel, fun _ _ _ ax hf => (Lens.self sp pp ax).low_all hf⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.cbLow

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU
