module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GraphSpeed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.Profile
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Radial gap conormal and Hamilton lift

* `hamilton_identity`: Along an optimizing velocity, the derivative
  of the gap conormal satisfies the Hamilton frequency equation,
  with a scalar multiple of the conormal given by the radial rate,
  and with an error term: the differential of the speed on the front.
  This pointwise identity only requires vanishing of speed at the point.
* `periodic_hamilton`: hence a periodic angular orbit on a speed-zero
  graph has a periodic covector lift solving the Hamilton equations
  modulo constant frequency drift, at precisely the rate given by
  integrating `alpha`. Cf. Hb1 and counting transport in Aj.

Everything here is intrinsic to Cartesian coordinates; we do not need
smoothness of a global optical function. The key device is a local null
extension of the covector, obtained by adjusting its time component.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph

set_option autoImplicit false

noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter Function RadGraph
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise

open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-- Graph gap conormal with sign chosen for a future-pointing
covector on outflow null fronts (so nonpositive on the future). -/
@[expose] public def conormal (h : RadGraph) (p : V 4) : V 4 :=
  grad (-h.gap) p

variable {h : RadGraph} {g : V 4 → Mat 4 4} {p : V 4} {q : ℝ × V 3}

public lemma conormal_apply (h : RadGraph) (p : V 4) (i : Fin 4) :
    conormal h p i = -pd i h.gap p := by
  simp only [conormal, grad, pd, fderiv_neg, neg_apply]

public lemma conormal_dot (h : RadGraph) (p v : V 4) :
    conormal h p ⬝ᵥ v = -fderiv ℝ h.gap p v := by
  rw [dotProduct_comm, dotProduct, fderiv_apply_eq_sum_pd]
  simp only [conormal_apply, mul_neg, Finset.sum_neg_distrib, smul_eq_mul]

public lemma conormal_eq (hx : rad q.2 = 1) {r : ℝ} (hr : 0 < r)
    (hd : DifferentiableAt ℝ h.r q) :
    conormal h (place q r) = -normal q.2 r (fderiv ℝ h.r q) := by
  funext i
  have he := normal_gap hx hr hd (Pi.single i 1)
  rw [dotProduct_single_one] at he
  rw [conormal_apply, Pi.neg_apply, he]
  rfl

lemma grad_cd {f : V 4 → ℝ} (hf : ContDiffAt ℝ 2 f p) : ContDiffAt ℝ 1 (grad f) p := by
  refine contDiffAt_pi.mpr fun i => ?_
  exact hf.pd i (by decide)

lemma grad_comm {f : V 4 → ℝ} (hf : ContDiffAt ℝ 2 f p) (v : V 4) (i : Fin 4) :
    pd i (grad f) p ⬝ᵥ v = fderiv ℝ (grad f) p v i := by
  have hd := (grad_cd hf).differentiableAt one_ne_zero
  rw [dotProduct_comm, dotProduct, fderiv_apply_eq_sum_pd, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, ← pd_apply hd, ← pd_apply hd]
  exact congrArg (fun x => v j * x) (pd_comm hf i j)

public lemma conormal_cd (hf : ContDiffAt ℝ 2 h.gap p) :
    ContDiffAt ℝ 1 (conormal h) p := grad_cd hf.neg

/-! ### Differentiate a null identity -/

lemma null_derivative {s : V 4 → ℝ} {v : V 4}
    (hf : ContDiffAt ℝ 2 h.gap p) (hd : DifferentiableAt ℝ s p)
    (hz : s p = 0) (hg : DifferentiableAt ℝ g p) (hs : (g p).IsSymm)
    (hn : ∀ᶠ y in 𝓝 p, let u := conormal h y - s y • Pi.single 0 1; bil (g y) u u = 0)
    (ht : v 0 = 1) {c : ℝ} (hc : 0 < c)
    (hv : g p *ᵥ conormal h p = c • v) (i : Fin 4) :
    fderiv ℝ (conormal h) p v i =
      -bil (pd i g p) (conormal h p) (conormal h p) / (2*c) + pd i s p := by
  let u := fun y => conormal h y - s y • Pi.single 0 1
  have hu : u p = conormal h p := by simp only [u, hz, zero_smul, sub_zero]
  have hd' := ((conormal_cd hf).differentiableAt one_ne_zero).hasFDerivAt.sub
    (hd.hasFDerivAt.smul_const (Pi.single 0 1 : V 4))
  have hdiff : DifferentiableAt ℝ u p := hd'.differentiableAt
  have he : (fun y => bil (g y) (u y) (u y)) =ᶠ[𝓝 p] (fun _ => 0) := hn
  have hnull : pd i (fun y => bil (g y) (u y) (u y)) p = 0 := by
    rw [pd, he.fderiv_eq, fderiv_const_apply, zero_apply]
  have hb : pd i u p ⬝ᵥ v = fderiv ℝ (conormal h) p v i - pd i s p := by
    have heq := DFunLike.congr_fun hd'.fderiv (Pi.single i 1)
    change pd i u p = pd i (conormal h) p - pd i s p • Pi.single 0 1 at heq
    have hc : pd i (conormal h) p ⬝ᵥ v = fderiv ℝ (conormal h) p v i :=
      grad_comm hf.neg v i
    rw [heq, sub_dotProduct, smul_dotProduct, hc, single_one_dotProduct,
      ht, smul_eq_mul, mul_one]
  have hl : bil (g p) (pd i u p) (conormal h p) =
      c * (fderiv ℝ (conormal h) p v i - pd i s p) := by
    rw [bil, hv, dotProduct_smul, hb, smul_eq_mul]
  rw [pd_bil hg hdiff hdiff, hs.bil_comm (u p) (pd i u p), hu, hl] at hnull
  rw [← sub_eq_iff_eq_add, eq_div_iff (mul_pos zero_lt_two hc).ne']
  linarith only [hnull]

/-! ### Null extension -/

def localSpeed (h : RadGraph) (g : V 4 → Mat 4 4) (p : V 4) : ℝ :=
  speed g (h.jet (base p) + h.gap p • (0, 1, 0))

lemma null_localSpeed [SpeedAPI] (hn : sp p ≠ 0)
    (hd : DifferentiableAt ℝ h.r (base p)) (hs : Sliced (g p)) :
    let u := conormal h p - localSpeed h g p • Pi.single 0 1
    bil (g p)⁻¹ u u = 0 := by
  have he : h.jet (base p) + h.gap p • (0, 1, 0) =
      (base p, rad (sp p), fderiv ℝ h.r (base p)) := by simp [jet, gap]
  have hx : rad (base p).2 = 1 := rad_angle _
  have hr := rad_pos_iff.mpr hn
  have hc := conormal_eq hx hr hd
  let j := fderiv ℝ h.r (base p)
  have ho := optimal (g := g) (q := base p) hr (by rwa [place_base]) j
  rw [place_base] at hc ho
  rw [localSpeed, he, hc]
  exact ho.null_cov

structure Regular (h : RadGraph) (g : V 4 → Mat 4 4) (q : ℝ × V 3) : Prop where
  rad_one : rad q.2 = 1
  pos : 0 < h.r q
  cd : ContDiffAt ℝ 2 h.r q
  cd_g : ContDiffAt ℝ 1 g (h.pt q)
  sliced : ∀ᶠ p in 𝓝 (h.pt q), Sliced (g p)

namespace Regular
variable (r : Regular h g q)
include r

lemma ne : q.2 ≠ 0 := rad_pos_iff.mp (r.rad_one.symm ▸ zero_lt_one)

lemma sliced_at : Sliced (g (h.pt q)) := r.sliced.self_of_nhds

lemma sp_ne : sp (h.pt q) ≠ 0 := by
  rw [← place_pt h r.rad_one]
  exact place_ne q r.pos

lemma base_eq : base (h.pt q) = q := by
  rw [← place_pt h r.rad_one]
  exact base_place r.rad_one r.pos

lemma gap_zero : h.gap (h.pt q) = 0 := by
  rw [gap, r.base_eq, ← place_pt h r.rad_one, rad_place _ r.pos, sub_self]

lemma cd_gap : ContDiffAt ℝ 2 h.gap (h.pt q) := by
  have hc : ContDiffAt ℝ 2 h.r (base (h.pt q)) := by rw [r.base_eq]; exact r.cd
  have ha : ContDiffAt ℝ 2 sp (h.pt q) := (txCLE 3).symm.contDiff.contDiffAt.snd
  exact ((contDiffAt_rad r.sp_ne).comp _ ha).sub (hc.comp _ (cd_base r.sp_ne))

lemma cd_jet : ContDiffAt ℝ 1 h.jet q :=
  contDiffAt_id.prodMk ((r.cd.of_le (by decide)).prodMk (r.cd.fderiv_right (by decide)))

lemma cd_speed [SpeedAPI] : ContDiffAt ℝ 1 (speed g) (h.jet q) :=
  speed_cd (by decide) r.ne r.pos (by rw [place_pt h r.rad_one]; exact r.cd_g)
    (by rw [place_pt h r.rad_one]; exact r.sliced_at) _

lemma null_local [SpeedAPI] :
    ∀ᶠ p in 𝓝 (h.pt q), let u := conormal h p - localSpeed h g p • Pi.single 0 1
      bil (g p)⁻¹ u u = 0 := by
  have ha : ContinuousAt sp (h.pt q) := (txCLE 3).symm.continuous.continuousAt.snd
  have hb := (cd_base (k := 1) r.sp_ne).continuousAt.tendsto
  rw [r.base_eq] at hb
  filter_upwards [ha.eventually (eventually_ne_nhds r.sp_ne),
    hb.eventually (r.cd.eventually (by decide)), r.sliced] with p hn hc hs
  exact null_localSpeed hn (hc.differentiableAt (by decide)) hs

lemma diff_local [SpeedAPI] :
    DifferentiableAt ℝ (localSpeed h g) (h.pt q) ∧
    ∀ i : Fin 4,
      pd i (localSpeed h g) (h.pt q) =
        alpha g (h.jet q) * conormal h (h.pt q) i +
          pd i (speed g ∘ h.jet ∘ base) (h.pt q) := by
  let J := h.jet ∘ base
  let e : Jet := (0, 1, 0)
  let p := h.pt q
  let A := fderiv ℝ (speed g) (h.jet q)
  have hd : DifferentiableAt ℝ J p := by
    have hc : ContDiffAt ℝ 1 h.jet (base (h.pt q)) := by rw [r.base_eq]; exact r.cd_jet
    exact (hc.comp _ (cd_base r.sp_ne)).differentiableAt one_ne_zero
  have he : J p = h.jet q := congrArg h.jet r.base_eq
  have h₁ : HasFDerivAt (speed g) A (J p) := by
    rw [he]; exact (r.cd_speed.differentiableAt one_ne_zero).hasFDerivAt
  have h₂ : HasFDerivAt (speed g) A (J p + h.gap p • e) := by
    rwa [r.gap_zero, zero_smul, add_zero]
  have hs := h₂.comp p (hd.hasFDerivAt.add
    ((r.cd_gap.differentiableAt (by decide)).hasFDerivAt.smul_const e))
  refine ⟨hs.differentiableAt, fun i => ?_⟩
  have es : pd i (localSpeed h g) p = A (pd i J p + pd i h.gap p • e) :=
    DFunLike.congr_fun hs.fderiv _
  have e0 : pd i (speed g ∘ h.jet ∘ base) p = A (pd i J p) :=
    DFunLike.congr_fun (h₁.comp p hd.hasFDerivAt).fderiv _
  rw [es, e0, map_add, map_smul, smul_eq_mul, conormal_apply, alpha, neg_mul_neg,
    add_comm, mul_comm]

end Regular

/-- The pointwise Hamilton identity. Last term is a tangential variation
of speed; its covector annihilates the radial direction. -/
public lemma hamilton_identity [SpeedAPI] (hx : rad q.2 = 1)
    (hr : 0 < h.r q) (hc : ContDiffAt ℝ 2 h.r q)
    (hg : ContDiffAt ℝ 1 g (h.pt q)) (hs : ∀ᶠ p in 𝓝 (h.pt q), Sliced (g p))
    (hz : speed g (h.jet q) = 0) :
    let p := h.pt q
    let w := conormal h p
    let v := velocity g (h.jet q)
    let c := ((g p)⁻¹ *ᵥ w) 0
    bil (g p)⁻¹ w w = 0 ∧ 0 < c ∧ (g p)⁻¹ *ᵥ w = c • v ∧
      ∀ i, fderiv ℝ (conormal h) p v i =
        -bil (grad (fun y => (g y)⁻¹) p i) w w / (2*c)
        + alpha g (h.jet q) * w i
        + pd i (speed g ∘ h.jet ∘ base) p := by
  intro p w v c
  have r : Regular h g q := ⟨hx, hr, hc, hg, hs⟩
  have ho := optimal_jet hx hr r.sliced_at
  rw [hz] at ho
  have he : cov q.2 (h.r q) (fderiv ℝ h.r q) 0 = w := by
    have hw := conormal_eq hx hr (hc.differentiableAt (by decide))
    rw [place_pt h hx] at hw
    rw [cov, zero_smul, sub_zero]
    exact hw.symm
  have hc := ho.pos
  have hv := ho.raise
  have hn := ho.null_cov
  rw [he] at hc hv hn
  refine ⟨hn, hc, hv, fun i => ?_⟩
  rw [add_assoc, ← r.diff_local.2]
  refine null_derivative (g := fun y => (g y)⁻¹) r.cd_gap r.diff_local.1 ?_ ?_
    r.sliced_at.isSymm.inv r.null_local ho.time hc hv i
  · rw [localSpeed, r.base_eq, r.gap_zero, zero_smul, add_zero, hz]
  · exact (hg.matrix_inv r.sliced_at.toLorentz.det_ne).differentiableAt one_ne_zero

lemma null_eq {g : Mat 4 4} (hg : g.IsSymm) {k l : V 4} {s : ℝ}
    (hk : bil g k k = 0) (hl : bil g l l = 0)
    (hkp : 0 < (g *ᵥ k) 0) (hlp : 0 < (g *ᵥ l) 0)
    (hs : k - l = s • Pi.single 0 1) : s = 0 := by
  have he : bil g (k - l) (k + l) = 0 := by
    rw [bil_sub_left, bil_add_right, bil_add_right, hk, hl,
      hg.bil_comm k l, zero_add, add_zero, sub_self]
  rw [hs, bil_smul_left, bil, single_one_dotProduct,
    Matrix.mulVec_add, Pi.add_apply] at he
  exact (mul_eq_zero.mp he).resolve_right (add_pos hkp hlp).ne'

public lemma speed_zero_of_null [SpeedAPI] (hx : rad q.2 = 1)
    (hr : 0 < h.r q) (hd : DifferentiableAt ℝ h.r q) (hs : Sliced (g (h.pt q)))
    (hn : bil (g (h.pt q))⁻¹ (conormal h (h.pt q)) (conormal h (h.pt q)) = 0)
    (hp : 0 < ((g (h.pt q))⁻¹ *ᵥ conormal h (h.pt q)) 0) :
    speed g (h.jet q) = 0 := by
  have ho := optimal_jet hx hr hs
  apply null_eq hs.isSymm.inv hn ho.null_cov hp ho.pos
  have he := conormal_eq hx hr hd
  rw [place_pt h hx] at he
  rw [he, cov, sub_sub_cancel]

/-! ### Periodic rays -/

variable {P a : ℝ}

lemma cd_of_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f f' : ℝ → E} (hd : ∀ t, HasDerivAt f (f' t) t) (hc : Continuous f') :
    ContDiff ℝ 1 f :=
  contDiff_one_iff_deriv.mpr ⟨fun t => (hd t).differentiableAt,
    hc.congr (fun t => (hd t).deriv.symm)⟩

lemma periodic_factor {b : ℝ → ℝ} (hc : Continuous b) (hp : Periodic b P)
    (hav : (∫ t in (0 : ℝ)..P, b t) = P * a) :
    ∃ z : ℝ → ℝ, ContDiff ℝ 1 z ∧ Periodic z P ∧ (∀ t, 0 < z t) ∧
      ∀ t, HasDerivAt z (z t * (a - b t)) t := by
  let u (t : ℝ) := ∫ s in (0 : ℝ)..t, b s
  have hder (t) : HasDerivAt (fun s => s * a - u s) (a - b t) t := by
    simpa only [one_mul] using! ((hasDerivAt_id' t).mul_const a).sub
      (hc.integral_hasStrictDerivAt 0 t).hasDerivAt
  refine ⟨_, (cd_of_deriv hder (continuous_const.sub hc)).exp,
    ?_, fun _ => Real.exp_pos _, fun t => (hder t).exp⟩
  intro t
  have he := intervalIntegral.integral_comp_add_right (a := 0) (b := t) b P
  simp only [hp _, zero_add] at he
  have hu : u (t + P) = P * a + u t := by
    dsimp only [u]
    rw [← hav, he, intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 P) (hc.intervalIntegrable P (t + P))]
  dsimp only
  rw [hu, add_mul, ← sub_sub, add_sub_cancel_right]

lemma normalize {b : ℝ → ℝ} {γ k : ℝ → V 4} (hc : Continuous b)
    (hp : Periodic b P) (hav : (∫ t in (0 : ℝ)..P, b t) = P * a)
    (hγ : ContDiff ℝ 1 γ) (hk : ContDiff ℝ 1 k)
    (hshift : ∀ t, γ (t + P) = γ t + tx P 0) (hpk : Periodic k P)
    (ht : ∀ t, γ t 0 = t)
    (he : ∀ t, let c := (g (γ t) *ᵥ k t) 0
      bil (g (γ t)) (k t) (k t) = 0 ∧ 0 < c ∧
      g (γ t) *ᵥ k t = c • deriv γ t ∧
      ∀ i, deriv k t i = -bil (grad g (γ t) i) (k t) (k t) / (2*c) + b t * k t i) :
    ∃ l, Gate.Hamilton P g (grad g) γ l a := by
  obtain ⟨z, hz, hpz, hpos, hd⟩ := periodic_factor hc hp hav
  refine ⟨z • k, hγ, hz.smul hk, hshift, ?_, ht, ?_, ?_, ?_, ?_⟩
  · exact fun t => congrArg₂ (· • ·) (hpz t) (hpk t)
  · intro t
    rw [Pi.smul_apply', bil_smul_left, bil_smul_right, (he t).1]
    simp
  · intro t
    rw [Pi.smul_apply', Matrix.mulVec_smul, Pi.smul_apply]
    exact mul_pos (hpos t) (he t).2.1
  · intro t
    rw [Pi.smul_apply', Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_smul]
    exact congrArg (fun v => z t • v) (he t).2.2.1
  intro t i
  have alg (s b c d x : ℝ) (hs : 0 < s) :
      s * (-d / (2*c) + b*x) + (s * (a - b)) * x =
        -(s * (s*d)) / (2 * (s*c)) + a * (s * x) := by
    rw [mul_left_comm 2, ← mul_neg, mul_div_mul_left _ _ hs.ne',
      ← mul_neg, mul_div_assoc]
    ring
  have hd' := (hd t).smul ((hk.differentiable one_ne_zero t).hasDerivAt)
  rw [hd'.deriv, Pi.add_apply, Pi.smul_apply, (he t).2.2.2,
    Pi.smul_apply', bil_smul_left, bil_smul_right, Matrix.mulVec_smul]
  exact alg _ _ _ _ _ (hpos t)

public lemma periodic_gap (hp : Periodic h.r (P, 0)) :
    Periodic h.gap (tx P 0) := by
  intro p
  have he : sp (p + tx P 0) = sp p := by
    funext i
    rw [sp, Pi.add_apply, tx_succ, Pi.zero_apply, add_zero]
    rfl
  have hb : base (p + tx P 0) = base p + (P, 0) := by
    rw [base, base, he, Prod.mk_add_mk, add_zero]
    rfl
  rw [gap, he, hb, hp]
  rfl

public lemma periodic_conormal (hp : Periodic h.r (P, 0)) :
    Periodic (conormal h) (tx P 0) := by
  intro p
  funext i
  rw [conormal_apply, conormal_apply, pd, pd, ← fderiv_comp_add_right,
    funext (periodic_gap hp)]

public lemma periodic_hamilton [SpeedAPI] {h : RadGraph} {g : V 4 → Mat 4 4}
    {P a : ℝ} {x : ℝ → V 3} (hr : h.Reg 2 univ)
    (hg : ∀ q : ℝ × V 3, rad q.2 = 1 →
      ContDiffAt ℝ 1 g (h.pt q) ∧ ∀ᶠ p in 𝓝 (h.pt q), Sliced (g p))
    (hp : Periodic h.r (P, 0)) (hpg : Periodic g (tx P 0))
    (hz : ∀ q : ℝ × V 3, rad q.2 = 1 → speed g (h.jet q) = 0)
    (hx : ∀ t, rad (x t) = 1) (hpx : Periodic x P)
    (hd : ∀ t, HasDerivAt x (angular g (h.jet (t, x t))) t)
    (hav : (∫ t in (0 : ℝ)..P, alpha g (h.jet (t, x t))) = P * a) :
    ∃ k, Gate.Hamilton P (fun p => (g p)⁻¹) (grad (fun p => (g p)⁻¹))
      (fun t => h.pt (t, x t)) k a := by
  let q := fun t => (t, x t)
  let γ := h.pt ∘ q
  have r (t) : Regular h g (q t) :=
    ⟨hx t, hr.pos trivial (hx t), hr.cd trivial (hx t),
      (hg _ (hx t)).1, (hg _ (hx t)).2⟩
  have hj (t) : Tendsto (h.jet ∘ q) (𝓝 t) (𝓝 (h.jet (q t))) :=
    (r t).cd_jet.continuousAt.tendsto.comp
      (tendsto_id.prodMk_nhds (hd t).continuousAt)
  have hder (t) : HasDerivAt γ (velocity g (h.jet (q t))) t := by
    have hp := (hr.cd_pt (mem_univ t) (hx t)).differentiableAt (by decide)
    rw [← lift_angular (r t).rad_one (r t).pos ((r t).cd.differentiableAt (by decide))
      (r t).sliced_at (hz _ (hx t))]
    exact hp.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hd t))
  have hγ : ContDiff ℝ 1 γ := by
    refine cd_of_deriv hder (continuous_iff_continuousAt.mpr fun t => ?_)
    have hc : ContDiffAt ℝ 1 (velocity g) (h.jet (q t)) :=
      velocity_cd (by decide) (r t).ne (r t).pos
        (by rw [place_pt h (r t).rad_one]; exact (r t).cd_g)
        (by rw [place_pt h (r t).rad_one]; exact (r t).sliced_at) _
    exact hc.continuousAt.tendsto.comp (hj t)
  have hb : Continuous (alpha g ∘ h.jet ∘ q) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have ha : ContinuousAt (alpha g) (h.jet (q t)) :=
      (((r t).cd_speed.fderiv_right (m := 0) (by decide)).continuousAt.clm_apply
        continuousAt_const).neg
    exact ha.tendsto.comp (hj t)
  have hqe (t) : q (t + P) = q t + (P, 0) := by
    simp only [q, hpx t, Prod.mk_add_mk, add_zero]
  have hpb : Periodic (alpha g ∘ h.jet ∘ q) P := by
    intro t
    simp only [comp_apply, hqe t, jet_shift hp, alpha_shift hpg]
  have hshift (t) : γ (t + P) = γ t + tx P 0 := by
    dsimp only [γ, comp_apply]
    rw [← place_pt h (r _).rad_one, ← place_pt h (r t).rad_one,
      hqe t, hp, place_shift]
  have hk : ContDiff ℝ 1 (conormal h ∘ γ) :=
    contDiff_iff_contDiffAt.mpr fun t =>
      (conormal_cd (r t).cd_gap).comp t (f := γ) hγ.contDiffAt
  have hpk : Periodic (conormal h ∘ γ) P := by
    intro t
    rw [comp_apply, comp_apply, hshift, periodic_conormal hp]
  apply normalize hb hpb hav hγ hk hshift hpk (fun _ => rfl)
  intro t
  obtain ⟨hn, hc, hv, he⟩ := hamilton_identity (r t).rad_one
    (r t).pos (r t).cd (r t).cd_g (r t).sliced (hz _ (hx t))
  refine ⟨hn, hc, by rw [(hder t).deriv]; exact hv, fun i => ?_⟩
  have hzero : speed g ∘ h.jet ∘ base = fun _ => 0 := funext fun _ => hz _ (rad_angle _)
  simp only [hzero, pd, fderiv_const_apply, zero_apply, add_zero] at he
  have hw : DifferentiableAt ℝ (conormal h) (γ t) :=
    (conormal_cd (r t).cd_gap).differentiableAt one_ne_zero
  rw [(hw.hasFDerivAt.comp_hasDerivAt t (hder t)).deriv]
  exact he i

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph
