module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Launch.Gauge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.KID
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchSliceDataAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein.ReduceSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Secant
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDESlabAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ConstraintRadial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Quantitative gauge completion and splice

Proof of the API in `Gauge`.

* Gauss-Codazzi and reduction identities put the intrinsic constraint residual
  of the prototypes at scale of their reduced-equation and gauge residuals
  (times order-dependent polynomial losses).
* This is what is needed in the first supported repair of `SpliceLaw`. We get
  the desired centers.
* For data near each center we apply gauge completion, keeping the first
  row. Since only a small gauge error needed correction, we get successful
  requests.

In these estimates the polynomial *exponent* can be fixed before the
sequence of prototypes and the exterior are chosen. Besides `SpliceLaw`, the only
ingredients for this are ordinary finite-dimensional smoothness in the
one-jet variables and compactness of their limiting range.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false

sb_fix_matrix

noncomputable section

namespace Launch.GaugeProof
open SmoothBranching.Extensions

open Constraint PDE PDE.Ein Interior
open _root_.Set _root_.Filter Topology
open scoped _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

/-! ## Scale bookkeeping -/

structure Scale (h : ℕ → ℝ) : Prop where
  pos : ∀ᶠ n in atTop, 0 < h n
  tends : Tendsto h atTop (𝓝 0)

variable {h : ℕ → ℝ}

lemma Scale.absorb (hs : Scale h) (c : ℝ) (d : ℕ) :
    ∀ᶠ n in atTop, c * (h n ^ d)⁻¹ ≤ (h n ^ (d + 1))⁻¹ := by
  filter_upwards [hs.pos,
    (hs.tends.const_mul c).eventually (ge_mem_nhds (b := c * 0)
      (show c * 0 < 1 by simp))] with n hn (hc : c * h n ≤ 1)
  rw [pow_succ', mul_inv]
  exact mul_le_mul_of_nonneg_right (by rwa [← one_div, le_div_iff₀ hn]) (by positivity)

structure Small (a : ℝ) : Prop where
  pos : 0 < a
  le : a ≤ 1

lemma Scale.small (hs : Scale h) : ∀ᶠ n in atTop, Small (h n) :=
  (hs.pos.and (hs.tends.eventually (ge_mem_nhds zero_lt_one))).mono
    (fun _ h => ⟨h.1, h.2⟩)

namespace Small

variable {a : ℝ} {i j : ℕ}

lemma anti (ha : Small a) (h : i ≤ j) : a ^ j ≤ a ^ i :=
  pow_le_pow_of_le_one ha.pos.le ha.le h

lemma mono (ha : Small a) (h : i ≤ j) : (a ^ i)⁻¹ ≤ (a ^ j)⁻¹ :=
  inv_anti₀ (pow_pos ha.pos _) (ha.anti h)

lemma big (ha : Small a) (i : ℕ) : 1 ≤ (a ^ i)⁻¹ := by
  simpa using ha.mono i.zero_le

lemma little (ha : Small a) (hi : 0 < i) : a ^ i ≤ a := by
  simpa using ha.anti (show 1 ≤ i from hi)

lemma compare (ha : Small a) (i j : ℕ) : a ^ i ≤ (a ^ j)⁻¹ := by
  simpa using (ha.anti i.zero_le).trans ((pow_zero _).le.trans (ha.big j))

lemma pay (ha : Small a) {c : ℝ} (hc : c ≤ (a ^ j)⁻¹) :
    c * a ^ (i + j) ≤ a ^ i := by
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (pow_nonneg ha.pos.le _)
    _ = _ := by rw [add_comm, pow_add, inv_mul_cancel_left₀ (pow_pos ha.pos _).ne']

end Small

lemma Scale.dominate (hs : Scale h) (c : ℝ) :
    ∀ᶠ n in atTop, c ≤ (h n ^ 1)⁻¹ := by simpa using hs.absorb c 0

lemma budget (r : Rate) (d : ℕ) :
    ∃ D : ℕ, ∀ {h}, Scale h →
      ∀ᶠ n in atTop, r ((h n ^ d)⁻¹) ≤ (h n ^ D)⁻¹ := by
  obtain ⟨c, hc, i, hi⟩ := r.bound
  refine ⟨d * i + 1, fun {h} hs => ?_⟩
  filter_upwards [hs.small, hs.absorb (c * 2^i) (d*i)] with n hn hb
  have hp := hn.pos
  refine ((hi _ (by positivity)).trans ?_).trans hb
  rw [mul_assoc, pow_mul, ← inv_pow (h n ^ d), ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (by rw [two_mul]; exact add_le_add_left (hn.big d) _) _) hc.le

/-! ## Polynomial losses for smooth maps on jet variables -/

def diskK : Set (V 3) := {x | rad x ≤ 0.1323}

lemma compact_diskK : IsCompact diskK := isCompact_rad_le _

lemma proto_subset : protoCore ⊆ diskK := fun x hx => (show rad x < 0.1323 from hx).le

lemma input_subset : inputDisk ⊆ launchCore := fun x hx =>
  (show rad x < 0.1306 from hx).le.trans (by norm_num : (0.1306 : ℝ) ≤ 0.1307)

lemma core_subset : inputDisk ⊆ protoCore := input_subset.trans launchCore_subset_protoCore

lemma open_input : IsOpen inputDisk := isOpen_lt continuous_rad continuous_const

/-- Polynomial loss exponent for smooth maps: composing at jet order
`j` with data growing like `h⁻ᵈ` can cost us this many powers of `h`. -/
abbrev fee (j d : ℕ) := d * j + 1

section Tube

variable {Z E W : Type}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {j d : ℕ}

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.CBall.pairSame {u : Set (V 3)} {z : V 3 → Z} {e : V 3 → E}
    {b : ℝ} (hz : CBall j u z b) (he : CBall j u e b) :
    CBall j u (fun x => (z x, e x)) b :=
  (hz.prodMk he).mono (max_le le_rfl le_rfl)

lemma applyBall {u : Set (V 3)} {z : V 3 → W →L[ℝ] E} {p : V 3 → W}
    {a b : ℝ} (hz : CBall j u z a) (hp : CBall j u p b) :
    CBall j u (fun x => z x (p x)) (2 ^ j * a * b) := by
  have ha := hz.nonneg
  have hb := hp.nonneg

  refine ⟨by positivity,
    fun x hx => (hz.contDiffAt x hx).clm_apply (hp.contDiffAt x hx), fun x hx => ?_⟩
  refine (jnorm_clm_apply (hz.contDiffAt x hx) (hp.contDiffAt x hx)).trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hz.bound x hx) (by positivity))
    (hp.bound x hx) (jnorm_nonneg ..) (by positivity)

/-- The regime with two controls: compact range at low order (C⁰ convergence
here), and polynomial growth at high order. -/
structure Tube (h : ℕ → ℝ) (J d : ℕ) (z : ℕ → V 3 → Z) (z₀ : V 3 → Z) : Prop where
  scale : Scale h
  low : TendsCOn 0 atTop z z₀ diskK
  high : ∀ᶠ n in atTop, CBall J diskK (z n) ((h n ^ d)⁻¹)

variable {J : ℕ} {z : ℕ → V 3 → Z} {z₀ : V 3 → Z}

omit [NormedSpace ℝ E] in
lemma Tube.buffer (hz : Tube h J d z z₀) {P : Z × E → Prop}
    (hP : ∀ x ∈ diskK, ∀ᶠ y in 𝓝 (z₀ x, (0 : E)), P y) :
    ∀ᶠ n in atTop, ∀ x ∈ diskK, ∀ e, ‖e‖ ≤ h n → P (z n x, e) := by
  refine compact_diskK.eventually_all fun x hx => ?_
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp (hP x hx)
  filter_upwards [(hz.low x hx).tendsto.eventually (Metric.ball_mem_nhds _ hr),
    (hz.scale.tends.comp tendsto_fst).eventually (gt_mem_nhds hr)]
    with p hz he e hle
  apply h
  rw [Prod.dist_eq, dist_zero_right]
  exact max_lt hz (hle.trans_lt he)

variable [FiniteDimensional ℝ Z]

lemma to_inf (n : ℕ) : (n : ℕ∞ω) ≤ ∞ :=
  WithTop.coe_le_coe.mpr (show (n : ℕ∞) ≤ ⊤ from le_top)

lemma collar (k : ℕ) {f : Z → W} {s : Set Z} (hs : IsCompact s)
    (hf : ∀ y ∈ s, ContDiffAt ℝ ∞ f y) :
    ∃ L, IsCompact L ∧ s ⊆ interior L ∧ ∀ y ∈ L, ContDiffAt ℝ k f y := by
  have ho : IsOpen {y | ContDiffAt ℝ k f y} :=
    isOpen_iff_mem_nhds.mpr fun _ hy => ContDiffAt.eventually hy (by simp)
  obtain ⟨L, hL, hi, hu⟩ := exists_compact_between hs ho
    (fun y hy => (hf y hy).of_le (m := k) (to_inf k))
  exact ⟨L, hL, hi, fun _ hy => hu hy⟩

lemma Tube.post (hz : Tube h J d z z₀)
    {f : Z → W} (hf : ∀ x ∈ diskK, ContDiffAt ℝ ∞ f (z₀ x)) :
    ∀ᶠ n in atTop, CBall J diskK (f ∘ z n) ((h n ^ fee J d)⁻¹) := by
  obtain ⟨L, hc, hi, hl⟩ := collar J
    (compact_diskK.image_of_continuousOn hz.low.contDiffOn.continuousOn) (forall_mem_image.mpr hf)
  obtain ⟨b, hb⟩ := exists_cBall hc hl
  have : ∀ᶠ n in atTop, ∀ x ∈ diskK, z n x ∈ L := compact_diskK.eventually_all fun x hx =>
    (hz.low x hx).tendsto.eventually (mem_interior_iff_mem_nhds.mp (hi ⟨_, hx, rfl⟩))

  filter_upwards [this, hz.high, hz.scale.small,
    hz.scale.absorb (J.factorial * b) (d * J)] with n hx high hn hh
  refine (hb.comp high (fun _ => hx _)).mono ?_
  rwa [max_eq_right (hn.big d), inv_pow, ← pow_mul]

/-- Smooth response to an input error `e` at a background `z n`. -/
lemma Tube.react [FiniteDimensional ℝ E] [CompleteSpace W]
    (hz : Tube h J d z z₀)
    {f : Z × E → W} (hf : ∀ x ∈ diskK, ContDiffAt ℝ ∞ f (z₀ x, 0))
    (hv : ∀ y, f (y, 0) = 0)
    (hj : j ≤ J) (q : ℕ) {u : Set (V 3)} (ho : IsOpen u) (hu : u ⊆ diskK) :
    ∀ᶠ n in atTop, ∀ {e}, CBall j u e (h n ^ (q + fee j d)) →
      CBall j u (fun x => f (z n x, e x)) (h n ^ q) := by
  obtain ⟨L, hc, hi, hl⟩ := collar (j + 1)
    (compact_diskK.image_of_continuousOn
      (hz.low.contDiffOn.continuousOn.prodMk (continuousOn_const (c := (0 : E)))))
    (forall_mem_image.mpr hf)
  obtain ⟨S, hS, eqn, -⟩ := exists_secant j hc (by simpa using hl)
  obtain ⟨b, hb⟩ := exists_cBall (hc.prod hc) (fun _ _ => hS.contDiffAt)
  filter_upwards [hz.buffer (P := (· ∈ L))
    (fun _ hx => mem_interior_iff_mem_nhds.mp (hi ⟨_, hx, rfl⟩)),
    hz.high, hz.scale.small, hz.scale.absorb (2 ^ j * (j.factorial * b)) (d * j)]
    with n hL high hn absorb e he
  have h1 : MapsTo (fun x => (z n x, e x)) u L := fun x hx =>
    hL x (hu hx) _ ((he.norm_le hx).trans (hn.little (by unfold fee; omega)))
  have h2 : MapsTo (fun x => (z n x, (0 : E))) u L := fun x hx =>
    hL x (hu hx) _ (by simpa using hn.pos.le)
  have h0 : CBall j u (0 : V 3 → Z) _ := CBall.zero.mono he.nonneg
  have bz := (high.lower hj).restrict hu
  have hS := hb.comp
    ((bz.pairSame (he.mono (hn.compare ..))).pairSame
      (bz.pairSame (CBall.zero.mono bz.nonneg)))
    (fun _ hx => ⟨h1 hx, h2 hx⟩)
  refine ((applyBall hS (h0.pairSame he)).mono ?_).congr ho ?_
  · apply hn.pay
    rwa [max_eq_right (hn.big _), inv_pow, ← pow_mul, ← mul_assoc]
  · intro x hx
    simpa [hv, Prod.mk_sub_mk] using eqn _ (h1 hx) _ (h2 hx)

end Tube

/-! ## Pointwise formulas -/

local notation "M" => Mat 4 4
local notation "N" => Mat 3 3
local notation "Y" => V 3

/-- Jet variables: settings, sliced values of the physical metric,
spatial gradient, time velocity. -/
abbrev Jet := Settings × M × (Fin 3 → M) × M

def jet (S : V 4 → Settings) (g : V 4 → M) (x : Y) : Jet :=
  (slice S 0 x, slice g 0 x, grad (slice g 0) x, slice (pd 0 g) 0 x)

variable {S : V 4 → Settings} {g : V 4 → M} {x : Y} {z : Jet}

/-- The uncorrected data on the slice. -/
def raw (z : Jet) : N × N :=
  (sliceMetric z.2.1, kJet z.2.1 z.2.2.1 z.2.2.2)

lemma raw_cd [CauchyAPI] (hz : Sliced z.2.1) : ContDiffAt ℝ ∞ raw z :=
  contDiffAt_snd.fst.sliceMetric.prodMk
    ((CauchyAPI.contDiffAt_kJet hz).comp z contDiffAt_snd)

lemma raw_jet [CauchyAPI] (hg : Coord.IsMetricAt 1 g (tx 0 x)) :
    Coord.sliceData g 0 x = raw (jet S g x) :=
  Prod.ext rfl (CauchyAPI.dataK_slice hg).symm

abbrev Err := V 4 × (Fin 4 → V 4) × M

def errors (S : V 4 → Settings) (g : V 4 → M) (x : Y) : Err :=
  (slice (C S g) 0 x, slice (grad (C S g)) 0 x, slice (F S g) 0 x)

def Ric (p : Jet × Err) : M :=
  ricExpr p.1.1 p.1.2.1 p.2.1 p.2.2.1 p.2.2.2

def Ebox (p : Jet × Err) : M :=
  let G := p.1.2.1
  Ric p - (2⁻¹ * ∑ i, ∑ j, G⁻¹ i j * Ric p i j) • G

/-- Constraint violation as reconstructed from C, ∂C, F. -/
def res (p : Jet × Err) : ℝ × Y :=
  let h := sliceMetric p.1.2.1
  let ν := sliceNormal p.1.2.1
  (-h.det * (2 * bil (Ebox p) ν ν),
    h⁻¹ *ᵥ (fun i => bil (Ebox p) ν (Pi.single i.succ 1)))

lemma Ric_cd (hz : Sliced z.2.1) : ContDiffAt ℝ ∞ Ric (z, 0) := by
  unfold Ric ricExpr
  apply ContDiffAt.sub
  · apply ContDiffAt.sub
    · exact symGrad_cd contDiffAt_snd.snd.fst
    · apply feed_cd contDiffAt_fst.fst contDiffAt_fst.snd.fst contDiffAt_snd.fst
      exact hz.det_ne
  · exact contDiffAt_snd.snd.snd.const_smul _

lemma Ebox_cd (hz : Sliced z.2.1) : ContDiffAt ℝ ∞ Ebox (z, 0) := by
  have hg : ContDiffAt ℝ ∞ (fun p : Jet × Err => p.1.2.1) (z, 0) := contDiffAt_fst.snd.fst
  refine (Ric_cd hz).sub ((contDiffAt_const.mul ?_).fun_smul hg)
  exact .sum fun i _ => .sum fun j _ =>
    ((hg.matrix_inv hz.det_ne).matrix_elem i j).mul ((Ric_cd hz).matrix_elem i j)

lemma res_cd (hz : Sliced z.2.1) : ContDiffAt ℝ ∞ res (z, 0) := by
  have hg : ContDiffAt ℝ ∞ (fun p : Jet × Err => p.1.2.1) (z, 0) := contDiffAt_fst.snd.fst
  have hn := hg.sliceNormal hz
  have hh := hg.sliceMetric
  have he := Ebox_cd hz
  refine (hh.matrix_det.neg.mul (contDiffAt_const.mul (he.bil hn hn))).prodMk
    ((hh.matrix_inv hz.sliceMetric_posDef.det_ne).matrix_mulVec ?_)
  exact contDiffAt_pi.mpr fun _ => he.bil hn contDiffAt_const

lemma res_zero (z : Jet) : res (z, 0) = 0 := by
  have he : Ebox (z, 0) = 0 := by
    simp [Ebox, Ric, ricExpr, symGrad_linear.map_zero, feed_zero]
  simp [res, he, zero_bil, show (fun _ : Fin 3 => (0 : ℝ)) = (0 : Y) from rfl]

lemma res_jet [SecondAPI] [Reduction] (hg : Coord.IsMetricAt 2 g (tx 0 x))
    (hs : Sliced (g (tx 0 x))) (hS : ContDiffAt ℝ 1 S (tx 0 x)) :
    Res 0 (Coord.sliceData g 0) x = res (jet S g x, errors S g x) := by
  have he : Coord.einstein g (tx 0 x) = Ebox (jet S g x, errors S g x) := by
    rw [Coord.einstein, Coord.scalar, Reduction.ricci_eq hS hg]; rfl
  obtain ⟨hh, hm⟩ := Coord.slice_gc (h := fst (Coord.sliceData g 0))
    (k := snd (Coord.sliceData g 0)) hg hs (.of_forall fun _ => rfl) (.of_forall fun _ => rfl)
  rw [Res, hh, funext hm, mul_zero, sub_zero, he]
  rfl

/-- Completion's second output (normalized velocity). -/
abbrev Inputs := Settings × M × (Fin 3 → M) × N × V 4

def vel (b : Inputs) : M :=
  velocityJet b.1 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2 + (2 : ℝ) • b.2.1

lemma vel_cd [CauchyAPI] {b : Inputs} (hb : Sliced b.2.1) :
    ContDiffAt ℝ ∞ vel b :=
  (CauchyAPI.contDiffAt_velocityJet hb).add (contDiffAt_snd.fst.const_smul _)

/-- Changes in metric value, spatial gradient, second form; gauge residual. -/
abbrev Change := M × (Fin 3 → M) × N × V 4

def before (p : Jet × Change) : Inputs :=
  (p.1.1, p.1.2.1, p.1.2.2.1, (raw p.1).2, p.2.2.2.2)

def after (p : Jet × Change) : Inputs :=
  (p.1.1, p.1.2.1 + p.2.1, p.1.2.2.1 + p.2.2.1, (raw p.1).2 + p.2.2.2.1, 0)

/-- Velocity response when changing data and driving gauge residual to zero. -/
def response (p : Jet × Change) : M :=
  vel (after p) - vel (before p)

lemma after_zero (z : Jet) : after (z, 0) = before (z, 0) := by
  simp [after, before]

lemma response_zero (z : Jet) : response (z, 0) = 0 := by
  rw [response, after_zero, sub_self]

lemma response_cd [CauchyAPI] (hz : Sliced z.2.1) : ContDiffAt ℝ ∞ response (z, 0) := by
  have hf : ContDiffAt ℝ ∞ Prod.fst (z, (0 : Change)) := contDiffAt_fst
  have hs : ContDiffAt ℝ ∞ Prod.snd (z, (0 : Change)) := contDiffAt_snd
  have hk := ((raw_cd hz).comp _ hf).snd
  have ha : ContDiffAt ℝ ∞ after (z, 0) :=
    hf.fst.prodMk ((hf.snd.fst.add hs.fst).prodMk
      ((hf.snd.snd.fst.add hs.snd.fst).prodMk
        ((hk.add hs.snd.snd.fst).prodMk contDiffAt_const)))
  have hb : ContDiffAt ℝ ∞ before (z, 0) :=
    hf.fst.prodMk (hf.snd.fst.prodMk (hf.snd.snd.fst.prodMk (hk.prodMk hs.snd.snd.snd)))
  have hv := vel_cd (b := before (z, 0)) hz
  exact ((vel_cd (by rw [after_zero]; exact hz)).comp _ ha).sub (hv.comp _ hb)

lemma before_jet [CauchyAPI] (hg : Coord.IsMetricAt 1 g (tx 0 x))
    (hs : Sliced (g (tx 0 x))) {e : Change}
    (hc : e.2.2.2 = C S g (tx 0 x)) :
    vel (before (jet S g x, e)) = pd 0 g (tx 0 x) + (2 : ℝ) • g (tx 0 x) := by
  have hv : (pd 0 g (tx 0 x)).IsSymm := pd_symm hg.eventually_isSymm _
  rw [before, hc, ← CauchyAPI.dataC_slice _ (hg.contDiffAt.differentiableAt one_ne_zero)]
  exact congrArg (· + _) (CauchyAPI.velocity_data (slice S 0)
    (G := slice g 0) (H := slice (pd 0 g) 0) hs hv)

/-- Insert a change to the spatial block of the metric. -/
def ins : N →L[ℝ] M := LinearMap.toContinuousLinearMap {
  toFun := assemble 0
  map_add' := fun _ _ => by
    ext i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [assemble]
  map_smul' := fun _ _ => by
    ext i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [assemble]
}

lemma norm_ins : ‖ins‖ ≤ 1 := by
  refine ins.opNorm_le_bound zero_le_one fun x => ?_
  change ‖assemble 0 x‖ ≤ _
  rw [one_mul, Matrix.norm_le_iff (norm_nonneg _)]
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases
  all_goals simp only [assemble, Matrix.of_apply, Fin.cons_zero, Pi.zero_apply, Fin.cons_succ,
      norm_zero, norm_nonneg]
  exact x.norm_entry_le_entrywise_sup_norm

lemma ins_sub (r) (a b : N) : assemble r a - assemble r b = ins (a - b) := by
  change _ = assemble 0 _
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [assemble]

section

variable {n : ℕ} {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ι → V n → E} {f₀ : V n → E} {l : Filter ι} {y : V n}

lemma tendsPD (hf : TendsCAt 1 l f f₀ y) (i) :
    TendsCAt 0 l (fun j => pd i (f j)) (pd i f₀) y :=
  (hf.fderiv_right (by simp)).clm_apply tendsCAt_fixed

lemma tendsGrad (hf : TendsCAt 1 l f f₀ y) :
    TendsCAt 0 l (fun j => grad (f j)) (grad f₀) y :=
  .pi (tendsPD hf)

lemma ballGrad {j b} {u : Set (V n)} (hf : CBall (j + 1) u f₀ b) :
    CBall j u (grad f₀) b :=
  .pi' hf.nonneg hf.pd

end

lemma tx_cd {k : ℕ∞ω} : ContDiffAt ℝ k (tx (n := 3) 0) x :=
  contDiffAt_const.tx contDiffAt_id

section

variable [BaseStation] [BiSeries] {n : ℕ} {d : Data} {Λ : ℝ}

/-- First component of the request. -/
def launchG (n : ℕ) (d : Data) (x : Y) : M :=
  assemble (BiSeries.i n (tx 0 x) 0) (d.h x)

lemma seam_eq (n : ℕ) (x : Y) :
    BiSeries.i n (tx 0 x) = protoPhys n (tx 0 x) := by
  simp [protoPhys, contracting, stamp]

lemma launch_add (n : ℕ) (x : Y) (d d' : Data) :
    launchG n d x + ins (d'.h x - d.h x) = launchG n d' x := by
  rw [← ins_sub (BiSeries.i n (tx 0 x) 0)]
  exact add_sub_cancel _ _

lemma seam_pd (hg : DifferentiableAt ℝ (protoPhys n) (tx 0 x)) :
    pd 0 (BiSeries.i n) (tx 0 x) =
      pd 0 (protoPhys n) (tx 0 x) + (2 : ℝ) • protoPhys n (tx 0 x) := by
  let f := fun t : ℝ => Real.exp (2 * t)
  let a := f ∘ (fun x : V 4 => x 0)
  have : BiSeries.i n = fun y => a y • protoPhys n y := by
    funext y
    simp [a, f, protoPhys, contracting, stamp, smul_smul, ← Real.exp_add]
  have hf : HasDerivAt f 2 ((tx 0 x) 0) := by
    rw [tx_zero]
    simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul 2).exp
  have hp : DifferentiableAt ℝ (fun x : V 4 => x 0) (tx 0 x) := by fun_prop
  have ha : DifferentiableAt ℝ a (tx 0 x) := hf.differentiableAt.comp (tx 0 x) hp
  have hd : pd 0 a (tx 0 x) = 2 := by
    rw [pd_comp hf.differentiableAt hp, pd_proj, ite_eq_left rfl]
    exact hf.deriv
  rw [this, pd_fun_smul ha hg, hd, show a (tx 0 x) = 1 by simp [a, f], one_smul, add_comm]

variable [BiGauge]

def inputs (n : ℕ) (d : Data) (x : Y) : Inputs :=
  (slice BiGauge.i 0 x, launchG n d x, grad (launchG n d) x, d.k x, 0)

lemma req_e (n d Λ) : (request n d Λ).e = fun x => vel (inputs n d x) := rfl

/-- Continuity at a successful request: compare via `ins` to avoid needing
an independent regularity assumption on the fixed time row. -/
lemma gentle [Scene] [CauchyAPI] (hf : Fits n d Λ) (hx : x ∈ inputDisk)
    {ι : Type} {l : Filter ι} {d' : ι → Data} {Λ' : ι → ℝ}
    (hd : TendsCAt 1 l d' d x) :
    Tendsto (fun i => (request n (d' i) (Λ' i)).d x) l (𝓝 ((request n d Λ).d x)) ∧
    Tendsto (fun i => (request n (d' i) (Λ' i)).e x) l (𝓝 ((request n d Λ).e x)) := by
  have hc : ContDiffAt ℝ 1 (launchG n d) x :=
    (hf.ready.d_smooth.contDiffAt (open_input.mem_nhds hx)).of_le (by decide)
  have hg : TendsCAt 1 l (fun i => launchG n (d' i)) (launchG n d) x :=
    (hc.tendsCAt.add ((hd.fst.sub hd.fst.contDiffAt.tendsCAt).post
      ins.contDiff.contDiffAt)).congr (.of_forall fun _ => launch_add ..)
      (.of_forall fun _ => launch_add ..)
  have h1 := hg.tendsto_apply tendsto_const_nhds
  have h2 := (tendsGrad hg).tendsto_apply tendsto_const_nhds
  have hk := hd.snd.tendsto_apply tendsto_const_nhds

  have hv := vel_cd (b := inputs n d x) (hf.sliced x hx)
  have hin : Tendsto (fun i => inputs n (d' i) x) l (𝓝 (inputs n d x)) :=
    tendsto_const_nhds.prodMk_nhds
      (h1.prodMk_nhds (h2.prodMk_nhds (hk.prodMk_nhds tendsto_const_nhds)))
  refine ⟨h1, ?_⟩
  simp only [req_e]
  exact hv.continuousAt.tendsto.comp hin

lemma physVel (n d Λ) :
    (request n d Λ).physVel = velocity (slice BiGauge.i 0) (launchG n d) d.k 0 := by
  funext x
  exact add_sub_cancel_right _ _

lemma fits [Scene] [SecondAPI] [CauchyAPI]
    (hs : ∀ x ∈ inputDisk, Sliced (launchG n d x))
    (hg : ∀ x ∈ inputDisk, ContDiffAt ℝ ∞ (launchG n d) x)
    (hS : ∀ x ∈ inputDisk, ContDiffAt ℝ ∞ (slice BiGauge.i 0) x)
    (hd : ContDiffOn ℝ ∞ d inputDisk)
    (hv : ∀ x ∈ inputDisk, d.VacAtΛ Λ x)
    (bg : CBall Scene.j0 inputDisk
      (launchG n d - slice (BiSeries.i n) 0) (Scene.h n ^ Scene.q))
    (be : CBall Scene.j0 inputDisk
      ((request n d Λ).e - slice (pd 0 (BiSeries.i n)) 0) (Scene.h n ^ Scene.q))
    (bΛ : |Λ| ≤ Scene.h n ^ Scene.q) :
    Fits n d Λ := by
  have hh : dataH (launchG n d) = d.h :=
    funext fun _ => CauchyAPI.sliceMetric_assemble ..
  have hk : EqOn (dataK (launchG n d) (request n d Λ).physVel) d.k inputDisk := by
    rw [physVel]
    exact fun x hx => CauchyAPI.dataK_velocity _ _ _ (hs x hx)
  have hi : disk ⊆ inputDisk := fun x hx =>
    (show rad x < 0.1304 from hx).trans (by norm_num : (0.1304 : ℝ) < 0.1306)
  refine ⟨⟨fun x hx => (hg x hx).contDiffWithinAt, ?_, fun x hx => (hs x hx).isSymm,
      ?_, bg.bound, be.bound, bΛ⟩, rfl, hs, ?_,
    fun x hx => Prod.ext (congrFun hh x) (hk (hi hx))⟩
  · rw [req_e]
    intro x hx
    have hgrad : ContDiffAt ℝ ∞ (grad (launchG n d)) x :=
      contDiffAt_pi.mpr fun i => (hg x hx).pd i (by decide)
    have hu : ContDiffAt ℝ ∞ (inputs n d) x :=
      (hS x hx).prodMk ((hg x hx).prodMk (hgrad.prodMk
        ((hd.contDiffAt (open_input.mem_nhds hx)).snd.prodMk contDiffAt_const)))
    exact ((vel_cd (b := inputs n d x) (hs x hx)).comp x hu).contDiffWithinAt
  · intro x hx
    exact (CauchyAPI.isSymm_velocity (slice BiGauge.i 0) (launchG n d)
      (k := d.k) 0 (hv x hx).symm).add ((hs x hx).isSymm.smul (2 : ℝ))
  · intro x hx
    have he := hk.eventuallyEq_of_mem (open_input.mem_nhds (hi hx))
    change ConstrainedAtΛ Λ _ (launchG n d) _ x
    rw [ConstrainedAtΛ, hh, Coord.ham_congr .rfl he, Coord.mom_congr .rfl he, physVel]
    exact ⟨CauchyAPI.dataC_velocity _ _ _ (hs x (hi hx)), (hv x (hi hx)).ham, (hv x (hi hx)).mom⟩

/-! ## Comparison identities for a single launch -/

def Z (n : ℕ) := jet BiGauge.i (protoPhys n)

def err (n : ℕ) := errors BiGauge.i (protoPhys n)

def proto (n : ℕ) := Coord.sliceData (protoPhys n) 0

/-- Seam regularity (including signature). -/
structure Reg (n : ℕ) : Prop where
  gauge : ∀ x ∈ protoCore, ContDiffAt ℝ ∞ BiGauge.i (tx 0 x)
  met : ∀ x ∈ protoCore, Coord.IsMetricAt ∞ (protoPhys n) (tx 0 x)
  sliced : ∀ x ∈ protoCore, Sliced (protoPhys n (tx 0 x))

def delta (n : ℕ) (d : Data) : Y → M := launchG n d - slice (protoPhys n) 0

/-- Perturbation variables used for comparing the actual launch to the
metric prototype. -/
def perturb (n : ℕ) (d : Data) (x : Y) : Change :=
  (delta n d x, grad (delta n d) x, d.k x - (proto n).k x, (err n x).1)

namespace Reg

variable [CauchyAPI]

lemma raw_eq (hr : Reg n) (hx : x ∈ protoCore) : proto n x = raw (Z n x) :=
  raw_jet ((hr.met x hx).of_le (by decide))

omit [CauchyAPI] in
lemma res_eq [SecondAPI] [Reduction] (hr : Reg n) (hx : x ∈ protoCore) :
    Res 0 (proto n) x = res (Z n x, err n x) :=
  res_jet ((hr.met x hx).of_le (by decide)) (hr.sliced x hx) ((hr.gauge x hx).of_le (by decide))

lemma launch_cd (hr : Reg n) (hd : ContDiffOn ℝ ∞ d inputDisk) (hx : x ∈ inputDisk) :
    ContDiffAt ℝ ∞ (launchG n d) x := by
  have hc : ContDiffAt ℝ ∞ (fun y => BiSeries.i n (tx 0 y) 0) x := by
    simp only [seam_eq]
    exact contDiffAt_pi.mpr fun i =>
      ((hr.met x (core_subset hx)).contDiffAt.comp x tx_cd).matrix_elem 0 i
  exact CauchyAPI.contDiff_assemble.contDiffAt.comp x
    (hc.prodMk (hd.contDiffAt (open_input.mem_nhds hx)).fst)

lemma after_eq (hr : Reg n) (hd : ContDiffOn ℝ ∞ d inputDisk) (hx : x ∈ inputDisk) :
    after (Z n x, perturb n d x) = inputs n d x := by
  rw [after, ← hr.raw_eq (core_subset hx)]
  refine Prod.ext rfl (Prod.ext (add_sub_cancel ..) (Prod.ext ?_
    (Prod.ext (add_sub_cancel ..) rfl)))
  funext i
  change pd i _ x + pd i (launchG n d - slice (protoPhys n) 0) x = _

  have hc : ContDiffAt ℝ ∞ (slice (protoPhys n) 0) x :=
    (hr.met x (core_subset hx)).contDiffAt.comp x tx_cd
  rw [pd_sub ((hr.launch_cd hd hx).differentiableAt (by decide))
    (hc.differentiableAt (by decide))]
  exact add_sub_cancel ..

lemma response_eq (hr : Reg n) (hd : ContDiffOn ℝ ∞ d inputDisk) (hx : x ∈ inputDisk) :
    (request n d Λ).e x - pd 0 (BiSeries.i n) (tx 0 x) =
      response (Z n x, perturb n d x) := by
  rw [response, hr.after_eq hd hx, req_e]
  congr 1
  have hm := hr.met x (core_subset hx)
  rw [seam_pd (hm.contDiffAt.differentiableAt (by decide))]
  exact (before_jet (hm.of_le (by decide)) (hr.sliced x (core_subset hx)) rfl).symm

lemma perturb_ball (hr : Reg n) {j b} (hd : CBall (j + 1) inputDisk (d - proto n) b)
    (he : CBall j inputDisk (err n) b) :
    CBall j inputDisk (perturb n d) b := by
  have bg : CBall (j + 1) inputDisk (delta n d) b := by
    refine (hd.fst.clm_of_le_one ins norm_ins).congr open_input fun x hx => ?_
    have hh : launchG n (proto n) x = slice (protoPhys n) 0 x := by
      rw [launchG, seam_eq]
      exact CauchyAPI.assemble_sliceMetric (hr.sliced x (core_subset hx)).isSymm
    rw [delta, Pi.sub_apply, ← hh]
    exact ins_sub ..
  exact (bg.lower (Nat.le_succ _)).pairSame ((ballGrad bg).pairSame
    ((hd.snd.lower (Nat.le_succ _)).pairSame he.fst))

end Reg
end

/-! ## Transport of witnesses -/

lemma copy {d d' : Data} (he : EqOn d' d protoCore) (h : SpliceWitness d) :
    SpliceWitness d' := by
  obtain ⟨U, hn, ho, hu, hw⟩ := h
  have hs : U ⊆ protoCore := fun x hx => (hu x hx).2.trans
    (by norm_num : (0.132 : ℝ) < 0.1323)
  exact ⟨U, hn, ho, hu, fun y hy => hw y (hy.congr ho (he.mono hs))⟩

lemma stable [KID_API] {K} {d : Data} (hK : 2 ≤ K) (hd : SpliceDeck K d)
    {p c R} (s : Spliced K d p c R) :
    ∀ᶠ n in atTop, SpliceWitness (c n) := by
  obtain ⟨W, hn, ho, hu, hw⟩ := hd.witness
  let U : Set Y := rad ⁻¹' Ioo 0.131 0.132
  have hs : W ⊆ U := fun x => hu x
  have hc : IsPreconnected U := isPreconnected_Ioo.preimage_rad (by decide)
  have ho' : IsOpen U := isOpen_Ioo.preimage continuous_rad
  have hv : TendsCOn 2 atTop c d U := fun x _ => (s.tends x).of_le (by exact_mod_cast hK)
  have h := KID_API.stable ho' hc
    (fun x hx => ⟨(hv x hx).contDiffAt, (hd.vac x).pos⟩) ho hn hs hw tendsto_const_nhds hv
    (s.tail.mono (fun _ h x _ =>
      ⟨h.1.cd.contDiffAt.of_le (by decide), (h.1.vac x).pos⟩))
  exact h.mono (fun _ h => ⟨U, hn.mono hs, ho', fun _ hx => hx, h⟩)

/-! ## Assembly along sequences -/

lemma compact_seam : IsCompact seam :=
  compact_diskK.image (continuous_iff_continuousAt.mpr
    (fun _ => (tx_cd (k := 0)).continuousAt))

lemma into : MapsTo (tx 0) diskK seam := fun _ hx => ⟨_, hx, rfl⟩

/-- Jet order needed for constraint repair. -/
abbrev depth (j : ℕ) := j + 1 + 8

def Z₀ [BaseStation] [BiGauge] := jet BiGauge.i BaseStation.gi

section

variable [Target] [BaseStation] [BiSeries] [BiGauge] [Scene] (low : SeamLow)
  {D Q : ℕ}

include low

lemma scale : Scale Scene.h := ⟨low.h_pos, low.h_tends⟩

lemma regular : ∀ᶠ n in atTop, Reg n := by
  have h : ∀ᶠ n in atTop, ∀ p ∈ seam, (protoPhys n p).IsSymm → Sliced (protoPhys n p) :=
    compact_seam.eventually_all fun p hp =>
      (low.tends p hp).tendsto.eventually (low.sliced p hp).eventually_symm
  filter_upwards [h, low.symm, low.smooth] with n hn hs hc
  have hi (p) (hp : p ∈ seam) := hn p hp (hs p hp).self_of_nhds
  have hx : MapsTo (tx 0) protoCore seam := fun _ hx => into (proto_subset hx)
  exact ⟨fun _ h => low.gauge _ (hx h),
    fun _ h => ⟨hc _ (hx h), hs _ (hx h), (hi _ (hx h)).det_ne⟩, fun _ h => hi _ (hx h)⟩

lemma conditions [SecondAPI] [LaunchBase] [m : Matches]
    (hw : SpliceWitness (Coord.sliceData BaseStation.gi 0)) :
    SpliceConditions (order Target.r) LaunchBase.ref proto := by
  refine ⟨⟨m.cd, m.vac, m.tail, copy m.agree hw⟩, ?_, ?_, ?_⟩
  · exact (regular low).mono fun _ h x hx =>
      (Coord.contDiffAt_sliceData ((h.met x hx).of_le (by decide))
        (h.sliced x hx)).contDiffWithinAt
  · exact (regular low).mono fun _ h x hx =>
      Coord.validAt_sliceData ((h.met x hx).of_le (by decide)) (h.sliced x hx)
  · intro x hx
    have hp := into (proto_subset hx)
    exact (((low.tends _ hp).of_le (by exact_mod_cast (Nat.le_refl (Target.r + 11061)))).sliceData
      tendsto_const_nhds (low.sliced _ hp)).congr (.of_forall fun _ => rfl)
      (m.agree.symm.eventuallyEq_of_mem (isOpen_protoCore.mem_nhds hx))

lemma start (hx : x ∈ diskK) : Sliced (Z₀ x).2.1 := low.sliced _ (into hx)

lemma tube (high : SeamHigh D Q) :
    Tube Scene.h (depth Scene.j0) (D + 1) Z Z₀ := by
  refine ⟨scale low, ?_, ?_⟩
  · intro x hx
    have hg := (low.tends _ (into hx)).of_le (m := 1)
      (by exact_mod_cast (show 1 ≤ Target.r + 11061 by omega))
    have hv := tx_cd.tendsCAt.andThen hg
    exact (((low.gauge _ (into hx)).of_le (m := 0) bot_le).comp x tx_cd).tendsCAt.prodMk
      ((hv.of_le bot_le).prodMk ((tendsGrad hv).prodMk
        (tx_cd.tendsCAt.andThen (tendsPD hg 0))))
  · obtain ⟨b, hb⟩ := exists_cBall compact_seam
      (fun x hx => (low.gauge x hx).of_le (to_inf (depth Scene.j0)))
    filter_upwards [high, (scale low).small, (scale low).dominate b] with n hn hs h
    have hg := (hn.1.lower (show depth Scene.j0 + 1 ≤ _ by unfold depth; omega)).mono
      (hs.mono (Nat.le_succ _))
    have hv := hg.slice' into
    exact ((hb.mono (h.trans (hs.mono (by omega)))).slice' into).pairSame
      ((hv.lower (Nat.le_succ _)).pairSame ((ballGrad hv).pairSame ((hg.pd 0).slice' into)))

lemma err_ball (high : SeamHigh D Q) {j q} (hj : j ≤ depth Scene.j0) (hq : q ≤ Q) :
    ∀ᶠ n in atTop, CBall j diskK (err n) (Scene.h n ^ q) := by
  have hi : j + 1 ≤ Scene.j0 + 15 := by unfold depth at hj; omega
  filter_upwards [high, (scale low).small] with n hn hs
  have hc := hn.2.1.lower hi
  have hf := hn.2.2.lower (le_trans (Nat.le_succ _) hi)
  exact (((hc.lower (Nat.le_succ _)).slice' into).pairSame
    (((ballGrad hc).slice' into).pairSame (hf.slice' into))).mono (hs.anti hq)

variable [SecondAPI] [CauchyAPI]

/-- Launch criterion, in terms of accuracy against the intrinsic prototype. -/
lemma complete (high : SeamHigh D Q) (hq : Scene.q + fee Scene.j0 (D + 1) ≤ Q) :
    ∀ᶠ n in atTop, ∀ {d : Data} {Λ : ℝ}, ContDiffOn ℝ ∞ d inputDisk →
      (∀ x ∈ inputDisk, d.VacAtΛ Λ x) →
      |Λ| ≤ Scene.h n ^ Scene.q →
      CBall (Scene.j0 + 1) inputDisk (d - proto n)
        (Scene.h n ^ (Scene.q + fee Scene.j0 (D + 1))) →
      Fits n d Λ := by
  have ht := tube low high
  have hj : Scene.j0 ≤ depth Scene.j0 := by unfold depth; omega
  have hi := core_subset.trans proto_subset
  have he := ht.react (fun _ hx => response_cd (start low hx)) response_zero hj Scene.q
    open_input hi
  have hp := ht.buffer (P := fun p : Jet × M =>
    (p.1.2.1 + p.2).IsSymm → Sliced (p.1.2.1 + p.2)) (by
      intro x hx
      have h : Tendsto (fun p : Jet × M => p.1.2.1 + p.2)
          (𝓝 (Z₀ x, 0)) (𝓝 (Z₀ x).2.1) := by
        simpa using (continuous_fst.snd.fst.fun_add continuous_snd).tendsto (Z₀ x, (0 : M))
      exact h.eventually (start low hx).eventually_symm)
  filter_upwards [regular low, (scale low).small, he, hp, err_ball low high hj hq]
    with n hr hs he hp herr d Λ cd vac bΛ bd
  have bp := hr.perturb_ball bd (herr.restrict hi)
  have bg : CBall Scene.j0 inputDisk (delta n d) _ := bp.fst
  refine fits ?_ (fun _ => hr.launch_cd cd) ?_ cd vac ?_ ?_ bΛ
  · intro x hx
    have h := hp x (hi hx) _ ((bg.norm_le hx).trans (hs.little (by unfold fee; omega)))
    rw [show (Z n x).2.1 + delta n d x = launchG n d x from add_sub_cancel ..] at h
    exact h (CauchyAPI.isSymm_assemble _ (vac x hx).pos.isSymm)
  · exact fun x hx => (hr.gauge x (core_subset hx)).comp x tx_cd
  · rw [show slice (BiSeries.i n) 0 = slice (protoPhys n) 0 from funext (seam_eq n)]
    exact bg.mono (hs.anti (Nat.le_add_right ..))
  · exact (he bp).congr open_input fun _ hx => hr.response_eq cd hx

/-- Putting the losses together: to reach a specified order of smallness for
the center corrections, pay the smooth-map loss (reconstructing the
intrinsic constraint violations) and the cost of the correction rate
evaluated on a high-order ball. -/
lemma close [Reduction] (high : SeamHigh D Q) {K d c R} (sp : Spliced K d proto c R)
    (q B : ℕ) (hq : q + B + fee (depth Scene.j0) (D + 1) ≤ Q)
    (hb : ∀ᶠ n in atTop, R (Scene.j0 + 1) ((Scene.h n ^ fee (depth Scene.j0) (D + 1))⁻¹)
      ≤ (Scene.h n ^ B)⁻¹) :
    ∀ᶠ n in atTop,
      CBall (Scene.j0 + 1) launchCore (c n - proto n) (Scene.h n ^ q) := by
  have ht := tube low high
  have hg := ht.post (fun _ hx => raw_cd (start low hx))
  have hv := ht.react (fun _ hx => res_cd (start low hx)) res_zero le_rfl (q + B)
    isOpen_protoCore proto_subset
  filter_upwards [regular low, (scale low).small, sp.estimate, hb, hg, hv,
    err_ball low high le_rfl hq] with n hr hs hs' hb hg hv he
  refine (hs' _ _ _ (hs.compare _ _) ?_ ?_).mono (hs.pay hb)
  · exact (hg.restrict proto_subset).congr isOpen_protoCore fun _ => hr.raw_eq
  · exact (hv (he.restrict proto_subset)).congr isOpen_protoCore fun _ => hr.res_eq

end

/-- Quantitative splice and gauge completion. -/
public theorem proved [SpliceLaw] [KID_API] [SecondAPI] [Reduction] [CauchyAPI] :
    GaugeLaw := by
  constructor
  · intro w hw
    obtain ⟨δ, hδ, R, splice⟩ := SpliceLaw.uniform hw
    choose B hB using fun (j D : ℕ) => budget (R (j + 1)) (fee (depth j) (D + 1))
    let cost (j q D : ℕ) := q + fee j (D + 1) + 1 + B j D + fee (depth j) (D + 1)
    refine ⟨δ, hδ, cost, ?_⟩
    intro _ _ _ _ _ wit near low D high
    refine ⟨wit, ?_⟩
    intro _ m
    have cond := conditions low wit
    obtain ⟨c, sp⟩ := splice cond (near.congr isOpen_protoCore
      (fun _ hx => congrArg (· - _) (m.agree hx)))
    refine ⟨c, ⟨sp.tail, sp.tends⟩,
      stable (by unfold order; omega) cond.toSpliceDeck sp, ?_⟩
    let k := Scene.q + fee Scene.j0 (D + 1)
    have hs := scale low
    have hc := close low high sp (k + 1) (B Scene.j0 D) le_rfl (hB _ _ hs)
    have hf := complete low high (by unfold cost; omega)
    filter_upwards [hc, hf, hs.small, hs.dominate 2] with n hc hf hn hh
    refine ⟨Scene.h n ^ (k + 1), pow_pos hn.pos _, ?_⟩
    intro d Λ hd hv bΛ bd
    apply hf hd hv (bΛ.trans (hn.anti (by unfold k; omega)))
    rw [← sub_add_sub_cancel d (c n)]
    refine (bd.add (hc.restrict input_subset)).mono ?_
    rw [← two_mul]
    exact hn.pay hh
  · intros
    exact gentle ‹_› ‹_› ‹_›

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Launch.GaugeProof.proved

end Launch.GaugeProof

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
