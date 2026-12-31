module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Pulse.Radio.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Pulse.Polar
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Pulse.AngularAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Taylor.Taylor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraJetIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Inversion at all scales

Source and frequency summations for Xh2.2. Provider: `fourier`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Pulse.Radio

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix PJ Ultra.Grow

open Ultra _root_.Filter _root_.Set MeasureTheory Micro Zoom Cyl EAlg
open Complex (I)
open scoped Topology _root_.ContDiff FastInstances FastInstances.Normed
open scoped _root_.Matrix Matrix.Norms.Elementwise FastInstances.Elementwise

sb_fix_matrix

local notation "X" => V 4
local notation "Y" => V 3
local notation "H" => Ten ℝ
local notation "C" => Ten ℂ

/-!
## Dyadic broadcast

On a compactly supported source, use RadioOp at each dyadic full
frequency. Check the equation and obtain estimates on the source
scale.
-/

section

/-! ### Normally convergent series -/

def P2 : (X [×2]→L[ℝ] H) →L[ℝ] H :=
  -(∑ i : Fin 4, ∑ j : Fin 4, (actR (flatCoeff i j)).comp
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => X) H (fun k => Pi.single ([i, j].get k) 1)))

lemma flatP_eq {f : Fabric} {z : X} (hf : ContDiffAt ℝ 2 f z) :
    flatP f z = P2 (iteratedFDeriv ℝ 2 f z) := by
  have hp (i j : Fin 4) : pd i (pd j f) z =
      iteratedFDeriv ℝ 2 f z (fun k => Pi.single ([i, j].get k) 1) :=
    pds_eq_iteratedFDeriv (l := [i, j]) hf
  simp only [flatP, hp, P2, neg_apply, sum_apply]
  rfl

section

variable {ι : Type} [MeasurableSpace ι]

/-- Field sum by integral against counting measure. -/
def pile (f : ι → Fabric) (z : X) : H := ∫ i, f i z ∂Measure.count

variable [MeasurableSingletonClass ι] [Countable ι]

lemma count_hasSum {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ι → E} (hf : Integrable f Measure.count) :
    HasSum f (∫ i, f i ∂Measure.count) := by
  rw [integral_countable hf]
  simpa [Measure.real] using (integrable_count_iff.mp hf).of_norm.hasSum

lemma P_pile {f : ι → Fabric} {z : X} (hf : JetDominated Measure.count 2 f z) :
    HasSum (fun i => flatP (f i) z) (flatP (pile f) z) := by
  have h (i : ι) := flatP_eq (Measure.ae_count_iff.mp hf.ae_cd i)
  simp only [h]
  unfold pile
  rw [flatP_eq hf.contDiffAt, hf.iter_eq]
  exact (count_hasSum hf.integrable_iter).mapL _

lemma dom_pull {f : ι → Fabric} {p : X → X} {k : ℕ}
    (hp : ContDiffAt ℝ k p 0) (hf : JetDominated Measure.count k f (p 0)) :
    JetDominated Measure.count k (fun i y => f i (p y)) 0 := by
  obtain ⟨_, s, hs, g, hg, h⟩ := hf
  let L := jnorm k p 0 + 1
  have hL : 1 ≤ L := by simpa [L] using jnorm_nonneg k p 0
  have ht : ∀ᶠ y in 𝓝 0, ContDiffAt ℝ k p y ∧ p y ∈ s ∧ jnorm k p y < L := by
    exact (hp.eventually (by simp)).and
      ((hp.continuousAt.eventually (eventually_mem_set.mpr hs)).and
        (hp.continuousAt_jnorm.eventually (gt_mem_nhds (by simp [L]))))
  refine ⟨.of_forall fun _ => .of_discrete, _, ht, fun i => k.factorial * g i * L^k,
    (hg.const_mul _).mul_const _, h.mono fun i hi y hy => ?_⟩
  have ⟨c, hc⟩ := hi _ hy.2.1
  refine ⟨c.comp y hy.1, (jnorm_comp c hy.1).trans ?_⟩
  have : 0 ≤ g i := (jnorm_nonneg ..).trans hc
  beta_reduce
  gcongr
  exact max_le hL hy.2.2.le

def Normal (f : Hy (ι → Fabric)) :=
  ∀ k : ℕ, Ev (∀ z, JetDominated Measure.count k f z)

/-- Uniformly bounded ℓ¹ summing weight. -/
structure Toll (w : Hy (ι → ℝ)) : Prop where
  pos : Ev (∀ i, 0 ≤ w i)
  sum : Ev (Summable w)
  total : (∑' i, w i) ≲ 1

variable [Nonempty ι] {w : Hy (ι → ℝ)}

lemma Normal.seen {f : Hy (ι → Fabric)} (hf : Normal f) (hw : Toll w)
    {β : Budget} {e : Hy Eye} {A : Hy ℝ}
    (he : ∀ k : ℕ, Ev (ContDiffAt ℝ k e.go 0))
    (h : ∀ i : Hy ι, Seen β e (A * w i) (f i)) :
    Seen β e A (pile f) := by
  let g : Hy (ι → ℝ) := fun i => A * w i
  have hg : Ev (Integrable g Measure.count) :=
    hw.sum.mono fun hs => integrable_count_iff.mpr (hs.mul_left _).norm
  have s : Ev ((∫ i, |g i| ∂Measure.count) = |A| * ∑' i, w i) := by
    filter_upwards [hw.pos, hg] with a hp hi
    rw [integral_countable hi.abs]
    simp [g, abs_mul, abs_of_nonneg (hp _), Measure.real, tsum_mul_left]
  intro k
  refine ((JetLoad.of_center (f := fun i y => f i (e.go y)) ?_
    (t := univ) (.of_forall (.of_forall fun _ => mem_univ _)) hg
    (fun i _ => h i k)).mono (by ugrow [s, hw.total])).integral
  filter_upwards [hf k, he k] with i hd hc using dom_pull hc (hd _)

/-- Local jet control, with arbitrary constant and budget depending on the ball. -/
def LocalBound {J : Type} (w : Hy (ι → ℝ)) (K : Hy (Set J))
    (f : Hy (ι → J → Fabric)) :=
  ∀ z : Hy X, ∃ β : Budget, ∃ A : Hy ℝ, ∀ (y : Hy X), Ev (rad (y - z) < 1) →
    ∀ t : Hy J, Ev (t ∈ K) → ∀ i : Hy ι, AllJetAt β (A * w i) (f i t) y

lemma LocalBound.here {J : Type} {K : Hy (Set J)} {f : Hy (ι → J → Fabric)}
    (h : LocalBound w K f) (hw : Toll w) (n : ℕ) :
    Ev (Here Measure.count K n f) := by
  have good : Ev (∀ t ∈ K, ∀ i, ContDiff ℝ n (f i t)) := by
    simp only [contDiff_iff_contDiffAt, ev_forall, ev_imp]
    intro t ht i z
    obtain ⟨_, _, p⟩ := h z
    exact (p z (.of_forall (by simp)) t ht i n).cd
  cases isEmpty_or_nonempty J
  · exact good.mono fun hg => ⟨hg, fun t => isEmptyElim t, fun _ =>
      ⟨_, integrable_zero _ _ _, .of_forall fun _ t => isEmptyElim t⟩⟩
  have bound : Ev (∀ z, ∃ g : ι → ℝ, Integrable g Measure.count ∧
      ∀ᶠ y in 𝓝 z, ∀ t ∈ K, ∀ i, jnorm n (f i t) y ≤ g i) := by
    rw [ev_forall]; intro z
    obtain ⟨β, A, p⟩ := h z
    obtain ⟨c, _, _, b⟩ := β.uniform (fun q : X × J × ι => rad (q.1-z) < 1 ∧ q.2.1 ∈ K)
      (fun q => jnorm n (f q.2.2 q.2.1) q.1) (fun q => A * w q.2.2)
      (fun q hq => (p _ (ev_and.mp hq).1 _ (ev_and.mp hq).2 _ n).bound)
    filter_upwards [b, hw.sum] with a b hw
    refine ⟨_, integrable_count_iff.mpr (((hw.mul_left A).abs.mul_left c).norm), ?_⟩
    have e : ∀ᶠ y in 𝓝 z, rad (y-z) < 1 :=
      ((continuous_rad.comp (continuous_id.sub continuous_const)).continuousAt.eventually
        (gt_mem_nhds (by simp)))
    exact e.mono fun y hy t ht i => (le_abs_self _).trans (b (y, t, i) ⟨hy, ht⟩)
  filter_upwards [good, bound] with i g b using ⟨g, fun _ _ _ => .of_discrete, b⟩

lemma normal (hw : Toll w) {f : Hy (ι → Fabric)}
    (h : ∀ z : Hy X, ∃ β : Budget, ∃ A : Hy ℝ, ∀ (y : Hy X), Ev (rad (y - z) < 1) →
      ∀ i : Hy ι, AllJetAt β (A * w i) (f i) y) :
    Normal f := by
  have hl : LocalBound (J := Unit) w univ (fun i _ => f i) := by
    intro z; obtain ⟨β, A, h⟩ := h z
    exact ⟨β, A, fun _ hy _ _ => h _ hy⟩
  exact fun n => (hl.here hw n).mono fun h => h.dom (mem_univ ())

lemma LocalBound.live {J : Type} [TopologicalSpace J] [FirstCountableTopology J]
    {K : Hy (Set J)} {f : Hy (ι → J → Fabric)}
    (h : LocalBound w K f) (hw : Toll w) (hf : ∀ i : Hy ι, Live K (f i)) :
    Live K (fun t => pile (fun i => f i t)) := by
  refine streams_iff.mpr (fun n => ?_)
  have hall : Ev (∀ i, On K n (f i)) := ev_forall.mpr fun i => streams_iff.mp (hf i) n
  filter_upwards [h.here hw n, hall] with i h hf using h.on hf

lemma Normal.covers [Zoom] {f : Hy (ι → Fabric)} (hf : Normal f) (hw : Toll w)
    {β : Budget} {m : Hy Selector} {r A : Hy ℝ} {z : Hy X} (hr : Ev (0 < r))
    (h : ∀ i : Hy ι, Covers β m r (A * w i) (f i) z) :
    Covers β m r A (pile f) z := by
  constructor
  · exact hf.seen hw (fun n => ((looks_lens hr (b := β) .rfl z).full hr n).cd) (fun i => (h i).thin)
  · exact fun hq => hf.seen hw (fun n => (plot_disk hr β z n).cd) (fun i => (h i).reg hq)

end

/-! ### Change of width -/

lemma radii (r : Hy ℝ) (z : Hy X) : R r z ≐ (|r| + rad z) := by
  have h : Ev (0 ≤ rad z ∧ rad z ≤ R r z ∧ |r| ≤ R r z ∧ R r z ≤ |r| + rad z) :=
    .of_forall ⟨rad_nonneg _, rad_le_R .., r_le_R .., R_le ..⟩
  ugrow [h]

section

variable {β : Budget} {r t : Hy ℝ} {z : Hy X}

lemma r_le (h : t ≲[β] r) (z : Hy X) : R t z ≲[β] R r z := by
  have hp : Ev (0 ≤ rad z) := .of_forall (rad_nonneg _)
  ugrow [hp, radii r z, radii t z, h]

lemma width_lens (hr : Ev (0 < r)) (ht : Ev (0 < t)) (h : t ≲[β] r) :
    Probes β (lens r 1 z) (lens t 1 z).go 0 := by
  have p := looks_lens ht (b := β) .rfl z
  -- Use the quadratic form characterization.
  refine (Looks.of_quad hr p.center ((p.full ht).mono (r_le h z)) ((p.quad ht).mono ?_)).probes
    hr (.of_forall zero_lt_one)
  have ht' : Ev (d t z ≤ |t| + |Q z| / R t z) := ht.mono fun e => d_le e _
  have hr' : Ev (|Q z| ≤ d r z * R r z) := hr.mono fun e => Q_le_d e _
  ugrow [ht', hr', h, r_le h z, sizes ht z, sizes hr z]

variable [Zoom] {m : Hy Selector} {A B : Hy ℝ} {f g : Hy Fabric}

lemma Covers.mono (hf : Covers β m r A f z) (h : A ≲[β] B) :
    Covers β m r B f z := ⟨hf.thin.mono h, fun p => (hf.reg p).mono h⟩

lemma Covers.regular (hr : Ev (0 < r)) (hf : Reg β r A f z) :
    Covers β m r A f z := ⟨hf.thin hr, fun _ => hf⟩

lemma Covers.sub (hf : Covers β m r A f z) (hg : Covers β m r A g z) :
    Covers β m r A (f - g) z := ⟨hf.thin.sub hg.thin, fun p => (hf.reg p).sub (hg.reg p)⟩

lemma Covers.width (hf : Covers β m r A f z) (hr : Ev (0 < r))
    (ht : Ev (0 < t)) (h : t ≲[β] r) :
    Covers β m t A f z :=
  ⟨hf.thin.weaken (width_lens hr ht h), fun p =>
    RoundAt.shrink (hf.reg p) (positive_R hr _) (r_le h _)⟩

lemma covers_shift (hr : Ev (0 < r)) (ht : Ev (0 < t))
    (hf : ∀ k : ℕ, Covers β m r (A / (1 + t/r)^k) f z) :
    Covers β m t A f z := by
  have hp : Ev (0 < 1 + t/r) := by filter_upwards [hr, ht] with i x y; positivity
  constructor
  · refine promote' hp (fun k => (hf k).thin.jet) (fun b _ h _ p => ?_)
    exact Seen.weaken (f := f) p (width_lens hr ht (by ugrow [h, hr, ht]))
  · intro q
    refine promote' hp (fun k => ((hf k).reg q).jet) (fun b _ h _ p => ?_)
    exact RoundAt.shrink (f := f) p (positive_R hr _) (r_le (by ugrow [h, hr, ht]) z)

lemma Break.blow (h : Break m z) (hr : Ev (0 < r)) :
    Break m (r • z) := by
  obtain ⟨k, hk, δ, hδ, c⟩ := h
  refine ⟨k, ?_, δ, hδ, ?_⟩
  · filter_upwards [hk, hr] with i hk hr
    rw [Pi.smul_apply, smul_eq_mul, mul_left_comm]
    exact mul_nonneg hr.le hk
  · filter_upwards [c, hr] with i c hr
    rwa [bearing_smul hr]

lemma Covers.send {c l : Hy ℝ} (hl : Ev (0 < l)) (hc : c ≲[β] B)
    (hf : Covers β m 1 A f (l • z)) :
    Covers β m l⁻¹ (B*A) (fun y => c • f (l • y)) z := by
  have he : Ev (1 = l * l⁻¹) := hl.mono fun h => (mul_inv_cancel₀ h.ne').symm
  constructor
  · exact (Thin.blow ((hf.thin).congr_point he (.of_forall rfl)) hl).const_smul hc
  · exact fun h =>
      (Reg.blow ((hf.reg (h.blow hl)).congr_point he (.of_forall rfl)) hl).const_smul hc

end

/-! ### Frequency decomposition -/

def dy (k : ℤ) : ℝ := (2 : ℝ)^k

lemma dy_pos (k : ℤ) : 0 < dy k := zpow_pos zero_lt_two _

lemma dy_add (k l : ℤ) : dy (k+l) = dy k * dy l := zpow_add₀ (by norm_num) _ _

lemma dy_neg (k : ℤ) : dy (-k) = (dy k)⁻¹ := zpow_neg _ _

lemma dy_lim : Tendsto (fun n : ℕ => dy n) atTop atTop := by
  simpa [dy] using tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)

lemma χ_sum (q : X) (hq : q ≠ 0) :
    HasSum (fun k => ψ ((dy k)⁻¹ • q)) 1 := by
  let b (k : ℤ) := χ (((2 : ℝ) * (dy k)⁻¹) • q)
  have e (k : ℤ) : ψ ((dy k)⁻¹ • q) = b (k+1) - b k := by
    dsimp [ψ, b]
    rw [smul_smul, dy_add, show dy 1 = 2 by simp [dy]]
    congr 3
    field_simp
  have hi : Tendsto (fun n : ℕ => b n) atTop (𝓝 1) := by
    simpa [Function.comp_def, b, χ_low (x := (0 : X)) (by simp)] using
      χ_cd.continuous.continuousAt.tendsto.comp
        ((dy_lim.inv_tendsto_atTop.const_mul 2).smul_const q)
  have lo : Tendsto (fun n : ℕ => b (-n)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [dy_lim.eventually (eventually_ge_atTop (1/rad q))] with n hn
    symm; apply χ_high
    rw [dy_neg, inv_inv, rad_smul, abs_of_pos (mul_pos zero_lt_two (dy_pos _))]
    linarith [(div_le_iff₀ (rad_pos_iff.mpr hq)).mp hn]
  rw [show (1 : ℝ) = (1-b 0) + (b 0 - 0) by ring]
  apply HasSum.of_nat_of_neg_add_one
  · refine (hasSum_iff_tendsto_nat_of_nonneg (fun _ => ψ_nonneg _) _).mpr
      ((hi.sub_const _).congr fun n => ?_)
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, e, ← ih, Nat.cast_succ]; ring
  · refine (hasSum_iff_tendsto_nat_of_nonneg (fun _ => ψ_nonneg _) _).mpr
      ((lo.const_sub _).congr fun n => ?_)
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, e, ← ih, Nat.cast_succ, show -(↑n+1 : ℤ)+1 = -n by omega]
      ring

lemma lp {g : X → C} (hg : Integrable g) :
    HasSum (fun k => ∫ q, ψ ((dy k)⁻¹ • q) • g q) (∫ q, g q) := by
  have nz : ∀ᵐ q : X ∂volume, q ≠ 0 := by simp [ae_iff]
  let F (k : ℤ) (q : X) := ψ ((dy k)⁻¹ • q)
  have hi (k) : Integrable fun q => F k q • g q := by
    have c : Continuous (F k) := ψ_cd.continuous.comp (by fun_prop)
    refine hg.mono (c.aestronglyMeasurable.smul hg.aestronglyMeasurable) ?_
    filter_upwards [nz] with q hq
    rw [norm_smul, Real.norm_of_nonneg (ψ_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (le_hasSum (χ_sum q hq) k (fun _ _ => ψ_nonneg _))
  have h : Tendsto (fun s : Finset ℤ => ∫ q, ∑ k ∈ s, F k q • g q) atTop (𝓝 (∫ q, g q)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ (.of_forall fun s =>
      (integrable_finsetSum _ (fun k _ => hi k)).aestronglyMeasurable) ?_ hg.norm ?_
    · refine .of_forall fun s => nz.mono fun q hq => ?_
      rw [← Finset.sum_smul, norm_smul, Real.norm_of_nonneg
        (Finset.sum_nonneg (fun _ _ => ψ_nonneg _))]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (sum_le_hasSum _ (fun _ _ => ψ_nonneg _) (χ_sum q hq))
    · filter_upwards [nz] with q hq
      have : HasSum (fun k => F k q • g q) (g q) := by
        simpa using (χ_sum q hq).smul_const (g q)
      exact this
  exact h.congr fun s => integral_finsetSum _ (fun k _ => hi k)

lemma lp_ift {g : X → C} (hg : Integrable g) (z : X) :
    HasSum (fun k => ift (fun q => ψ ((dy k)⁻¹ • q) • g q) z) (ift g z) := by
  unfold ift
  simp only [smul_comm (cis _) (ψ _)]
  exact (lp (integrable_ift_integrand hg z)).const_smul _

lemma P_smul (a : ℝ) (f : Fabric) (z : X) :
    flatP (fun y => a • f y) z = a • flatP f z := by
  have h (u : Fabric) (i : Fin 4) : pd i (fun y => a • u y) = fun y => a • pd i u y :=
    funext fun _ => pd_fun_const_smul _
  simp only [flatP, h, Matrix.mulVec_smul, ← Finset.smul_sum, smul_neg]

lemma P_blow (a : ℝ) (f : Fabric) (z : X) :
    flatP (blow a f) z = (a^2) • flatP f (a • z) := by
  have h (i j) : pd i (pd j (blow a f)) z = (a^2) • pd i (pd j f) (a • z) := by
    rw [show pd j (blow a f) = (fun y => a • blow a (pd j f) y) from
      funext fun y => pd_blow a f y _,
      pd_fun_const_smul, pd_blow, smul_smul, sq]
  simp only [flatP, h, Matrix.mulVec_smul, ← Finset.smul_sum, smul_neg]

variable (op : RadioOp)

/-- One packet. -/
def send (m : Selector) (f : Fabric) (k : ℤ) : Fabric :=
  fun z => dy k^2 • blow (dy k) (op.play m (scan (dy k) f)) z

lemma P_send {m : Selector} (hm : Switch m) {f : Fabric}
    (hc : Continuous f) (hs : HasCompactSupport f) (k : ℤ) (z : X) :
    flatP (send op m f k) z =
    re (ift (fun q => ψ ((dy k)⁻¹ • q) • ft (fun y => liftR (f y)) q) z) := by
  have hf : Integrable f := hc.integrable_of_hasCompactSupport hs
  let g (q) := ψ q • scan (dy k) f q
  have e (q : X) : ψ ((dy k)⁻¹ • q) • ft (fun y => liftR (f y)) q =
      g ((dy k)⁻¹ • q) := by simp only [g, scan, smul_inv_smul₀ (dy_pos k).ne']
  simp only [e]
  rw [ift_comp_smul _ (inv_pos.mpr (dy_pos k)), inv_inv, map_smul,
    Fintype.card_fin, inv_pow, inv_inv]
  unfold send
  rw [P_smul, P_blow, op.image hm (scan_cd _ hc hs) (scan_paired _ hf),
    smul_smul, ← pow_add]

lemma P_sum {m : Selector} (hm : Switch m) {f : Fabric}
    (hc : ContDiff ℝ (5 : ℕ) f) (hs : HasCompactSupport f) (z : X) :
    HasSum (fun k => flatP (send op m f k) z) (f z) := by
  have hc' := liftR.contDiff.comp hc
  have hs' := hs.comp_left (map_zero liftR)
  have hk : Fintype.card (Fin 4) < 5 := by simp
  have s := (lp_ift (integrable_ft hc' hs' hk) z).mapL re
  rw [ift_ft_of_compact hc' hs' hk] at s
  simp only [P_send op hm hc.continuous hs]
  exact s

/-- Wave from a single compact source. -/
def broadcast (m : Selector) (f : Fabric) : Fabric :=
  pile (send op m f)

/-! ### Estimates -/

/-- Weight decaying both ways. -/
def fee (k : ℤ) := dy (-|k|)

lemma fee_pos (k : ℤ) : 0 < fee k := dy_pos _

lemma fee_sum : Summable fee := by
  have h : Summable (fun i : ℕ => (2 : ℝ)⁻¹ ^ i) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  rw [summable_int_iff_summable_nat_and_neg]
  simp [fee, dy, ← inv_pow, h]

lemma fee_bound (i : Hy ℤ) :
    dy i ≲ fee i * (1 + dy i)^2 := by
  have h : Ev (fee i = dy i ∨ fee i = (dy i)⁻¹) := by
    apply Ev.of_forall; intro a
    rcases le_total i 0 with hi|hi
    · left; rw [fee, abs_of_nonpos hi, neg_neg]
    · right; rw [fee, abs_of_nonneg hi, dy_neg]
  have p : Ev (0 < dy i) := .of_forall (dy_pos _)
  rcases ev_or.mp h with h|h <;> ugrow [h, p]

lemma fee_add (i : ℤ) : HasSum (fun k => fee (i+k)) (∑' k, fee k) :=
  ((Equiv.addLeft i).hasSum_iff (f := fee)).mpr fee_sum.hasSum

lemma fee_toll (i : Hy ℤ) : Toll (fun k => fee (i+k)) where
  pos := .of_forall fun _ => (fee_pos _).le
  sum := .of_forall (fee_add _).summable
  total := (Bound.of_ev_eq (.of_forall (fee_add i).tsum_eq)).trans (.const _)

section

variable {β : Budget} {i k : Hy ℤ} {M A : Hy ℝ}
  {f : Hy Fabric} {z : Hy X}

/-- A compact source on scale M. -/
structure Packed (β : Budget) (M A : Hy ℝ) (f : Hy Fabric) : Prop where
  cd (n : ℕ) : Ev (ContDiff ℝ n f)
  supp : Ev (HasCompactSupport f)
  box : Boxed β A (fun y => f (M • y))

lemma rad_brk (q : X) : rad q ≤ brk q := by
  have e : q ⬝ᵥ q = ∑ i, q i ^ 2 := by simp only [dotProduct, sq]
  exact le_of_sq_le_sq (by rw [rad_sq, e, brk_sq]; linarith) (brk_nonneg _)

lemma Packed.scan (hf : Packed β M A f) (hm : Ev (0 < M))
    {l : Hy ℝ} (hl : Ev (0 < l)) {q : Hy X} (hq : Ev (q ∈ ringBand)) (n : ℕ) :
    AllJetAt β (M^4 * A / (1 + M*l)^n) (scan l f) q := by
  let g : Hy (X → C) := fun y => liftR (f (M • y))
  have hg : Boxed β A g := by
    refine ⟨?_, fun y => (hf.box.jet y).map liftR⟩
    obtain ⟨s, hs, h⟩ := hf.box.box
    exact ⟨s, hs, h.mono fun h _ hx => h (fun e => hx (by simp only [g, e, map_zero]))⟩
  have hp : Ev (1 ≤ brk ((M*l) • q) ∧ M*l*(1/2) ≤ brk ((M*l) • q) ∧ ‖q‖ ≤ 2) := by
    filter_upwards [hm, hl, hq] with a hm hl hq
    refine ⟨one_le_brk _, le_trans ?_ (rad_brk _), (norm_le_rad _).trans hq.2⟩
    rw [rad_smul, abs_of_pos (mul_pos hm hl)]
    exact mul_le_mul_of_nonneg_left hq.1 (by positivity)
  have hj : AllJetAt β (brk ((M*l) • q)) (fun y => (M*l) • y) q := by pjet [hp, hm, hl]
  have hb : 1 + M*l ≲[β] brk ((M*l) • q) := by ugrow [hp, hm, hl]
  have hn : Ev (0 < (1+M*l)^n) := by filter_upwards [hm, hl] with a hm hl; positivity
  refine (((hg.ft_plot hj n).const_smul (c := M^4) .rfl).mono (by ugrow [hb.pow n, hn])).congr ?_
  filter_upwards [hm] with a hm
  refine .of_forall fun y => ?_
  have e := ft_comp_smul (fun x => liftR (f x)) hm ((M*l) • y)
  rw [mul_smul, inv_smul_smul₀ hm.ne', Fintype.card_fin, ← mul_smul] at e
  dsimp [g, Radio.scan]
  rw [e, smul_inv_smul₀ (by positivity)]

lemma Packed.scan_cd (hf : Packed β M A f) (l : Hy ℝ) :
    Ev (ContDiff ℝ ∞ (Radio.scan l f)) := by
  filter_upwards [hf.cd 0, hf.supp] with i c s using Radio.scan_cd _ c.continuous s

variable [Zoom] {m : Hy Selector}

/-- The decay in frequency absorbs both differentiation and the thin
width change. -/
lemma Packed.send (hb : subp ≤ β) (hm : Selects m)
    (hf : Packed β (dy i) A f) (k : Hy ℤ) (z : Hy X) :
    Covers β m (dy i)
      (A * dy i ^ 3 / R (dy i) z * fee (i+k))
      (send op m f k) z := by
  let M : Hy ℝ := dy i
  let l : Hy ℝ := dy k
  have hM : Ev (0 < M) := .of_forall (dy_pos _)
  have hl : Ev (0 < l) := .of_forall (dy_pos _)
  refine covers_shift (hl.mono fun h => inv_pos.mpr h) hM (fun n => ?_)
  have h := op.estimate hb hm (hf.scan_cd l)
    (fun _ h => hf.scan hM hl h (n+3)) (l • z)
  refine (Covers.send hl (c := l^2) .rfl h).mono ?_
  change l^2 * (M^4 * A / (1+M*l)^(n+3) / R 1 (l • z)) ≲[β]
    A * M^3 / R M z * fee (i+k) / (1 + M/l⁻¹)^n
  have hd : Ev (dy (i+k) = M*l) := .of_forall (dy_add ..)
  have he : Ev (rad (l • z) = l * rad z) := by
    filter_upwards [hl] with a hl; rw [rad_smul, abs_of_pos hl]
  have h0 : Ev (0 ≤ rad z) := .of_forall (rad_nonneg _)
  have hp : Ev (0 < (1 + M*l)^n) := by filter_upwards [hM, hl] with a hm hl; positivity
  simp only [pow_add, div_inv_eq_mul]
  ugrow [hp, hM, hl, hd, he, h0, radii M z, radii 1 (l • z), fee_bound (i+k)]

omit [Zoom] in
lemma dy_lower (hi : Ev (0 ≤ i)) : Ev (1 ≤ dy i) :=
  hi.mono fun h => one_le_zpow₀ (by norm_num) h

lemma Packed.local_send (hb : subp ≤ β) (hi : Ev (0 ≤ i)) (hm : Selects m)
    (hf : Packed β (dy i) A f) (k : Hy ℤ) (z : Hy X) :
    AllJetAt β (A * dy i^2 * fee (i+k)) (Radio.send op m f k) z := by
  have hp : Ev (0 < dy i) := .of_forall (dy_pos _)
  have hs := sizes hp z
  refine (roundAt_one.mp (RoundAt.shrink
    ((hf.send op hb hm k z).thin.small hp)
    (positive_d hp z) (by ugrow [hs, dy_lower hi]))).mono ?_
  ugrow [hs]

lemma Packed.normal (hb : subp ≤ β) (hi : Ev (0 ≤ i)) (hm : Selects m)
    (hf : Packed β (dy i) A f) :
    Normal (Radio.send op m f) :=
  Radio.normal (fee_toll i) (fun _ => ⟨β, _, fun _ _ k => hf.local_send op hb hi hm k _⟩)

lemma Packed.est (hb : subp ≤ β) (hi : Ev (0 ≤ i)) (hm : Selects m)
    (hf : Packed β (dy i) A f) (z : Hy X) :
    Covers β m (dy i) (A * dy i^3 / R (dy i) z) (broadcast op m f) z :=
  (hf.normal op hb hi hm).covers (fee_toll i) (.of_forall (dy_pos _))
    (fun k => hf.send op hb hm k z)

lemma Packed.P (hb : subp ≤ β) (hi : Ev (0 ≤ i)) (hm : Selects m)
    (hf : Packed β (dy i) A f) :
    Ev (flatP (broadcast op m f) = f) := by
  filter_upwards [hf.normal op hb hi hm 2, switch hm, hf.cd 5, hf.supp] with a h hm hc hs
  exact funext fun z => (P_pile (h z)).unique (P_sum op hm hc hs z)

end

/-- A family of selectors. -/
structure Bank [Zoom] {J : Type} [TopologicalSpace J]
    (K : Hy (Set J)) (m : Hy (J → Selector)) : Prop where
  compact : Ev (IsCompact K)
  selects {t : Hy J} (ht : Ev (t ∈ K)) : Selects (m t)
  locally : Ev (∀ t ∈ K, ∀ᶠ s in 𝓝[K] t, m s = m t)

lemma Bank.live [Zoom] {J : Type} [TopologicalSpace J] [FirstCountableTopology J]
    {K : Hy (Set J)} {m : Hy (J → Selector)} (hm : Bank K m)
    {i : Hy ℤ} (hi : Ev (0 ≤ i)) {β : Budget} (hb : subp ≤ β)
    {A : Hy ℝ} {f : Hy (J → Fabric)} (hf : Live K f)
    (hp : ∀ t : Hy J, Ev (t ∈ K) → Packed β (dy i) A (f t))
    {s : Hy (Set X)} (hs : Ev (IsCompact s))
    (hsupp : Ev (∀ t ∈ K, Function.support (f t) ⊆ s)) :
    Live K (fun t => broadcast op (m t) (f t)) := by
  have h : LocalBound (fun k => fee (i+k)) K (fun k t => send op (m t) (f t) k) :=
    fun _ => ⟨β, _, fun _ _ t ht k => (hp t ht).local_send op hb hi (hm.selects ht) k _⟩
  refine h.live (fee_toll i) (fun k => (Live.constant _).smul ?_)
  have g : Live K (fun t => op.play (m t) (scan (dy k) (f t))) := by
    apply op.streams hm.compact _ hm.locally
    · refine ((hf.map liftR).ft hm.compact hs ?_).pre (.of_forall (by fun_prop))
      exact hsupp.mono fun h t ht _ hx => h t ht (fun e => hx (by simp only [e, map_zero]))
    · simp only [ev_forall, ev_imp]
      exact fun t ht => (hp t ht).scan_cd _
    · simp only [ev_forall, ev_imp]
      exact fun t ht => switch (hm.selects ht)
  exact g.pre (.of_forall (by fun_prop))

/-! ### Spacetime annuli -/

def spanN (n : ℕ) := dy n

lemma span_pos (n : ℕ) : 0 < spanN n := dy_pos _

lemma span_ge (n : ℕ) : 1 ≤ spanN n := one_le_zpow₀ (by norm_num) (by positivity)

def pad (n : ℕ) : X → ℝ := if n = 0 then χ else ψ

lemma pad_cd (n : ℕ) : ContDiff ℝ ∞ (pad n) := by
  unfold pad
  split
  · exact χ_cd
  · exact ψ_cd

def slice (f : Fabric) (n : ℕ) : Fabric :=
  fun z => pad n ((spanN n)⁻¹ • z) • f z

lemma slice_zero (f : Fabric) : slice f 0 = blackout (spanN 0) f := by
  rfl

lemma slice_succ (f : Fabric) (n : ℕ) :
    slice f (n+1) = blackout (spanN (n+1)) f - blackout (spanN n) f := by
  funext z
  simp only [slice, pad, Nat.succ_ne_zero, ↓reduceIte, ψ, Pi.sub_apply, blackout,
    smul_smul, sub_smul]
  rw [show 2 * (spanN (n+1))⁻¹ = (spanN n)⁻¹ by
    simp only [spanN, dy, zpow_natCast, pow_succ]
    field_simp]

lemma slice_lim (f : Fabric) (z : X) :
    Tendsto (fun n => ∑ i ∈ Finset.range n, slice f i z) atTop (𝓝 (f z)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have e (n : ℕ) : ∑ i ∈ Finset.range (n+1), slice f i z = blackout (spanN n) f z := by
    induction n with
    | zero => simp [slice_zero]
    | succ n ih => rw [Finset.sum_range_succ, ih, slice_succ, Pi.sub_apply]; abel

  simp only [e]
  simpa only [blackout, spanN, Pi.inv_apply, Function.comp_def, zero_smul,
    χ_low (x := (0 : X)) (by simp),
    one_smul] using
    (χ_cd.continuous.continuousAt.tendsto.comp
      (dy_lim.inv_tendsto_atTop.smul_const z)).smul_const (f z)

lemma pad_tsupport {n : ℕ} {z : X} (hz : z ∈ tsupport (pad n)) :
    rad z ≤ 2 ∧ (n = 0 ∨ 1/2 ≤ rad z) := by
  by_cases hn : n = 0
  · simp only [pad, hn, ↓reduceIte] at hz
    have h : Function.support χ ⊆ {z : X | rad z ≤ 2} :=
      fun _ hz => le_of_not_ge fun he => hz (χ_high he)
    exact ⟨closure_minimal h (isClosed_le continuous_rad continuous_const) hz, Or.inl hn⟩
  simp only [pad, hn, ↓reduceIte] at hz
  have h := closure_minimal ψ_support ring_compact.isClosed hz
  exact ⟨h.2, Or.inr h.1⟩

lemma slice_support (f : Fabric) (n : ℕ) :
    Function.support (slice f n) ⊆ Metric.closedBall 0 (2*spanN n) := by
  intro z hz
  have h : pad n ((spanN n)⁻¹ • z) ≠ 0 := fun e => hz (by rw [slice, e, zero_smul])
  have e := (pad_tsupport (subset_tsupport _ h)).1
  rw [rad_smul, abs_of_pos (inv_pos.mpr (span_pos _)), inv_mul_le_iff₀ (span_pos _), mul_comm] at e
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (norm_le_rad _).trans e

lemma slice_away {n : ℕ} (hn : n ≠ 0) (f : Fabric) :
    slice f n =ᶠ[𝓝 0] 0 := by
  have h : 0 ∉ tsupport (pad n) := fun hx => by
    have := (pad_tsupport hx).2.resolve_left hn
    norm_num at this
  have c : Tendsto (fun z : X => (spanN n)⁻¹ • z) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 (0 : X))).const_smul (spanN n)⁻¹
  exact (c.eventually (notMem_tsupport_iff_eventuallyEq.mp h)).mono
    fun z hz => by rw [slice, hz]; exact zero_smul _ _

section
variable [Zoom] [Early]

abbrev allowance (r : Hy ℝ) := Budget.subpow 0 (Zoom.b⁻¹ * r)

lemma large_mul {r : Hy ℝ} (hr : Ev (1 ≤ r)) :
    Huge 0 (Zoom.b⁻¹ * r) :=
  b_huge.mono (by
    filter_upwards [b_huge.pos, hr] using fun _ hp h => le_mul_of_one_le_right hp.le h)

lemma allow_mono {r t : Hy ℝ} (hr : Ev (1 ≤ r)) (ht : Ev (1 ≤ t))
    (h : r ≲ t) : allowance r ≤ allowance t := by
  rw [allowance, allowance, (large_mul hr).subpow_le_iff_poly_le (large_mul ht)]
  refine ((large_mul hr).poly_le_iff (Budget.poly_powers ..)).mpr ?_
  ugrow [h, (large_mul ht).same_poly]

lemma allow_sub {r : Hy ℝ} (hr : Ev (1 ≤ r)) : subp ≤ allowance r := by
  simpa [allowance, subp] using allow_mono (.of_forall le_rfl) hr (by ugrow [hr])

omit [Zoom] [Early] in
lemma reach1 (z : Hy X) : Ev (1 ≤ R 1 z) :=
  by apply Ev.of_forall; intro a; simpa using r_le_R 1 z

omit [Early] in
lemma source_cd {j : ℕ} {f : Hy Fabric} (hf : RegularSource j f) (k : ℕ) :
    Ev (ContDiff ℝ k f) := by
  simp only [contDiff_iff_contDiffAt, ev_forall]
  exact fun z => (hf z).cd (.of_forall zero_lt_one) _

lemma slices {j : ℕ} {f : Hy Fabric} (hf : RegularSource j f) (n : Hy ℕ) :
    Packed (allowance (spanN n)) (spanN n) (spanN n ^ j / spanN n ^ 3) (slice f n) := by
  let M : Hy ℝ := spanN n
  constructor
  · intro k
    filter_upwards [source_cd hf k] with a c
    exact (((pad_cd n).of_le (WithTop.coe_le_coe.mpr le_top)).comp (by fun_prop)).smul c
  · apply Ev.of_forall; intro a
    exact .of_support_subset_isCompact (isCompact_closedBall ..) (slice_support ..)
  have e : Ev ((fun y => slice f n (M • y)) = (fun y => pad n y • f (M • y))) :=
    .of_forall (funext fun _ => by rw [slice, inv_smul_smul₀ (span_pos _).ne'])
  apply boxed (isCompact_closedBall 0 2)
  · filter_upwards [e] with a e
    rw [e]
    intro y hy
    have h : pad n y ≠ 0 := fun h => hy (by simp only [h, zero_smul])
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_le_rad _).trans (pad_tsupport (subset_tsupport _ h)).1
  intro y hy

  by_cases ht : Ev (y ∈ tsupport (pad n))
  swap
  · apply AllJetAt.zero.congr
    filter_upwards [e, ev_not.mpr ht] with a e h
    rw [e]
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with x hx
    rw [hx, Pi.zero_apply, zero_smul]
  have hM : Ev (1 ≤ M) := .of_forall (span_ge _)
  have hx : Ev (0 ≤ rad y ∧ rad y ≤ 2 ∧ ‖y‖ ≤ 2 ∧ rad (M • y) = M * rad y) := by
    filter_upwards [ht, hM] with a ht hM
    rw [rad_smul, abs_of_nonneg (by linarith : 0 ≤ M)]
    exact ⟨rad_nonneg _, (pad_tsupport ht).1, (norm_le_rad _).trans (pad_tsupport ht).1, rfl⟩
  have cr : R 1 (M • y) ≐ M := by
    have hh : Ev (M = 1 ∨ 1/2 ≤ rad y) := by
      filter_upwards [ht] with a ht
      exact (pad_tsupport ht).2.imp_left (fun e => by simp [M, e, spanN, dy])
    rcases ev_or.mp hh with h|h <;> ugrow [h, hM, hx, radii 1 (M • y)]

  have cheap := allow_mono (reach1 _) hM cr.1
  have jm : AllJetAt (allowance M) 1 (pad n) y := by
    have : ∃ k : ℕ, Ev (pad n = pad k) := by
      by_cases h : Ev (n = 0)
      · exact ⟨0, h.mono fun h => h ▸ rfl⟩
      · exact ⟨1, (ev_not.mpr h).mono fun h => by simp [pad, h]⟩
    obtain ⟨k, hk⟩ := this
    exact (AllJetAt.of_compact (isCompact_closedBall ..)
      (fun _ _ => (pad_cd k).contDiffAt) hy).congr
      (hk.mono fun hk => hk ▸ .rfl)
  have jp := (Reg.plot (p := fun u => M • u) (x := y) (hf (M • y))
    (.of_forall zero_lt_one) (.of_forall rfl) (by pjet [hx, hM, cr])).mono_budget cheap
  refine ((jm.smul jp).mono ?_).congr (e.mono fun e => e.eventuallyEq)
  ugrow [hM, cr, cr.1.pow j]

end

/-- Cost summable over spacetime annuli. -/
def dues (n : ℕ) := ((n+1:ℝ)*(n+2:ℝ))⁻¹

lemma dues_pos (n : ℕ) : 0 < dues n := by unfold dues; positivity

lemma dues_sum : Summable dues := by
  apply summable_of_sum_range_le (fun n => (dues_pos n).le) (c := 1)
  have h (n : ℕ) : ∑ i ∈ Finset.range n, dues i = 1 - (n+1:ℝ)⁻¹ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, dues]
      push_cast
      field_simp
      ring
  intro n; rw [h]
  exact sub_le_self _ (by positivity)

lemma dues_toll : Toll dues where
  pos := .of_forall fun n => (dues_pos n).le
  sum := .of_forall dues_sum
  total := .const _

section
variable [Zoom] [Early]

lemma dues_ok (n : Hy ℕ) :
    1 ≲[allowance (spanN n)] dues n := by
  have hp : Ev (1 ≤ spanN n) := .of_forall (span_ge _)
  have h : Ev (0 ≤ (n:ℝ) ∧ Real.log 2 * n ≤ Real.log (Zoom.b⁻¹ * spanN n)) := by
    filter_upwards [b_huge.one_lt, hp] with i hi hp
    refine ⟨by positivity, ?_⟩
    rw [mul_comm, ← Real.log_pow]
    apply Real.log_le_log (by positivity)
    simp only [spanN, dy, zpow_natCast]
    exact le_mul_of_one_le_left (by positivity) hi.le
  have p : Ev (0 < Real.log 2) := .of_forall (Real.log_pos (by norm_num))
  unfold dues
  ugrow [h, p, (large_mul hp).log_subpow]

lemma switch_rate {x A r : Hy ℝ} {n : Hy ℕ} (hr : Ev (1 ≤ r))
    (h : x ≲[allowance (spanN n)] A)
    (hfar : Ev (r ≤ spanN n) → x ≲[allowance (spanN n)] A*r/spanN n) :
    x ≲[allowance r] A * dues n := by
  let M : Hy ℝ := spanN n
  have hp : Ev (1 ≤ M) := .of_forall (span_ge _)
  by_cases e : allowance M ≤ allowance r
  · ugrow [h, e, dues_ok n]
  have sr := large_mul hr
  have sm := large_mul hp
  rw [allowance, allowance, sm.subpow_le_iff_poly_le sr] at e
  -- B*r cheap in B*M allowance.
  have l := (sm.le_subpow_iff_not (Budget.poly_powers 0 (Zoom.b⁻¹*r))).mpr e
  have p : r ≺[allowance M] M := by
    ugrow [l, hr, hp, b_huge.pos, sr.same_poly, sm.one_strict]
  have le : Ev (r ≤ M) := by ugrow [hr, hp, p]
  have t : x ≺₀[allowance M] A * dues n := by ugrow [hfar le, dues_ok n, p, hp, hr]
  exact .of_abs_le (cheap_any t)

end

/-! ### Zero index of regularity: absolute double series -/

def packets (m : Selector) (f : Fabric) (z : X) (n : ℕ) (k : ℤ) :=
  send op m (slice f n) k z

lemma summable_bound : Summable (fun x : ℕ × ℤ => fee (x.1+x.2) * dues x.1) := by
  refine (summable_prod_of_nonneg (f := fun x : ℕ × ℤ => fee (x.1+x.2) * dues x.1) (fun x =>
    mul_nonneg (fee_pos _).le (dues_pos _).le)).mpr ?_
  refine ⟨fun n => (fee_add n).summable.mul_right (dues n), ?_⟩
  simp only [tsum_mul_right, (fee_add _).tsum_eq]
  exact dues_sum.mul_left _

lemma packets_summable [Zoom] [Early] {m : Hy Selector} (hm : Selects m) {f : Hy Fabric}
    (hf : RegularSource 0 f) (z : Hy X) :
    Ev (Summable (Function.uncurry (packets op m f z))) := by
  have h (n : Hy ℕ) (k : Hy ℤ) :
      ‖packets op m f z n k‖ ≲[allowance 1] fee (n+k) * dues n := by
    have p : Ev (1 ≤ spanN n) := .of_forall (span_ge _)
    have e := ((slices hf n).local_send op (i := Int.ofNat n) (allow_sub p)
      (.of_forall (Int.natCast_nonneg _)) hm k z).val
    change ‖packets op m f z n k‖ ≲[allowance (spanN n)]
      spanN n ^ 0 / spanN n ^ 3 * spanN n^2 * fee (n+k) at e
    exact switch_rate (.of_forall le_rfl) (by ugrow [e, p]) (fun _ => by ugrow [e, p])

  obtain ⟨c, _, _, b⟩ := (allowance 1).uniform (fun x : ℕ × ℤ => True)
    (fun x => ‖packets op m f z x.1 x.2‖) (fun x => fee (x.1+x.2)*dues x.1)
    (fun _ _ => h _ _)
  exact b.mono fun b => (summable_bound.abs.mul_left c).of_norm_bounded
    (fun x => (le_abs_self _).trans (b x trivial))

lemma blackout_good {f : Fabric} (hf : Continuous f) (n : ℕ) :
    Continuous (blackout (spanN n) f) ∧ HasCompactSupport (blackout (spanN n) f) := by
  refine ⟨(χ_cd.continuous.comp (by fun_prop)).smul hf, ?_⟩
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2*spanN n))
  intro z hz
  have h : rad ((spanN n)⁻¹ • z) ≤ 2 :=
    le_of_not_ge fun e => hz (by rw [blackout, χ_high e, zero_smul])
  rw [rad_smul, abs_of_pos (inv_pos.mpr (span_pos _)), inv_mul_le_iff₀ (span_pos _), mul_comm] at h
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (norm_le_rad _).trans h

lemma slice_good {f : Fabric} (hf : Continuous f) (n : ℕ) :
    Continuous (slice f n) ∧ HasCompactSupport (slice f n) :=
  ⟨((pad_cd n).continuous.comp (by fun_prop)).smul hf,
    .of_support_subset_isCompact (isCompact_closedBall ..) (slice_support ..)⟩

lemma partial_hear {f : Fabric} (hf : Continuous f) {r : Receiver} (hr : Tuned r) (l : ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range (n+1), hear r (scan l (slice f i)) =
      hear r (scan l (blackout (spanN n) f)) := by
  induction n with
  | zero => simp [slice_zero]
  | succ n ih =>
    obtain ⟨c, s⟩ := blackout_good hf n
    obtain ⟨c', s'⟩ := slice_good hf (n+1)
    rw [Finset.sum_range_succ, ih, ← hear_scan_add hr l
      (c.integrable_of_hasCompactSupport s) (c'.integrable_of_hasCompactSupport s'),
      slice_succ, add_sub_cancel]

/-- Changes only at directions away from S. -/
def Changed (S : Set Y) (m m' : Selector) :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ h w, rad w = 1 → m h w ≠ m' h w →
    ∀ v ∈ S, rad v = 1 → δ ≤ rad (w-v)

lemma total_packets_eq {f : Fabric} (hf : Continuous f) {m m' : Selector}
    (hm : Switch m) (hm' : Switch m') (S : Set Y) (hc : Changed S m m')
    (z : X)
    (hs : Summable (Function.uncurry (packets op m f z)))
    (hs' : Summable (Function.uncurry (packets op m' f z)))
    (hd : ∀ l : ℝ, 0 < l → ∀ r : Receiver, Tuned r → Guarded S r →
      Tendsto (fun s => hear r (scan l (blackout s f))) atTop (𝓝 0)) :
    ∑' n, ∑' k, packets op m f z n k = ∑' n, ∑' k, packets op m' f z n k := by
  rw [← hs.tsum_comm, ← hs'.tsum_comm]
  refine tsum_congr (fun k => ?_)
  obtain ⟨r, hr, supp, e⟩ := op.changePlay hm hm' (dy k • z)
  have hg : Guarded S r := by
    obtain ⟨δ, hδ, h⟩ := hc
    refine ⟨δ, hδ, fun η hη => ?_⟩
    have hn : η ≠ 0 := fun e => hr.zero (e ▸ subset_tsupport _ hη)
    obtain ⟨t, ht⟩ := supp η hη
    exact h t _ (rad_dir hn) ht
  have ch (n) : packets op m f z n k - packets op m' f z n k =
      dy k ^ 2 • re (hear r (scan (dy k) (slice f n))) := by
    have h := slice_good hf n
    simp only [packets, send, blow, ← smul_sub, e _ (scan_cd _ h.1 h.2)]
  have t : Tendsto (fun n => ∑ i ∈ Finset.range n,
      (packets op m f z i k - packets op m' f z i k)) atTop
      (𝓝 ((∑' i, packets op m f z i k) - (∑' i, packets op m' f z i k))) :=
    ((hs.prod_symm.prod_factor k).hasSum.sub (hs'.prod_symm.prod_factor k).hasSum).tendsto_sum_nat
  refine sub_eq_zero.mp (tendsto_nhds_unique t ?_)
  rw [← tendsto_add_atTop_iff_nat 1]
  simp only [ch, ← Finset.smul_sum, ← map_sum, partial_hear hf hr]
  simpa only [Function.comp_def, map_zero, smul_zero, spanN] using
    ((re.continuous.continuousAt.tendsto.comp
      ((hd _ (dy_pos k) r hr hg).comp dy_lim)).const_smul (dy k ^ 2))

section
variable [Zoom] [Early]

lemma wave_sum {m : Hy Selector} (hm : Selects m) {j : ℕ} {f : Hy Fabric}
    (hf : RegularSource j f) :
    Ev (∀ n z, broadcast op m (slice f n) z = ∑' k, packets op m f z n k) := by
  rw [ev_forall]
  intro n
  have h := (slices hf n).normal op (i := Int.ofNat n)
    (allow_sub (.of_forall (span_ge _))) (.of_forall (Int.natCast_nonneg _)) hm
  filter_upwards [h 0] with i h z using (count_hasSum (h z).integrable).tsum_eq.symm

lemma quadratic_eq [ReceptionTheory] {m m' : Hy Selector} (hm : Selects m)
    (hm' : Selects m') {S : Hy (Set Y)} {f : Hy Fabric}
    (hf : RegularSource 0 f) (hq : Quadratic S f) (hc : Ev (Changed S m m')) :
    Ev (∀ z, ∑' n, broadcast op m (slice f n) z =
      ∑' n, broadcast op m' (slice f n) z) := by
  rw [ev_forall]
  intro z
  filter_upwards [wave_sum op hm hf, wave_sum op hm' hf, switch hm, switch hm',
    source_cd hf 0, hc, packets_summable op hm hf z, packets_summable op hm' hf z,
    ReceptionTheory.dead hq] with i h h' hm hm' hf hc hs hs' hd
  simp only [h, h']
  exact total_packets_eq op hf.continuous hm hm' S hc z hs hs' hd

end

end

/-!
## Solving by spatial annuli and Taylor subtraction
-/

open Taylor

section Caps

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {j : ℕ} {f : X → E}

/-- Taylor cut, excluding endpoint. -/
def cap : (j : ℕ) → (X → E) → X → E
  | 0 => fun _ => 0
  | n+1 => Taylor.cut n

lemma cap_cd {k : ℕ∞ω} : ContDiff ℝ k (cap j f) := by
  cases j
  · exact contDiff_const
  · exact isPoly_cut.contDiff

lemma cap_eq0 : cap (j+1) f 0 = f 0 := cut_at_zero

lemma pd_cap (i : Fin 4) (hf : ContDiff ℝ j f) :
    pd i (cap j f) = cap (j-1) (pd i f) := by
  match j with
  | 0 =>
    funext x
    exact pd_const _
  | 1 =>
    rw [show cap 1 f = fun _ => f 0 from funext fun _ => cut_zero]
    funext x
    exact pd_const _
  | n+2 =>
    exact pd_cut (hf.contDiffAt.of_le (by exact_mod_cast Nat.le_succ _)) i

lemma cap_map (L : E →L[ℝ] F) (hf : ContDiff ℝ j f) (x : X) :
    cap j (fun y => L (f y)) x = L (cap j f x) := by
  cases j
  · simp [cap]
  exact congrFun (cut_clm L (hf.contDiffAt.of_le (by simp))) x

lemma cap_vanish (hf : f =ᶠ[𝓝 0] 0) : cap j f = 0 := by
  cases j
  · rfl
  exact (part_congr hf).trans part_zero

end Caps

lemma P_cap {j : ℕ} {f : Fabric} (hf : ContDiff ℝ (j+2 : ℕ) f) :
    flatP (cap j f) = cap (j-1-1) (flatP f) := by
  let D (f : Fabric) x (i : Fin 4 × Fin 4) := pd i.1 (pd i.2 f) x
  let L (i) : ((Fin 4 × Fin 4) → H) →L[ℝ] H := ContinuousLinearMap.proj i
  let P := -(∑ i : Fin 4, ∑ l : Fin 4, (actR (flatCoeff i l)).comp (L (i, l)))
  have e (f : Fabric) : flatP f = fun x => P (D f x) := by
    funext x
    simp only [P, neg_apply, sum_apply]
    rfl
  have c l : ContDiff ℝ (j+1 : ℕ) (pd l f) := hf.pd l (by norm_cast)
  have dc : ContDiff ℝ (j-1-1 : ℕ) (D f) :=
    contDiff_pi.mpr fun i => (c _).pd _ (by norm_cast; omega)
  rw [e, e]
  funext x
  rw [cap_map P dc]
  congr 1
  funext i
  change pd _ (pd _ (cap j f)) x = L i (cap (j-1-1) (D f) x)
  rw [← cap_map (L i) dc x, pd_cap _ (hf.of_le (by simp)), pd_cap _ ((c _).of_le (by norm_cast; omega))]
  rfl

lemma P_sub {f g : Fabric} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    flatP (f - g) = flatP f - flatP g := by
  funext z
  rw [Pi.sub_apply, flatP_eq hf.contDiffAt, flatP_eq hg.contDiffAt,
      flatP_eq (f := f-g) (hf.sub hg).contDiffAt, iteratedFDeriv_sub_apply, map_sub]
  · simpa using (hf.contDiffAt (x := z))
  · simpa using (hg.contDiffAt (x := z))

/-! ### Two-scale Taylor estimates -/

lemma via_center {f : Fabric} (hf : ContDiff ℝ 1 f) (x : X) :
    f 0 + (∫ t in Icc (0 : ℝ) 1, ∑ i, x i • pd i f (t • x)) = f x := by
  simp only [← fderiv_apply_eq_sum_pd]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => f (t • x))]
  · simp
  · exact fun t _ => (hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt _
      (by simpa using (hasDerivAt_id' t).smul_const x)
  · exact (((hf.continuous_fderiv one_ne_zero).comp
      (continuous_id'.smul continuous_const)).clm_apply continuous_const).intervalIntegrable ..

section

variable {β : Budget} {r M A : Hy ℝ} {f : Hy Fabric} {z : Hy X}

def RoundBall (β : Budget) (r A : Hy ℝ) (f : Hy Fabric) : Prop :=
  ∀ z : Hy X, ‖z‖ ≲[β] r → RoundAt β r A f z

lemma round_of_pd (hr : Ev (0 < r)) (hc : Ev (ContDiff ℝ 1 f))
    (h₀ : ‖f 0‖ ≲[β] A) (hd : ∀ i : Fin 4, RoundBall β r (A / r) (pd i f)) :
    RoundBall β r A f := by
  intro z hz
  let g : Hy (X → ℝ → H) := fun y t => ∑ i, (z+r • y) i • pd i f (t • (z+r • y))
  have hg : AllJetAt β A (fun y => ∫ t in Icc (0:ℝ) 1, g y t) 0 := by
    refine (AllJetAt.setIntegral_compact (A := A) (.of_forall (fun [_] => isCompact_Icc)) ?_).mono (by ugrow [])
    intro t ht
    have hts : Ev (0 ≤ t ∧ t ≤ 1) := ht
    have tp : Ev (‖((0:X), t)‖ ≤ 1) := hts.mono fun h => by
      simpa [Prod.norm_def, Real.norm_of_nonneg h.1] using h.2
    have h : ‖t • z‖ ≲[β] r := by
      simp only [norm_smul]
      ugrow [hz, hts, tp]
    unfold Function.uncurry g
    apply AllJetAt.sum
    intro i _
    have j : AllJetAt β (A/r) (fun p : X × ℝ => pd i f (p.2 • (z+r • p.1))) (0, t) :=
      (hd i _ h).probe ((probes_disk hr).mpr ⟨.of_forall (by simp), by pjet [hz, h, hts, tp]⟩)
    pjet [j, hz, hr, hts, tp]
  apply ((AllJetAt.const h₀).add hg).congr
  filter_upwards [hc] with a hc
  exact .of_forall fun y => (via_center hc _).symm

def Lamp (β : Budget) (r A : Hy ℝ) (f : Hy Fabric) : Prop :=
  ∀ z : Hy X, RoundAt β r A f z

lemma Lamp.cd (hf : Lamp β M A f) (hm : Ev (0 < M)) (n : ℕ) :
    Ev (ContDiff ℝ n f) := by
  simp only [contDiff_iff_contDiffAt, ev_forall]
  exact fun z => (hf z).cd hm n

lemma Lamp.pd (hf : Lamp β M A f) (hm : Ev (0 < M)) (i : Fin 4) :
    Lamp β M (A/M) (pd i f) := fun z => (hf z).pd hm i

lemma tail_near (j : ℕ) (hr : Ev (0 < r)) (hm : Ev (0 < M)) (h : r ≲[β] M)
    (hf : Lamp β M A f) :
    RoundBall β r (A*(r/M)^j) (f - cap j f) := by
  induction j generalizing f A with
  | zero =>
    simpa [cap] using show RoundBall β r A f from fun z _ => (hf z).shrink hm h
  | succ j ih =>
    have c : Ev (ContDiff ℝ 1 f) := by simpa using hf.cd hm 1
    refine round_of_pd hr (c.mono fun h => h.sub cap_cd) (by simp [cap_eq0]; ugrow []) ?_
    intro i z hz
    apply (((ih (hf.pd hm i)) z hz).mono ?_).congr
    · filter_upwards [c, hf.cd hm (j+1)] with a c d
      filter_upwards with x
      rw [pd_sub (c.differentiable one_ne_zero _) (cap_cd.differentiable one_ne_zero _),
          pd_cap _ d]
      rfl
    · simp only [pow_succ]
      ugrow [hr, hm]

lemma cap_far (j : ℕ) (hr : Ev (0 < r)) (hm : Ev (0 < M)) (h : M ≲[β] r)
    (hf : Lamp β M A f) :
    RoundBall β r (A*(r/M)^j * M/r) (cap j f) := by
  induction j generalizing f A with
  | zero =>
    exact fun _ _ => Seen.zero
  | succ j ih =>
    refine round_of_pd hr (.of_forall cap_cd) ?_ ?_
    · simp only [cap_eq0, pow_succ]
      have : 1 ≲[β] r/M := by ugrow [h, hr, hm]
      have : 1 ≲[β] (r/M)^j := by simpa using this.pow j
      exact (hf 0).val.trans (by ugrow [hr, hm, this])
    intro i z hz
    apply (((ih (hf.pd hm i)) z hz).mono ?_).congr
    · exact (hf.cd hm (j+1)).mono fun c => (pd_cap i c).eventuallyEq
    · simp only [pow_succ]
      ugrow [hr, hm]

end

lemma onepos : Ev (0 < (1:ℝ)) := .of_forall zero_lt_one

section

variable [Zoom] {β : Budget} {m : Hy Selector} {j : ℕ} {M : Hy ℝ}
  {f g : Hy Fabric} {z : Hy X}

def Channel (β : Budget) (m : Hy Selector) (j : ℕ) (M : Hy ℝ) (f : Hy Fabric) : Prop :=
  ∀ z : Hy X, Covers β m M (M^j / R M z) f z

lemma Channel.lamp (hf : Channel β m j M f) (hm : Ev (0 < M)) :
    Lamp β M (M^j/M) f := by
  intro z
  have h := sizes hm z
  exact (((hf z).thin.small hm).shrink (positive_d hm z) (by ugrow [h])).mono (by ugrow [h])

lemma Channel.far (hf : Channel β m j M f) (hm : Ev (1 ≤ M)) (h : M ≲[β] R 1 z) :
    Covers β m 1 (R 1 z ^ j / R M z) f z := by
  have hm' : Ev (0 < M) := hm.mono fun h => by linarith
  exact ((hf z).width hm' onepos (by ugrow [hm])).mono (by ugrow [h.pow j])

lemma Channel.tail (hf : Channel β m j M f) (hm : Ev (1 ≤ M)) (z : Hy X) :
    Covers β m 1 (R 1 z ^ j / R M z) (f - cap j f) z := by
  have hr := positive_R onepos z
  have hz : ‖z‖ ≲[β] R 1 z := by ugrow [reach 1 z]
  have hm' : Ev (0 < M) := hm.mono fun h => by linarith
  by_cases h₁ : Ev (R 1 z ≤ M)
  · have h : R 1 z ≲[β] M := by ugrow [h₁, hr]
    apply Covers.regular onepos
    apply (tail_near j hr hm' h (hf.lamp hm') z hz).mono
    simp only [div_pow]
    have hp : Ev (0 < M^j ∧ 0 ≤ rad z) := hm'.mono fun h => ⟨pow_pos h _, rad_nonneg _⟩
    ugrow [hm, h, hr, hp, radii 1 z, radii M z]
  · have hh : Ev (M < R 1 z) := (ev_not.mpr h₁).mono fun h => lt_of_not_ge h
    have h : M ≲[β] R 1 z := by ugrow [hh, hm]
    apply (hf.far hm h).sub
    apply Covers.regular onepos
    apply (cap_far j hr hm' h (hf.lamp hm') z hz).mono
    simp only [div_pow]
    have hp : Ev (0 < M^j ∧ 0 ≤ rad z) := hm'.mono fun h => ⟨pow_pos h _, rad_nonneg _⟩
    ugrow [hm, h, hr, hp, radii 1 z, radii M z]

lemma Covers.congr {A : Hy ℝ} (hf : Covers β m M A f z) (he : Ev (g = f)) :
    Covers β m M A g z :=
  ⟨hf.thin.congr (he.mono fun e => e.eventuallyEq),
   fun h => (hf.reg h).congr (he.mono fun e => e.eventuallyEq)⟩
end

/-! ### Assemble solution -/

variable (op : RadioOp)

def layerWave (m : Selector) (f : Fabric) (n : ℕ) : Fabric :=
  broadcast op m (slice f n)

def layerOut (m : Selector) (j : ℕ) (f : Fabric) (n : ℕ) : Fabric :=
  let u := layerWave op m f n
  if n = 0 then u else u - cap j u

def solution (m : Selector) (j : ℕ) (f : Fabric) : Fabric :=
  pile (layerOut op m j f)

lemma span_large (n : Hy ℕ) : Ev (1 ≤ spanN n) := .of_forall (span_ge _)
lemma int_nn (n : Hy ℕ) : Ev (0 ≤ (n:ℤ)) := .of_forall (Int.natCast_nonneg _)

section

variable [Zoom] [Early] {m : Hy Selector} {f : Hy Fabric} {j : ℕ}

lemma layer_channel (hm : Selects m) (hf : RegularSource j f) (n : Hy ℕ) :
    Channel (allowance (spanN n)) m j (spanN n) (layerWave op m f n) := by
  intro z
  apply ((slices hf n).est op (allow_sub (span_large n)) (int_nn n) hm z).mono
  unfold spanN
  ugrow []

lemma layer_P (hm : Selects m) (hf : RegularSource j f) (n : Hy ℕ) :
    Ev (flatP (layerOut op m j f n) = slice f n) := by
  have c := ((layer_channel op hm hf n).lamp (.of_forall (span_pos _))).cd
    (.of_forall (span_pos _)) (j+2)
  filter_upwards [c, (slices hf n).P op (allow_sub (span_large n)) (int_nn n) hm] with a c e
  change flatP (layerWave op m f n) = _ at e
  simp only [layerOut]
  split
  · exact e
  · rename_i hn
    rw [P_sub (c.of_le (by norm_cast; omega)) cap_cd, P_cap c, e, cap_vanish (slice_away hn _),
        sub_zero]

lemma budget_out {n : Hy ℕ} {e : Hy Eye} (z : Hy X)
    (h : Seen (allowance (spanN n)) e (R 1 z ^ j / R (spanN n) z) f) :
    Seen (flat z) e (R 1 z ^ j / R 1 z * dues n) f := by
  have hm : Ev (0 < spanN n) := .of_forall (span_pos _)
  intro k
  refine ⟨(h k).cd, switch_rate (reach1 z) ((h k).bound.trans ?_) (fun _ => (h k).bound.trans ?_)⟩
  all_goals
    ugrow [sizes hm z, reach1 z,
      r_le (show 1 ≲[allowance (spanN n)] spanN n by ugrow [span_large n]) z]

lemma out_covers (hm : Selects m) (hf : RegularSource j f) (n : Hy ℕ) (z : Hy X) :
    Covers (flat z) m 1 (R 1 z ^ j / R 1 z * dues n) (layerOut op m j f n) z := by
  have l := layer_channel op hm hf n
  have h : Covers (allowance (spanN n)) m 1 (R 1 z ^ j / R (spanN n) z) (layerOut op m j f n) z := by
    by_cases hn : Ev (n = 0)
    · have : Ev (spanN n = 1) := hn.mono fun h => by simp [h, spanN, dy]
      exact (l.far (span_large _) (by ugrow [this, reach1 z])).congr
        (hn.mono fun h => ite_eq_left h)
    · exact (l.tail (span_large _) z).congr ((ev_not.mpr hn).mono fun h => ite_eq_right h)
  exact ⟨budget_out z h.thin, fun g => budget_out z (h.reg g)⟩

omit [Zoom] [Early] in
lemma r_local (z y : Hy X) (hy : Ev (rad (y-z) < 1)) : R 1 y ≲ R 1 z := by
  have h : Ev (0 ≤ rad z ∧ 0 ≤ rad y ∧ rad y ≤ 1+rad z) := hy.mono fun h =>
    ⟨rad_nonneg _, rad_nonneg _, by
      have := rad_add_le (y-z) z
      rw [sub_add_cancel] at this
      linarith⟩
  ugrow [h, radii 1 z, radii 1 y]

lemma out_jet (hm : Selects m) (hf : RegularSource j f) (n : Hy ℕ)
    (z y : Hy X) (hy : Ev (rad (y-z) < 1)) :
    AllJetAt (flat z) (R 1 z ^ j * dues n) (layerOut op m j f n) y := by
  rw [← roundAt_one]
  apply (((out_covers op hm hf n y).thin.small onepos).shrink
    (positive_d onepos y) (by ugrow [sizes onepos y])).mono _ |>.mono_budget
      (allow_mono (reach1 _) (reach1 _) (r_local _ _ hy))
  ugrow [reach1 y, (r_local _ _ hy).pow j]

lemma out_normal (hm : Selects m) (hf : RegularSource j f) :
    Normal (layerOut op m j f) := by
  exact normal dues_toll (fun z => ⟨_, _, fun y hy n => out_jet op hm hf n z y hy⟩)

lemma solution_covers (hm : Selects m) (hf : RegularSource j f) (z : Hy X) :
    Covers (flat z) m 1 (R 1 z ^ j / R 1 z) (solution op m j f) z :=
  (out_normal op hm hf).covers dues_toll onepos (fun n => out_covers op hm hf n z)

lemma solution_regular (hm : Selects m) (hf : RegularSource j f) :
    RegularSolution j f (solution op m j f) := by
  refine ⟨?_, fun z => (solution_covers op hm hf z).thin⟩
  have h : Ev (∀ n, flatP (layerOut op m j f n) = slice f n) :=
    ev_forall.mpr (fun n => layer_P op hm hf n)
  filter_upwards [h, out_normal op hm hf 2] with a h d
  funext z
  have s := P_pile (d z)
  simp only [h] at s
  exact tendsto_nhds_unique s.tendsto_sum_nat (slice_lim _ _)

lemma solution_eq_series (hm : Selects m) (hf : RegularSource 0 f) :
    Ev (∀ z, solution op m 0 f z = ∑' n, broadcast op m (slice f n) z) := by
  filter_upwards [out_normal op hm hf 0] with a h z
  have s := (count_hasSum (h z).integrable).tsum_eq.symm
  exact s.trans (tsum_congr fun n => by simp [layerOut, cap, layerWave])

lemma solution_eq [ReceptionTheory] (hm : Selects m) {m' : Hy Selector} (hm' : Selects m')
    {S : Hy (Set Y)} (hf : RegularSource 0 f) (hq : Quadratic S f) (hc : Ev (Changed S m m')) :
    Ev (solution op m 0 f = solution op m' 0 f) := by
  filter_upwards [solution_eq_series op hm hf, solution_eq_series op hm' hf,
    quadratic_eq op hm hm' hf hq hc] with a e e' q
  funext z
  rw [e, e', q]
end

/-! ### Parameter continuity -/

section

variable {J : Type} [TopologicalSpace J] {K : Hy (Set J)} {f : Hy (J → Fabric)}

lemma Live.pds (hf : Live K f) (l : List (Fin 4)) : Live K (fun t => pds l (f t)) := by
  induction l with
  | nil => exact hf
  | cons i l ih =>
    intro t ht x hx
    exact (ih ht hx).fderiv.clm_apply (Arrives.constant (Pi.single i 1))

lemma Live.cap (hf : Live K f) (j : ℕ) : Live K (fun t => cap j (f t)) := by
  intro t ht x _
  cases j
  · exact Arrives.constant 0
  rename_i n
  let term (s : Multiset (Fin 4)) : Hy (J → Fabric) := fun t y => mon s y • Taylor.coeff (f t) s
  suffices ∀ u : Finset _, Arrives K (fun t y => ∑ s ∈ u, term s t y) t x from this _
  intro u
  induction u using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Arrives.constant 0
  | insert s _ hs ih =>
    simp only [Finset.sum_insert hs]
    apply Arrives.add _ ih
    apply Arrives.smul (Arrives.fixed (fun _ => .of_forall (contDiff_mon s).contDiffAt))
    apply Arrives.const
    filter_upwards [((hf.pds s.toList).arrives ht 0).tends] with i h
    exact h.comp (tendsto_id.prodMk tendsto_const_nhds)

lemma solution_live [FirstCountableTopology J] [Zoom] [Early] {j : ℕ}
    {m : Hy (J → Selector)} (hm : Bank K m) (hf : Live K f)
    (hg : ∀ t : Hy J, Ev (t ∈ K) → RegularSource j (f t)) :
    Live K (fun t => solution op (m t) j (f t)) := by
  apply LocalBound.live _ dues_toll (f := fun n t => layerOut op (m t) j (f t) n)
  swap
  · exact fun z => ⟨_, _, fun y hy t ht n => out_jet op (hm.selects ht) (hg t ht) n z y hy⟩
  intro n
  let g : Hy (J → Fabric) := fun t => layerWave op (m t) (f t) n
  have s : Live K (fun t => slice (f t) n) := by
    intro t ht z hz
    have c : Arrives K (fun _ y => pad n ((spanN n)⁻¹ • y)) t z := by
      apply Arrives.fixed
      intro k
      exact .of_forall (by
        intro
        apply ContDiff.contDiffAt
        exact ((pad_cd _).of_le (WithTop.coe_le_coe.mpr le_top)).comp (by fun_prop))
    exact c.smul (hf ht hz)
  have a : Live K g :=
    hm.live op (int_nn n) (allow_sub (span_large n)) s (fun t h => slices (hg t h) n)
      (.of_forall (fun [_] => isCompact_closedBall ..)) (.of_forall (fun [_] _ _ => slice_support ..))
  by_cases h : Ev (n = 0)
  · exact a.congr (h.mono fun e _ _ => (ite_eq_left e).symm)
  · have : Live K (fun t => g t - cap j (g t)) :=
      fun _ ht _ hz => (a ht hz).sub ((a.cap j) ht hz)
    exact this.congr ((ev_not.mpr h).mono fun e _ _ => (ite_eq_right e).symm)
end

lemma χ_jet {β : Budget} (z : Hy Y) : AllJetAt β 1 χ z := by
  by_cases h : Ev (z ∈ tsupport χ)
  · exact .of_compact χ_compact (fun _ _ => χ_cd.contDiffAt) h
  · exact AllJetAt.zero.congr ((ev_not.mpr h).mono fun h =>
      notMem_tsupport_iff_eventuallyEq.mp h)

lemma shift_jet {β : Budget} (z : Hy Y) : AllJetAt β 1 (fun y => y-z) z := by
  simp only [sub_eq_neg_add]
  apply AllJetAt.comp_add_left (f := fun y => y)
  simp
  pjet []

/-! ### Selector change -/

lemma change_selects [Zoom] {m : Hy Selector} (hm : Selects m)
    {S : Hy (Set Y)} {w : Hy Y} (hc : Clear S w) (h : Hy Half) :
    ∃ m' : Hy Selector, Selects m' ∧ Ev (Changed S m m') ∧ Clear (Function.support (m' h)) w := by
  classical
  obtain ⟨δ, hd, hd'⟩ := hc
  let c : Hy (Half → ℝ) := fun g => if g = h then 0 else 1
  let u : Hy (Y → ℝ) := fun y => χ ((4/δ) • (w-y))
  refine ⟨fun g y => (1-u y) * m g y + u y * c g, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · filter_upwards [hm.partition] with a p y hy
    have : c .past + c .future = 1 := by unfold c; cases h <;> simp
    linear_combination (1-u y) * p y hy + u y * this
  · filter_upwards [hm.smooth] with a s g
    have : ContDiff ℝ ∞ u := χ_cd.comp (by fun_prop)
    exact ((contDiff_const.sub this).mul (s g)).add (this.mul contDiff_const)
  · intro g y
    have uj : AllJetAt subp 1 u y := by
      apply AllJetAt.comp_centered (f := fun y => (4/δ) • (w-y)) (g := χ) (χ_jet _)
      have e : Ev (∀ x : Y, (4/δ) • (w-x) - (4/δ) • (w-y) = -(4/δ) • (x-y)) :=
        .of_forall (by intros; rw [neg_smul, ← smul_neg, ← smul_sub]; congr 1; abel)
      apply AllJetAt.congr _ (e.mono fun e => (funext e).eventuallyEq)
      pjet [hd, shift_jet (β := subp) y]
    have cs : Ev (|c g| ≤ 1) := .of_forall (by intro; unfold c; split <;> norm_num)
    pjet [uj, cs, hm.jet g y]
  · filter_upwards [hd'] with a d
    refine ⟨δ/2, half_pos d.1, ?_⟩
    intro g y _ hneq v hv hv1
    have : rad (w-y) < δ/2 := by
      by_contra! hy
      apply hneq
      have : u y = 0 := χ_high (by
        rw [rad_smul, abs_of_pos (div_pos (by norm_num) d.1), div_mul_eq_mul_div,
            le_div_iff₀ d.1]
        linarith)
      simp [this]
    have t := rad_add_le (w-y) (y-v)
    rw [sub_add_sub_cancel] at t
    linarith [d.2 v hv hv1]
  · refine ⟨δ/4, by ugrow [hd], ?_⟩
    filter_upwards [hd'] with a d
    refine ⟨div_pos d.1 (by norm_num), fun y hy _ => le_of_not_gt fun lt => hy ?_⟩
    have : u y = 1 := χ_low (by
      rw [rad_smul, abs_of_pos (div_pos (by norm_num) d.1), div_mul_eq_mul_div,
          div_le_iff₀ d.1]
      linarith)
    simp [this, c]

lemma solve [RadioTheory] [ReceptionTheory] [Zoom] [Early] (j : ℕ)
    {J : Type} [TopologicalSpace J] [FirstCountableTopology J]
    {K : Hy (Set J)} (hK : Ev (IsCompact K))
    {m : Hy (J → Selector)} (hm : ∀ t : Hy J, Ev (t ∈ K) → Selects (m t))
    (hloc : Ev (∀ t ∈ K, ∀ᶠ s in 𝓝[K] t, m s = m t))
    {f : Hy (J → Fabric)} (hf : Streams K f)
    (hg : ∀ t : Hy J, Ev (t ∈ K) → RegularSource j (f t)) :
    ∃ u : Hy (J → Fabric), Streams K u ∧
      ∀ t : Hy J, Ev (t ∈ K) →
        RegularSolution j (f t) (u t) ∧
        QuietOff j (fun h => Function.support (m t h)) (u t) ∧
        (j = 0 → ∀ S : Hy (Set (V 3)), Quadratic S (f t) → QuietOff j (fun _ => S) (u t)) := by
  obtain ⟨op⟩ := RadioTheory.op
  refine ⟨_, solution_live op ⟨hK, fun {t} => hm t, hloc⟩ hf hg, ?_⟩
  intro t ht
  refine ⟨solution_regular op (hm t ht) (hg t ht), ?_, ?_⟩
  · intro h z hz hc
    exact (solution_covers op (hm t ht) (hg t ht) z).reg
      ⟨h, hz.mono fun h => h.time.le, hc⟩
  · rintro rfl S q h z hz hc
    obtain ⟨m', hm', e, hc'⟩ := change_selects (hm t ht) hc h
    have he := solution_eq op (hm t ht) hm' (hg t ht) q e
    exact ((solution_covers op hm' (hg t ht) z).congr he).reg
      ⟨h, hz.mono fun h => h.time.le, hc'⟩

/-- Assembled free and forced inversion (Xh2.2). -/
lemma fourier [RadioTheory] [ReceptionTheory] [AngularTheory] : FourierTheory where
  wave := AngularTheory.wave
  wave_quiet := AngularTheory.wave_quiet
  solve := solve

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Rig.Pulse.Radio.fourier

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Pulse.Radio
