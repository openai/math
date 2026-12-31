module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Gauge.Step
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.CabinetTools
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Analytic.OfScalars
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Division.ManDivision

/-!
# Diamond weight and gauge utilities

For PRS VI.A.1–2. The standard weight: smoothness, sign,
and smooth factorization through the cone quadratic. Tools for
stitching families along the seam, for the whole diamond and the
half diamonds, and calculations in cylinder coordinates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Gauge

set_option autoImplicit false

noncomputable section

open Filter Real FormalMultilinearSeries
open scoped ContDiff Topology

namespace Cosine

def c (n : ℕ) : ℝ := (-1)^n / (2*n).factorial
def p := ofScalars ℝ c

lemma sum (s : ℝ) : HasSum (fun n => c n * (s^2)^n) (cos s) := by
  simpa only [c, div_mul_eq_mul_div, pow_mul] using Real.hasSum_cos s

lemma series : HasFPowerSeriesOnBall p.sum p 0 ⊤ := by
  have hr : p.radius = ⊤ := by
    refine radius_eq_top_of_summable_norm p fun r => ?_
    apply (sum (√r)).summable.norm.congr
    intro n
    rw [sq_sqrt r.coe_nonneg, norm_mul, norm_pow, Real.norm_of_nonneg r.coe_nonneg]
    rw [p, ofScalars_norm]
  rw [← hr]
  exact p.hasFPowerSeriesOnBall (by simp [hr])

lemma cd : ContDiff ℝ ∞ p.sum :=
  contDiff_iff_contDiffAt.mpr fun _ => (series.analyticAt_of_mem (by simp)).contDiffAt

lemma deriv : HasDerivAt p.sum (-(1/2)) 0 := by
  convert! series.hasFPowerSeriesAt.hasDerivAt using 1
  norm_num [p, ofScalars_apply_eq, c, Nat.factorial]

lemma eqn (s : ℝ) : p.sum (s^2) = cos s := by
  change ofScalarsSum c _ = _
  exact (ofScalars_sum_eq ..).trans (sum s).tsum_eq

end Cosine

public lemma cos_rad_cd : ContDiff ℝ ∞ (fun y : V 3 => cos (rad y)) := by
  simp_rw [← Cosine.eqn]
  exact Cosine.cd.comp contDiff_sq_rad

open Cosine in
public lemma cos_split : ∃ f : ℝ × ℝ → ℝ, ContDiff ℝ ∞ f ∧ f (0,0) = 1/2 ∧
    ∀ s t : ℝ, cos t - cos s = f (s^2,t^2) * (s^2 - t^2) := by
  let l : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst .. - ContinuousLinearMap.snd ..
  let g := fun x : ℝ × ℝ => p.sum x.2 - p.sum x.1
  have vanish x (h : l x = 0) : g x = 0 :=
    sub_eq_zero.mpr (congrArg p.sum (sub_eq_zero.mp (show x.1 - x.2 = 0 from h)).symm)
  have hg : ContDiff ℝ (∞+1) g :=
    ((cd.comp contDiff_snd).sub (cd.comp contDiff_fst)).of_le (by simp)
  have hn x : fderiv ℝ l x ≠ 0 := by
    rw [l.fderiv]
    intro h
    apply sub_ne_zero.mpr (one_ne_zero (α := ℝ))
    exact DFunLike.congr_fun h (1,0)
  refine ⟨Division.quot l g, contDiff_iff_contDiffAt.mpr fun x =>
    Division.contDiffAt_quot le_rfl l.contDiff.contDiffAt hg.contDiffAt
      (hn x) (.of_forall vanish), ?_, fun s t => ?_⟩
  · apply Division.quot_eq (map_zero l) (hn _)
    intro v
    have hd := Cosine.deriv.hasFDerivAt
    have h := (hd.comp (f := Prod.snd) (0 : ℝ × ℝ) hasFDerivAt_snd).sub
      (hd.comp (f := Prod.fst) 0 hasFDerivAt_fst)
    change HasFDerivAt g _ _ at h
    rw [l.fderiv, h.fderiv]
    change v.2 * (-(1/2)) - v.1 * (-(1/2)) = (v.1 - v.2) * (1/2)
    ring
  · rw [← eqn, ← eqn]
    exact (Division.quot_mul (vanish (s^2,t^2))).symm

public section
open SmoothBranching.Extensions

variable {q : V 4}

lemma weight_cd : ContDiff ℝ ∞ weight :=
  (contDiff_apply ℝ ℝ 0).cos.add (cos_rad_cd.comp contDiff_sp)

lemma weight_split : ∃ f : V 4 → ℝ, ContDiff ℝ ∞ f ∧ 0 < f tip ∧
    ∀ q, weight q = f q * square q := by
  obtain ⟨f, hf, hf0, he⟩ := cos_split
  refine ⟨_, hf.comp (((contDiff_const (c := π)).sub
    (contDiff_apply ℝ ℝ 0)).pow 2 |>.prodMk (contDiff_sq_rad.comp contDiff_sp)), ?_, ?_⟩
  · simp [tip, hf0]
  · intro q
    dsimp
    rw [square, ← rad_sq, weight, ← he, cos_pi_sub, sub_neg_eq_add, add_comm]

lemma weight_pos (h : q ∈ openD) : 0 < weight q := by
  change |q 0| + rad (sp q) < π at h
  have hr := rad_nonneg (sp q)
  have hc : cos (π - rad (sp q)) < cos |q 0| :=
    strictAntiOn_cos ⟨abs_nonneg _, by linarith⟩
      ⟨by linarith [abs_nonneg (q 0)], by linarith⟩ (by linarith)
  rwa [cos_abs, cos_pi_sub, neg_lt_iff_pos_add] at hc

lemma weight_zero (h : q 0 + rad (sp q) = π) : weight q = 0 := by
  rw [weight, show q 0 = _ from eq_sub_of_add_eq h, cos_pi_sub, neg_add_cancel]

lemma weight_zero_iff (hp : q 0 ∈ Set.Icc 0 π) (hr : rad (sp q) ≤ π) :
    weight q = 0 ↔ q 0 + rad (sp q) = π := by
  constructor
  · intro h
    refine (eq_sub_iff_add_eq).mp (strictAntiOn_cos.injOn hp
      ⟨sub_nonneg.mpr hr, sub_le_self _ (rad_nonneg _)⟩ ?_)
    rw [cos_pi_sub, eq_neg_iff_add_eq_zero]
    exact h
  · exact weight_zero

lemma weight_frequently (q : V 4) : ∃ᶠ p in 𝓝 q, weight p ≠ 0 := by
  by_contra! h
  have ht : Tendsto (fun t => tx t (sp q)) (𝓝 (q 0)) (𝓝 q) :=
    (tx_sp q) ▸ continuousAt_id.tx continuousAt_const
  have he : cos =ᶠ[𝓝 (q 0)] fun _ => -cos (rad (sp q)) := by
    filter_upwards [ht.eventually h] with t ht
    apply eq_neg_of_add_eq_zero_left
    simpa only [weight, tx_zero, sp_tx] using ht
  have hs : sin =ᶠ[𝓝 (q 0)] fun _ => 0 := by
    filter_upwards [he.deriv] with t ht
    simpa using ht
  have hc := hs.deriv.self_of_nhds
  simp at hc
  have := sin_sq_add_cos_sq (q 0)
  rw [hc, hs.self_of_nhds] at this
  norm_num at this

lemma weight_radial (q : V 4) :
    fderiv ℝ weight q (tx 0 (sp q)) = -sin (rad (sp q)) * rad (sp q) := by
  let f := fun t : ℝ => tx (q 0) (t • sp q)
  have hq : f 1 = q := by simp [f]
  have hf : HasDerivAt f (tx 0 (sp q)) 1 := by
    refine (hasDerivAt_const _ _).tx ?_
    simpa using (hasDerivAt_id' (1 : ℝ)).smul_const (sp q)
  have hd := ((weight_cd.differentiable (by simp)) (f 1)).hasFDerivAt.comp_hasDerivAt _ hf
  rw [hq] at hd
  apply hd.unique
  have h : HasDerivAt (fun t => cos (q 0) + cos (t * rad (sp q))) _ 1 :=
    (((hasDerivAt_id' (1 : ℝ)).mul_const _).cos).const_add _
  simp only [one_mul] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds zero_lt_one] with t ht
  simp [weight, f, rad_smul, abs_of_pos ht]

lemma weight_radial_neg (h : rad (sp q) ∈ Set.Ioo 0 π) :
    fderiv ℝ weight q (tx 0 (sp q)) < 0 := by
  rw [weight_radial]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (sin_pos_of_mem_Ioo h)) h.1

/-! ## Stitching along the seam -/

open Cabinet

@[expose] def side (q : V 4) := decide (0 ≤ q 0)

lemma side_ok (q : V 4) : 0 ≤ orient (side q) q 0 := by
  by_cases h : 0 ≤ q 0
  · simp [side, h, orient_true]
  · simpa [side, h, orient, sign] using (not_le.mp h).le

/-- A neighborhood sees only sides which cover the central point. -/
lemma side_nhds (q : V 4) :
    ∀ᶠ p in 𝓝 q, ∀ b, 0 ≤ orient b p 0 → 0 ≤ orient b q 0 := by
  apply eventually_all.mpr
  intro b
  by_cases h : 0 ≤ orient b q 0
  · exact .of_forall fun _ _ => h
  filter_upwards [((t_cd.comp (orient_cd b)).continuous.continuousAt).eventually
    (gt_mem_nhds (not_le.mp h))] with p hp h using (hp.not_ge h).elim

lemma side_germ {α : Type*} {g : Bool → V 4 → α}
    (hk : q 0 = 0 → g true =ᶠ[𝓝 q] g false)
    {b : Bool} (hb : 0 ≤ orient b q 0) : (fun z => g (side z) z) =ᶠ[𝓝 q] g b := by
  have h : ∀ᶠ p in 𝓝 q, q 0 = 0 → g true p = g false p :=
    eventually_all.mpr hk
  filter_upwards [side_nhds q, h] with p hp h
  have h' := hp _ (side_ok p)
  cases b <;> generalize side p = c at * <;> cases c <;> try rfl
  all_goals simp [orient, sign] at hb h'
  · exact h (le_antisymm hb h')
  · exact (h (le_antisymm h' hb)).symm

variable {X : Type} [TopologicalSpace X] {x : X}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g : Bool → X → V 4 → E} {f : X → V 4 → E}

lemma eventually_sides {P : Bool → X × V 4 → Prop}
    (h : ∀ b, 0 ≤ orient b q 0 → ∀ᶠ z in 𝓝 (x,q), P b z) :
    ∀ᶠ z in 𝓝 (x,q), ∀ b, 0 ≤ orient b z.2 0 → P b z := by
  apply eventually_all.mpr
  intro b
  filter_upwards [continuous_snd.continuousAt.eventually (side_nhds q),
      eventually_all.mpr (h b)] with z hz e i using e (hz b i)

private lemma stitch_tends
    (hg : ∀ b, 0 ≤ orient b q 0 → Through (g b) x q)
    (he : ∀ᶠ z in 𝓝 (x,q), ∀ b, 0 ≤ orient b z.2 0 → f z.1 =ᶠ[𝓝 z.2] g b z.1) :
    TendsCAt ∞ (𝓝 x) f (f x) q := by
  have hc : ∀ᶠ z in 𝓝 (x,q), ContDiffAt ℝ ∞ (f z.1) z.2 := by
    filter_upwards [eventually_sides (fun b h => (hg b h).eventually), he] with z hz e
    exact (hz _ (side_ok _)).cd.congr_of_eventuallyEq (e _ (side_ok _))
  refine ⟨hc.self_of_nhds, fun hk _ => ?_, fun k hk U hU => ?_⟩
  · rw [← nhds_prod_eq]
    exact hc.mono fun _ h => h.of_le hk
  · have hall : ∀ᶠ z in 𝓝 (x,q), ∀ b, 0 ≤ orient b z.2 0 →
          iteratedFDeriv ℝ k (g b z.1) z.2 ∈ U := by
      refine eventually_sides fun b hb => ?_
      rw [nhds_prod_eq]
      have e : f x =ᶠ[𝓝 q] g b x := he.self_of_nhds b hb
      rw [(e.iteratedFDeriv ℝ k).eq_of_nhds] at hU
      exact (hg b hb).tends.tendsto_jet k hk hU
    rw [← nhds_prod_eq]
    change ∀ᶠ z in 𝓝 (x,q), iteratedFDeriv ℝ k (f z.1) z.2 ∈ U
    filter_upwards [hall, he] with z hz e
    rw [((e _ (side_ok _)).iteratedFDeriv ℝ k).eq_of_nhds]
    exact hz _ (side_ok _)

/-- Through convergence of a stitch. We assume pointwise agreement of germs
at the seam, but don't require the neighborhoods witnessing this agreement
to have uniform size in the parameter. -/
lemma stitch
    (hg : ∀ b, 0 ≤ orient b q 0 → Through (g b) x q)
    (he : ∀ᶠ z in 𝓝 (x,q), ∀ b, 0 ≤ orient b z.2 0 → f z.1 =ᶠ[𝓝 z.2] g b z.1) :
    Through f x q := by
  filter_upwards [eventually_sides (fun b h => (hg b h).eventually),
      eventually_eventually_nhds.mpr he] with z hz e using stitch_tends hz e

end

public section

open Cabinet Set

lemma weight_orient (b q) : weight (orient b q) = weight q := by
  cases b <;> simp [weight, orient, sign]

/-! ## Coordinates -/

lemma open_subset : openD ⊆ closedD := by
  intro q h
  change |q 0| + rad (sp q) < π at h
  exact ⟨h.le, (le_add_of_nonneg_left (abs_nonneg _)).trans_lt h⟩

lemma open_isOpen : IsOpen openD :=
  isOpen_lt (t_cd.continuous.abs.add (continuous_rad.comp continuous_sp)) continuous_const

lemma half_closed {q} : q ∈ half ↔ q ∈ closedD ∧ 0 ≤ q 0 := by
  by_cases h : 0 ≤ q 0
  · simp [half, closedD, h, abs_of_nonneg h]
  · simp [half, h]

lemma orient_closed (b q) : orient b q ∈ closedD ↔ q ∈ closedD := by
  cases b <;> simp [closedD, orient, sign]

lemma tip_half : tip ∈ half := by simp [tip, half, pi_pos, pi_pos.le]

namespace OpenChart

variable {F : V 4 → V 4} (hf : OpenChart F)
include hf

lemma mem (p) : F p ∈ openD := hf.bij.mapsTo trivial

lemma zero : F 0 = 0 := hf.near.self_of_nhds

lemma eq_zero_iff {p} : F p = 0 ↔ p = 0 :=
  ⟨fun h => hf.bij.injOn trivial trivial (h.trans hf.zero.symm), by rintro rfl; exact hf.zero⟩

lemma nonneg {p} : 0 ≤ F p 0 ↔ 0 ≤ p 0 := by
  obtain ⟨τ, e, hτ⟩ := hf.time
  have hz : τ 0 = 0 := by simpa [hf.zero] using (e 0).symm
  simpa [e, hz] using (strictMono_of_deriv_pos hτ).le_iff_le (a := 0) (b := p 0)

lemma half {p} : F p ∈ Gauge.half ↔ 0 ≤ p 0 := by
  rw [half_closed, hf.nonneg, and_iff_right (open_subset (hf.mem p))]

lemma map (p) : Filter.map F (𝓝 p) = 𝓝 (F p) := by
  apply (hf.smooth.contDiffAt.hasStrictFDerivAt (by simp)).map_nhds_eq_of_surj
  refine LinearMap.range_eq_top.mpr fun v => ?_
  change ∃ w, fderiv ℝ F p w = v
  simp_rw [← jacmat_mulVec]
  exact (mulVec_surjective_iff_det_ne.mpr (hf.det p)) v

end OpenChart

namespace Roll

variable {X : Type} [TopologicalSpace X] {a : Car X} {L I : Charts X} {F : V 4 → V 4}
  (u : Roll a L I F) (b : Bool) (x : X)

include u

lemma right_eq {q} (h : q ∈ half) : L b x (I b x q) = q :=
  (u.right b x q h).self_of_nhds

lemma left_eq {p} (h : p ∈ (a.cap b x).area a.R) : I b x (L b x p) = p :=
  (u.left b x p h).self_of_nhds

lemma area {q} (h : q ∈ half) : I b x q ∈ (a.cap b x).area a.R := by
  obtain ⟨p, hp, rfl⟩ := (u.bij b x).surjOn h
  rwa [u.left_eq b x hp]

lemma bijI : BijOn (I b x) half ((a.cap b x).area a.R) :=
  ⟨fun _ => u.area b x,
    fun _ hp _ hq e =>
      (u.right_eq b x hp).symm.trans ((congrArg _ e).trans (u.right_eq b x hq)),
    fun _ hp => ⟨_, (u.bij b x).mapsTo hp, u.left_eq b x hp⟩⟩

lemma fits {q} (h : q ∈ half) : Fits (a.cap b x).c.Ω (I b x q) q := by
  simpa only [u.right_eq b x h] using u.full b x _ (u.area b x h)

lemma tip_to : I b x tip = (a.cap b x).v :=
  (u.sketch.time b x _ (u.area b x tip_half)).2.2.mp (by rw [u.right_eq b x tip_half]; rfl)

lemma not_zero {q} (h : q ∈ half) (hne : q ≠ 0) : I b x q ≠ 0 := by
  intro e
  apply hne
  rw [← u.right_eq b x h, e, (u.sketch.core b).self_of_nhds, stamp_origin]

lemma right_d {q} (h : q ∈ half) (v) :
    fderiv ℝ (L b x) (I b x q) (fderiv ℝ (I b x) q v) = v := by
  have e : L b x ∘ I b x =ᶠ[𝓝 q] id :=
    (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually (u.right b x q h)
  have dL := (u.sketch.smooth b x _ (u.area b x h)).cd.differentiableAt (by simp)
  have dI := (u.smooth b x q h).cd.differentiableAt (by simp)
  rw [← ContinuousLinearMap.comp_apply, ← fderiv_comp q dL dI, e.fderiv_eq, fderiv_id]
  rfl

/-- Even through the face the new time slices are spacelike and the
outward orientation pulls back to the cylinder outward orientation. -/
lemma sliced {q} (h : q ∈ half) (hs : Sliced ((a.cap b x).c.g (I b x q))) :
    Sliced (Coord.pullback (I b x) (a.cap b x).c.g q) ∧
      (Cone.ofSlice ((a.cap b x).c.g (I b x q))).pull (jacmat (I b x) q) =
        Cone.ofSlice (Coord.pullback (I b x) (a.cap b x).c.g q) := by
  have hd := u.det b x q h
  have hg := hs.good.pull hd
  refine (fun ht => ⟨hg.sliced ht, (hg.slice_eq ht).symm⟩) ?_
  intro v hv hn
  have hc := (Cone.pull_causal _ hd).mp hv
  have ht := u.sketch.temporal b x _ (u.area b x h) hs _ hc
    (mulVec_ne_zero (mulVec_injective_iff_det_ne.mpr hd) hn)
  rw [single_one_dotProduct]
  rwa [jacmat_mulVec, u.right_d b x h] at ht

end Roll

lemma orient_fderiv (b) (p v) : fderiv ℝ (orient b) p v = orient b v := by
  let L : V 4 →L[ℝ] V 4 := {
    toFun := orient b
    map_add' := by intro x y; simp [orient, sp_add, mul_add, tx_add]
    map_smul' := by
      intro r x
      simp [orient, sp_smul]
      rw [mul_left_comm, tx_smul]
    cont := (orient_cd b).continuous }
  change fderiv ℝ L _ _ = _
  rw [L.fderiv]
  rfl

lemma orient_sliced (b) {g : V 4 → Mat 4 4} {p} (hs : Sliced (g (orient b p))) :
    Sliced (Coord.pullback (orient b) g p) := by
  refine hs.pull_of_zero (orient_det b p) fun v hv => ?_
  rw [jacmat_mulVec, orient_fderiv, orient, tx_zero, hv, mul_zero]

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Gauge
