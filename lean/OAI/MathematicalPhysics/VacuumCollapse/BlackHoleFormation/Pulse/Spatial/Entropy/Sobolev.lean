module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Entropy.Calculus
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Entropy.Stokes
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SpinFiber
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.AnalysisCompactIntegral
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Calculus.Taylor

/-!
# Probes versus jets; Sobolev on slices

Use the dilation taking unit depth to the evaluation depth; all words transfer
unchanged. In that scale use ordinary smooth frames. This works even at depth zero.
The words therefore characterize the jets, and so do probes on pairs (with
the one extra cost for the difference).

On angularly homogeneous fields, individual probes are controlled pointwise
by the L² norm of the probes up to three orders higher. We use
an elementary cone bound in dimension five.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Entropy

set_option autoImplicit false

noncomputable section
open SmoothBranching SmoothBranching.Extensions
open scoped SmoothBranching.RealArith SmoothBranching.Ultra.Grow

open AP (Q qsq)
open SmoothBranching.Ultra
open _root_.Set _root_.Filter Topology
open scoped _root_.ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
open MeasureTheory

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## Transport by changes of variables -/

theorem walk_pullback {c : Pt → Pt} {L : Pt →L[ℝ] Pt}
    (hc : ∀ z, HasFDerivAt c L z) (w : Word)
    (h : ∀ a ∈ w, ∀ z, L (a.dir.val z) = a.dir.val (c z))
    {f : Pt → E} {p : Pt} (hf : ContDiffAt ℝ ∞ f (c p)) :
    walk w (f ∘ c) p = walk w f (c p) := by
  induction w generalizing f with
  | nil => rfl
  | cons a w ih =>
    refine (walk_congr w ?_).trans (ih (fun b hb => h b (by simp [hb])) (a.dir.smooth_D hf))
    filter_upwards [(hc p).continuousAt.eventually (diff_near hf (by simp))] with z hz
    rw [Dir.D, Function.comp_apply, Dir.D, (hz.hasFDerivAt.comp z (hc z)).fderiv,
      ContinuousLinearMap.comp_apply, h a (by simp)]

/-- Dilation in depth. -/
def dilate (r : ℝ) : Pt →L[ℝ] Pt := .prod (.prod tform (r • xform)) qproj

def lift (p : Pt) : Pt := ((p.t, 1), p.q)

theorem dilate_lift (p : Pt) : dilate p.x (lift p) = p :=
  Prod.ext (Prod.ext rfl (mul_one _)) rfl

theorem walk_dilate (w : Word) {p : Pt} {f : Pt → E} (hf : ContDiffAt ℝ ∞ f p) :
    walk w (f ∘ dilate p.x) (lift p) = walk w f p := by
  rw [walk_pullback (fun _ => (dilate _).hasFDerivAt), dilate_lift]
  · rintro (_|_|i) _ z
    · rfl
    · exact Prod.ext (Prod.ext rfl (mul_zero _)) rfl
    · exact Prod.ext (Prod.ext rfl (mul_zero _)) rfl
  · rw [dilate_lift]; exact hf

theorem walk_freeze {p : Pt} {f : Pt → E} {w : Word} (hw : Letter.n ∈ w → p.x = 0)
    (hf : ContDiffAt ℝ ∞ f p) :
    walk w (f ∘ p.freeze) p = walk w f p := by
  let L : Pt →L[ℝ] Pt := .prod (.prod tform 0) qproj
  have hd (z) : HasFDerivAt p.freeze L z :=
    (tform.hasFDerivAt.prodMk (hasFDerivAt_const p.x z)).prodMk qproj.hasFDerivAt
  refine walk_pullback hd w ?_ hf
  rintro (_|_|i) ha z
  · exact Prod.ext (Prod.ext rfl (hw ha).symm) rfl
  · rfl
  · rfl

variable {f : Hy (Pt → E)} {k : ℕ} {A : Hy ℝ} {p : Hy Pt}

theorem zoom_dilate :
    JetAt .base k A (f ∘ p.zoom) p ↔ JetAt .base k A (f ∘ dilate p.x) (lift p) := by
  have eq (p z : Pt) : p.zoom (p + z) = dilate p.x (lift p + z) :=
    Prod.ext (Prod.ext rfl (congrArg (p.x * ·)
      (show 1 + (p.x+z.x) - p.x = 1 + z.x by ring))) rfl
  constructor
  · intro h
    exact .of_at_origin (h.at_origin.congr (.of_forall
      (.of_forall fun z => congrArg f (eq p z).symm)))
  · intro h
    exact .of_at_origin (h.at_origin.congr (.of_forall
      (.of_forall fun z => congrArg f (eq p z))))

/-! ## Estimating words -/

theorem jet_x (hx : p.x ≲ 1) : JetAt .base k 1 Pt.x p :=
  .of_clm (L := xform) (Budget.bound_base.mpr (.const _)) (Budget.bound_base.mpr hx.abs)

theorem jet_q (hp : Ev p.Regular) : JetAt .base k 1 Pt.q p :=
  let ⟨_, _, h⟩ := regular_near hp
  .of_clm (L := qproj) (Budget.bound_base.mpr (.const _))
    (Budget.bound_base.mpr (Costs.of_near h))

theorem walk_of_jet (hp : Ev p.Regular) (hx : p.x ≲ 1)
    (w : Word) (hf : JetAt .base w.length A f p) :
    walk w f p ◁ A := by
  induction w generalizing f with
  | nil => exact Budget.bound_base.mp hf.val
  | cons a w ih =>
    have h : JetAt .base w.length 1 a.dir.val p := by
      cases a with
      | n => exact (JetAt.zero.prodMk (jet_x hx)).prodMk .zero
      | t => exact .const (Budget.bound_base.mpr (.const _))
      | ang i => exact .prodMk .zero ((jet_q hp).map (axis i))
    apply ih
    simpa only [mul_one] using! hf.fderiv.clm_apply h (.const w.length)

/-! ## Reconstruction in the unit-depth frame -/

theorem jet_frame (hp : Ev p.Regular) (hx : Near (𝓝 1) p.x)
    (h : ∀ a : Letter, JetAt .base k A (a.dir.D f) p) :
    JetAt .base k A (fderiv ℝ f) p := by
  obtain ⟨q, hq, hnear⟩ := regular_near hp
  let L := ContinuousLinearMap.smulRightL ℝ Pt E
  have ht := (h .t).map (L tform)
  have hi : JetAt .base k 1 (fun z => z.x⁻¹) p :=
    (jet_x (Costs.of_near hx).real).comp_left
      (.of_near (contDiffAt_id.inv one_ne_zero) hx) (.const k)
  have hn := (hi.smul (h .n) (.const k)).map (L xform)
  simp only [one_mul] at hn
  have hang : JetAt .base k A
      (fun z => ∑ i, L ((θ i z.q).comp qproj) ((Letter.ang i).dir.D f z)) p := by
    refine .sum (fun i _ => ?_)
    have hl : JetAt .base k 1 (fun z => (θ i z.q).comp qproj) p :=
      (jet_q hp).comp_left
        (.of_near ((θ_cd i hq).clm_comp contDiffAt_const) hnear) (.const k)
    simpa only [one_mul] using hl.bilinear L (h (.ang i)) (.const k)
  refine ((ht.add hn).add hang).congr ?_
  filter_upwards [hx (eventually_ne_nhds one_ne_zero), hnear (eventually_ne_nhds hq)] with _ hx hq
  filter_upwards [xform.continuous.continuousAt.eventually (eventually_ne_nhds hx),
    qproj.continuous.continuousAt.eventually (eventually_ne_nhds hq)] with _ hx hq
  exact frame_deriv hx hq f

theorem jet_of_walk (hp : Ev p.Regular) (hx : Near (𝓝 1) p.x)
    (hf : Ev (ContDiffAt ℝ ∞ f p))
    (h : ∀ w : Word, w.length ≤ k → walk w f p ◁ A) :
    JetAt .base k A f p := by
  induction k generalizing f with
  | zero =>
    exact .of_order_zero (hf.mono fun hc => hc.of_le bot_le) (Budget.bound_base.mpr (h [] le_rfl))
  | succ k ih =>
    have ha (a : Letter) := ih (hf.mono a.dir.smooth_D)
      (fun w hw => h (a :: w) (Nat.succ_le_succ hw))
    refine (jet_frame hp hx ha).of_hasFDerivAt (Budget.bound_base.mpr (h [] (Nat.zero_le _))) ?_
    filter_upwards [hf] with _ hc
    exact (diff_near hc (by simp)).mono fun _ h => h.hasFDerivAt

/-- Single-field conormal frame characterization. -/
theorem zoom_jet_iff (hp : Ev p.Regular) (hf : Ev (ContDiffAt ℝ ∞ f p)) :
    JetAt .base k A (f ∘ p.zoom) p ↔ ∀ w : Word, w.length ≤ k → walk w f p ◁ A := by
  rw [zoom_dilate]
  have hl : Ev (lift p).Regular := hp
  constructor
  · exact fun h w hw => (walk_of_jet hl (.refl _) w (h.of_le (.of_forall hw))).congr
      (hf.mono fun hc => (walk_dilate w hc).symm)
  · refine fun h => jet_of_walk hl (.const 1) ?_
      (fun w hw => (h w hw).congr (hf.mono (walk_dilate w)))
    filter_upwards [hf] with _ hc
    exact (show ContDiffAt ℝ ∞ f (dilate p.x (lift p)) from (dilate_lift p).symm ▸ hc)
      |>.comp _ (dilate p.x).contDiff.contDiffAt

/-! ## Pair estimates -/

variable {f : Hy (Pair E)} {d : Hy ℝ} {i : Probe}

theorem cost_diff_iff (hd : Ev (d ≠ 0)) (hf : Smooth f p) (w : Word) :
    (Probe.mk w .diff).eval d f p ◁ A ↔
      walk w (fun z => f false z - f true z) p ◁ A*d := by
  have he : Ev (d • (Probe.mk w .diff).eval d f p = walk w (fun z => f false z - f true z) p) := by
    filter_upwards [hd, hf.clean w.length] with _ hd hc
    simpa only [Probe.eval, Tag.get, smul_inv_smul₀ hd, one_smul] using
      (walk_diff w 1 (hc false) (hc true)).symm
  have swap : (A*d : Hy ℝ) = (d*A : Hy ℝ) := funext fun _ => mul_comm ..
  rw [swap]
  exact ⟨fun h => (Costs.smul (.refl _) h).congr (he.mono Eq.symm),
    fun h => .of_smul hd (h.congr he)⟩

theorem pair_lift {c : Hy (Pt → Pt)}
    (hd : Ev (d ≠ 0)) (hf : Smooth f p)
    (h : Twin d k A (fun b => f b ∘ c) p)
    (hi : i.cost ≤ k)
    (rule : ∀ {B : Hy ℝ} {g : Hy (Pt → E)}, Ev (ContDiffAt ℝ ∞ g p) →
      JetAt .base i.word.length B (g ∘ c) p → walk i.word g p ◁ B) :
    i.eval d f p ◁ A := by
  have hk := Ev.of_forall ((Nat.le_add_right ..).trans hi)
  obtain ⟨w, (_|_)|_⟩ := i
  · exact rule (Ev.mono hf (· false)) (h.left.of_le hk)
  · exact rule (Ev.mono hf (· true)) (h.right.of_le hk)
  · exact (cost_diff_iff hd hf w).mpr
      (rule (Ev.mono hf fun h => (h false).sub (h true)) (h.diff.of_le hk))

/-! ### To probe costs from ordinary, zoomed and frozen estimates -/

public theorem cost_of_twin (hd : Ev (d ≠ 0)) (hp : Ev p.Regular) (hx : p.x ≲ 1)
    (hf : Smooth f p) (h : Twin d k A f p)
    (hi : i.cost ≤ k) : i.eval d f p ◁ A :=
  pair_lift (c := id) hd hf h hi (fun _ => walk_of_jet hp hx _)

public theorem cost_of_zoom (hd : Ev (d ≠ 0)) (hp : Ev p.Regular)
    (hf : Smooth f p) (h : Twin d k A (fun b z => f b (p.zoom z)) p)
    (hi : i.cost ≤ k) : i.eval d f p ◁ A :=
  pair_lift (c := p.zoom) hd hf h hi (fun hg h => (zoom_jet_iff hp hg).mp h _ le_rfl)

public theorem cost_of_freeze (hd : Ev (d ≠ 0)) (hp : Ev p.Regular) (hx : p.x ≲ 1)
    (hf : Smooth f p) (h : Twin d k A (fun b z => f b (p.freeze z)) p)
    (hi : i.cost ≤ k) (ht : i.depth = 0 ∨ Ev (p.x = 0)) : i.eval d f p ◁ A :=
  pair_lift (c := p.freeze) hd hf h hi (fun hg h =>
    (walk_of_jet hp hx _ h).congr <| by
      rcases ht with ht | hx
      · exact hg.mono (fun hc => (walk_freeze (fun hn =>
          (List.count_eq_zero.mp ht hn).elim) hc).symm)
      · filter_upwards [hg, hx] with _ hc hx using (walk_freeze (fun _ => hx) hc).symm)

/-- With room for the extra difference cost we recover a paired estimate. -/
public theorem zoom_of_cost (hd : Ev (d ≠ 0)) (hp : Ev p.Regular) (hf : Smooth f p)
    (h : ∀ i : Probe, i.cost ≤ k+1 → i.eval d f p ◁ A) :
    Twin d k A (fun b z => f b (p.zoom z)) p := by
  have he (b : Bool) : JetAt .base k A (f b ∘ p.zoom) p :=
    (zoom_jet_iff hp (Ev.mono hf (· b))).mpr fun w hw => h ⟨w, .endpt b⟩ (Nat.le_succ_of_le hw)
  exact ⟨he false, he true,
    (zoom_jet_iff hp (Ev.mono hf fun h => (h false).sub (h true))).mpr fun w hw =>
      (cost_diff_iff hd hf w).mp (h _ (Nat.succ_le_succ hw))⟩

end

/-! ## Cone Sobolev

An elementary Sobolev inequality H^k → C⁰ using cones and classical
derivatives only. Proof via Taylor expansion along an averaged ray, using
an extra factor in the remainder to balance concentration at the tip.
-/

namespace ConeSobolev

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma squaring : MapsTo (fun t : ℝ => t^2) (Icc 0 1) (Icc 0 1) :=
  fun _ h => ⟨sq_nonneg _, pow_le_one₀ h.1 h.2⟩

/-- Estimate the tip from scale-sensitive derivative bounds on an interval.
Use the Taylor polynomial evaluated at zero and vary its center at r² to
compensate the possible half-power singularity. -/
private lemma tip {n : ℕ} {A : ℝ} {f : ℝ → F}
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ (n.succ : ℕ) f t)
    (he : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k ≤ n+1,
      t^(2*n+1) * ‖iteratedFDeriv ℝ k f (t^2)‖ ≤ A) :
    ‖f 0‖ ≤ (2 + ↑n.succ) * A := by
  let s := Icc (0 : ℝ) 1
  let G (t : ℝ) := taylorWithinEval f n s (t^2) 0
  let c (k : ℕ) (t : ℝ) := (k.factorial : ℝ)⁻¹ * (0 - t^2)^k
  let H (k : ℕ) (t : ℝ) := iteratedDerivWithin k f s (t^2)
  have hu : UniqueDiffOn ℝ s := uniqueDiffOn_Icc zero_lt_one
  have hH (t : ℝ) (ht : t ∈ s) (k : ℕ) (hk : k ≤ n+1) : t^(2*n+1) * ‖H k t‖ ≤ A := by
    have hc := (hc _ (squaring ht)).of_le (m := k) (by exact_mod_cast hk)
    unfold H
    rw [iteratedDerivWithin_eq_iteratedDeriv hu hc (squaring ht),
      ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact he t ht k hk
  have fee (k : ℕ) (t : ℝ) (x : F) : ‖c k t • x‖ ≤ t^(2*k) * ‖x‖ := by
    unfold c
    rw [norm_smul, Real.norm_eq_abs, zero_sub, abs_mul, abs_inv, Nat.abs_cast, abs_pow,
      abs_neg, abs_of_nonneg (sq_nonneg t), pow_mul]
    have hh : (k.factorial : ℝ)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr (Nat.factorial_pos k))
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (by positivity) hh) (norm_nonneg _)
  have h1 : (1 : ℝ) ∈ s := ⟨zero_le_one, le_rfl⟩
  have h0 : (0 : ℝ) ∈ s := ⟨le_rfl, zero_le_one⟩
  have endpt : ‖G 1‖ ≤ ↑n.succ * A := by
    unfold G
    rw [taylor_within_apply]
    refine (norm_sum_le_of_le _ (n := fun _ => A) ?_).trans (by simp)
    intro k hk
    refine (fee k 1 (H k 1)).trans ?_
    simpa only [one_pow] using hH 1 h1 k (Finset.mem_range.mp hk).le
  let G' (t : ℝ) := (2*t) • c n t • H (n+1) t
  have derivG (t : ℝ) (ht : t ∈ s) : HasDerivWithinAt G (G' t) s t := by
    have hc : ContDiffOn ℝ n.succ f s := fun y hy => (hc y hy).contDiffWithinAt
    have hn : (n : ℕ∞ω) < (n.succ : ℕ∞ω) := by exact_mod_cast Nat.lt_succ_self n
    have h := hasDerivWithinAt_taylorWithinEval_at_Icc 0 zero_lt_one (squaring ht)
      (hc.of_le hn.le) (hc.differentiableOn_iteratedDerivWithin hn hu)
    have h2 : HasDerivAt (fun u : ℝ => u^2) (2*t) t := by simpa using hasDerivAt_pow 2 t
    exact h.scomp (h := fun u => u^2) t h2.hasDerivWithinAt squaring
  have bound (t : ℝ) (ht : t ∈ s) : ‖G' t‖ ≤ 2*A := by
    have ht' := ht.1
    unfold G'
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by norm_num) ht')]
    refine (mul_le_mul_of_nonneg_left (fee ..) (by positivity)).trans ?_
    rw [mul_assoc, ← mul_assoc t, ← pow_succ']
    exact mul_le_mul_of_nonneg_left (hH t ht _ le_rfl) (by norm_num)
  have sub := (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le derivG bound h1 h0
  rw [zero_sub, norm_neg, norm_one, mul_one] at sub
  have ini : G 0 = f 0 := by unfold G; rw [sq, zero_mul, taylorWithinEval_self]
  rw [add_mul, ← ini]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add sub endpt)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {s K : Set E} {x : E}

private lemma cs {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : α → ℝ} {K : Set α}
    (hpos : 0 < μ.real K)
    (hg : IntegrableOn g K μ) (h2 : IntegrableOn (fun y => g y ^ 2) K μ) :
    (∫ y in K, g y ∂μ)^2 ≤ μ.real K * ∫ y in K, g y ^ 2 ∂μ := by
  obtain ⟨pos, fin⟩ := ENNReal.toReal_pos_iff.mp hpos
  have h := even_two.convexOn_pow.map_set_average_le (continuousOn_id.pow 2) isClosed_univ
    pos.ne' fin.ne (.of_forall fun _ => mem_univ _) hg h2
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, mul_pow, sq (μ.real K)⁻¹,
    mul_assoc, mul_le_mul_iff_right₀ (inv_pos.mpr hpos), inv_mul_le_iff₀ hpos] at h
  exact h

open scoped Pointwise in
private lemma scale_sq {g : E → ℝ} {r : ℝ} (hr : 0 < r) (hs : IsCompact s)
    (hg : ContinuousOn g s) (hm : MapsTo (fun y => x + r • y) K s) :
    r ^ Module.finrank ℝ E * ∫ y in K, g (x + r • y) ^ 2 ∂μ ≤ ∫ y in s, g y ^ 2 ∂μ := by
  have add := (measurePreserving_add_left μ x).setIntegral_image_emb
    (Homeomorph.addLeft x).measurableEmbedding (fun y => g y ^ 2) (r • K)
  rw [μ.setIntegral_comp_smul_of_pos (fun z => g (x + z) ^ 2) K hr, smul_eq_mul,
    mul_inv_cancel_left₀ (pow_ne_zero _ hr.ne'), ← add]
  refine setIntegral_mono_set ((hg.pow 2).integrableOn_compact hs)
    (.of_forall (fun _ => sq_nonneg _)) (.of_forall ?_)
  rintro _ ⟨_, ⟨_, hy, rfl⟩, rfl⟩
  exact hm hy

/-- Cauchy-Schwarz for the small sector, charging a volume cost. -/
private lemma scaled {g : E → ℝ} {t : ℝ} {n : ℕ} (hd : Module.finrank ℝ E ≤ 2*n+1)
    (hK : IsCompact K) (hpos : 0 < μ.real K) (hs : IsCompact s) (hg : ContinuousOn g s)
    (ht : t ∈ Icc (0 : ℝ) 1) (hm : MapsTo (fun y => x + t^2 • y) K s) :
    t^(2*n+1) * ∫ y in K, g (x + t^2 • y) ∂μ ≤ √(μ.real K * ∫ y in s, g y ^ 2 ∂μ) := by
  rcases ht.1.eq_or_lt with he|hp
  · rw [← he, zero_pow (Nat.succ_ne_zero _), zero_mul]; apply Real.sqrt_nonneg
  have cg : ContinuousOn (fun y => g (x + t^2 • y)) K :=
    hg.comp (continuousOn_const.add (continuousOn_const.smul continuousOn_id)) hm
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow, pow_right_comm]
  refine (mul_le_mul
    (pow_le_pow_of_le_one (sq_nonneg _) (squaring ht).2 hd)
    (cs hpos (cg.integrableOn_compact hK) ((cg.pow 2).integrableOn_compact hK))
    (sq_nonneg _) (pow_nonneg (sq_nonneg _) _)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (scale_sq (pow_pos hp _) hs hg hm) hpos.le

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma line {n : ℕ} {f : E → F} {y : E} {t : ℝ}
    (hc : ContDiffAt ℝ n f (x + t • y)) (hy : ‖y‖ ≤ 1) :
    jnorm n (fun r => f (x + r • y)) t ≤ jnorm n f (x + t • y) := by
  let L := ContinuousLinearMap.toSpanSingleton ℝ y
  have cg : ContDiffAt ℝ n (fun z => f (x + z)) (L t) :=
    hc.comp (L t) (contDiffAt_const.add contDiffAt_id)
  refine (jnorm_comp_clm L cg).trans ?_
  unfold L
  rw [ContinuousLinearMap.norm_toSpanSingleton, jnorm_comp_add_left]
  simp only [max_eq_left hy, one_pow, one_mul]
  exact le_rfl

/-- Sobolev bound at a cone point. K is a compact set of inward directions
of length at most one. Its measure is displayed to allow moving cones. -/
lemma estimate [CompleteSpace F] {k : ℕ} {f : E → F}
    (hd : Module.finrank ℝ E < 2*k) (hK : IsCompact K) (hpos : 0 < μ.real K)
    (hb : ∀ y ∈ K, ‖y‖ ≤ 1)
    (hs : IsCompact s) (hc : ∀ y ∈ s, ContDiffAt ℝ k f y)
    (hcone : ∀ r ∈ Icc (0 : ℝ) 1, MapsTo (fun y => x + r • y) K s) :
    μ.real K * ‖f x‖ ≤
      (2 + ↑k) * √(μ.real K * ∫ y in s, jnorm k f y ^ 2 ∂μ) := by
  obtain _|n := k
  · simp at hd
  rw [Nat.mul_succ] at hd
  let M := fun r : ℝ => ∫ y in K, f (x + r • y) ∂μ
  have M0 : μ.real K * ‖f x‖ = ‖M 0‖ := by
    unfold M
    simp only [zero_smul, add_zero, setIntegral_const, norm_smul,
      Real.norm_eq_abs, abs_of_pos hpos]
  have joint (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) (y) (hy : y ∈ K) :
      ContDiffAt ℝ n.succ (fun p : ℝ × E => f (x + p.1 • p.2)) (r, y) :=
    (hc _ (hcone r hr hy)).comp (r, y)
      (contDiffAt_const.add (contDiffAt_fst.smul contDiffAt_snd))
  have cg : ContinuousOn (jnorm n.succ f) s :=
    fun y hy => (hc y hy).continuousAt_jnorm.continuousWithinAt
  rw [M0]
  refine tip (f := M)
    (fun r hr => contDiffAt_setIntegral_compact hK (joint r hr) (by simp))
    (fun t ht k hk => ?_)
  have hm := hcone _ (squaring ht)
  refine le_trans ?_ (scaled (Nat.le_of_lt_succ hd) hK hpos hs cg ht hm)
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg ht.1 _)
  unfold M
  rw [iteratedFDeriv_setIntegral_compact hK
    (fun y hy => (joint _ (squaring ht) y hy).of_le (by exact_mod_cast hk))]
  apply norm_integral_le_of_norm_le
  · apply ContinuousOn.integrableOn_compact hK
    exact cg.comp (continuousOn_const.add (continuousOn_const.smul continuousOn_id)) hm
  · exact (ae_restrict_mem hK.measurableSet).mono fun y hy =>
      (iteratedFDeriv_le_jnorm hk).trans (line (hc _ (hm hy)) (hb y hy))

end ConeSobolev

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## Radial invariance -/

variable {w : Wing} {b : Box} {p : Pt} {r : ℝ}

theorem radial_within (hp : b.Within w p) (hr : 0 < r) : b.Within w (radial r p) :=
  ⟨hp.1, hp.2.1, smul_ne_zero hr.ne' hp.2.2⟩

/-- Smooth and radially invariant in the solution box. -/
public structure Round (w : Wing) (b : Box) (f : Pair E) : Prop where
  cd : ∀ {p}, b.Within w p → ∀ t, ContDiffAt ℝ ∞ (f t) p
  homog : ∀ {p}, b.Within w p → ∀ t, DegZero (f t) p

variable {f : Pair E}

public theorem Round.eval (h : Round w b f) (hb : b.Ok w) (hp : b.Within w p)
    (hr : 0 < r) (i : Probe) (d : ℝ) :
    i.eval d f (radial r p) = i.eval d f p := by
  apply congrArg (i.tag.get d)
  funext t
  have hc := h.cd (radial_within hp hr) t
  have l : (i.word.length : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  rw [← walk_pullback (fun _ => (radial r).hasFDerivAt) i.word _ hc]
  · refine walk_congrWithin _ hb.uniqueDiff hp
      ((hc.of_le l).comp p (radial r).contDiff.contDiffAt) ((h.cd hp t).of_le l) ?_
    exact eventually_mem_nhdsWithin.mono fun _ hz => h.homog hz t r hr
  · rintro (_|_|i) _ z
    · exact Prod.ext rfl (smul_zero r)
    · exact Prod.ext rfl (smul_zero r)
    · exact Prod.ext rfl (map_smul (axis i) _ _).symm

/-! ## Cone inequality -/

private theorem cone_time {a b t : ℝ} (hw : a + 1 ≤ b) (ht : t ∈ Icc a b) :
    ∃ s : ℝ, ∀ y ∈ Icc s (s+1), |y| ≤ 1 ∧
      ∀ r ∈ Icc (0 : ℝ) 1, t + r * y ∈ Icc a b := by
  let s := max (a - t) (-1)
  have lo : a - t ≤ s := le_max_left ..
  have neg : s ≤ 0 := max_le (sub_nonpos.mpr ht.1) (by norm_num)
  have hi : s ≤ b - t - 1 := max_le (by rarith [hw]) (by rarith [ht.2])
  refine ⟨s, fun y hy =>
    ⟨abs_le.mpr ⟨(le_max_right ..).trans hy.1, by rarith [hy.2, neg]⟩, ?_⟩⟩
  intro r hr
  have h : t + y ∈ Icc a b := ⟨by rarith [lo, hy.1], by rarith [hi, hy.2]⟩
  exact ⟨by rarith [ht.1 * hr.2, h.1 * hr.1], by rarith [ht.2 * hr.2, h.2 * hr.1]⟩

private theorem cone :
    ∃ c : ℝ, 0 < c ∧ ∀ {w : Wing} {b : Box} {p : Pt}, b.Ok w → b.Within w p → qsq p.q = 1 →
      ∃ K : Set Tang, IsCompact K ∧ volume.real K = c ∧ (∀ y ∈ K, ‖y‖ ≤ 1) ∧
        ∀ r ∈ Icc (0 : ℝ) 1, MapsTo (fun y => (p.t, p.q) + r • y) K (slab w b p.x) := by
  obtain ⟨δ, hδ, h⟩ := AP.isCompact_qsq.exists_cthickening_subset_open isOpen_interior open_unit_shell
  let K := Metric.closedBall (0 : Q) (min δ 1)
  have comp : IsCompact K := isCompact_closedBall ..
  refine ⟨volume.real K, ENNReal.toReal_pos ?_ comp.measure_lt_top.ne, ?_⟩
  · exact (volume.measure_pos_of_mem_nhds (Metric.closedBall_mem_nhds _ (lt_min hδ one_pos))).ne'
  intro w b p hb hp hu
  obtain ⟨s, hs⟩ := cone_time (hb.right_lower hp.1) hp.2.1
  have norm {q} (hq : q ∈ K) := le_min_iff.mp (mem_closedBall_zero_iff.mp hq)
  refine ⟨Icc s (s+1) ×ˢ K, isCompact_Icc.prod comp, ?_,
    fun _ hy => max_le (hs _ hy.1).1 (norm hy.2).2, ?_⟩
  · change ((volume.prod volume) _).toReal = _
    rw [Measure.prod_prod, Real.volume_Icc, add_sub_cancel_left, ENNReal.ofReal_one, one_mul]
    rfl
  · intro r hr y hy
    refine ⟨(hs _ hy.1).2 r hr, interior_subset (h ?_)⟩
    apply Metric.mem_cthickening_of_dist_le (p.q + r • y.2) p.q _ _ hu
    rw [dist_self_add_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hr.2).trans (norm hy.2).1

private def fees (g : Pt → E) (x : ℝ) (p : Pt) :=
  jnorm 3 (g ∘ atLayer x) (p.t, p.q) ^ 2

private theorem fees_cd {g : Pt → E} (hc : ContDiffAt ℝ ∞ g p) :
    ContinuousAt (fees g p.x) p :=
  let h : ContDiffAt ℝ (3 : ℕ) (g ∘ atLayer p.x) (p.t, p.q) :=
    (hc.comp (p.t, p.q) (layer_cd p.x).contDiffAt).of_le (WithTop.coe_le_coe.mpr le_top)
  (h.continuousAt_jnorm.comp (f := fun p : Pt => (p.t, p.q))
    (continuousAt_fst.fst.prodMk_nhds continuousAt_snd)).pow 2

private theorem cone_eval [CompleteSpace E] :
    ∃ c : ℝ, 0 < c ∧ ∀ {w : Wing} {b : Box} {p : Pt} {f : Pair E},
      b.Ok w → b.Within w p → Round w b f → ∀ (i : Probe) (d : ℝ) (L : E →L[ℝ] E) (F : ℝ),
      SumsTo w b p.x (fees (L ∘ i.eval d f) p.x) F →
      c * ‖L (i.eval d f p)‖ ≤ 5 * √(c * F) := by
  have := angular_haar
  have : (volume (α := Tang)).IsAddHaarMeasure :=
    inferInstanceAs (((volume (α := ℝ)).prod (volume (α := Q))).IsAddHaarMeasure)
  have hd : Module.finrank ℝ Tang < 2*3 := by
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self,
      Module.finrank_eq_card_basis Complex.basisOneI, Fintype.card_fin]
    decide
  obtain ⟨c, hc, H⟩ := cone
  refine ⟨c, hc, ?_⟩
  intro w b p f hb hp hf i d L F hf₀
  obtain ⟨r, hr, hu⟩ := radial_unit hp.2.2
  obtain ⟨K, hK, meas, norm, hcone⟩ := H hb (radial_within hp hr) hu
  rw [← hf.eval hb hp hr, ← hf₀.eq, ← meas]
  have hc' : ∀ y ∈ slab w b p.x,
      ContDiffAt ℝ (3 : ℕ) ((L ∘ i.eval d f) ∘ atLayer p.x) y := by
    intro y hy
    have h := hf.cd (slab_mem hp.1 hy).1
    exact ((L.contDiff.contDiffAt.comp _ (i.eval_smooth h)).comp y (layer_cd p.x).contDiffAt).of_le
      (WithTop.coe_le_coe.mpr le_top)
  have h := ConeSobolev.estimate (μ := volume) (f := (L ∘ i.eval d f) ∘ atLayer p.x) hd hK
    (meas.symm ▸ hc) norm slab_compact hc' hcone
  rw [show (5 : ℝ) = 2 + ↑(3:ℕ) by norm_num]
  exact h

/-! ## Sobolev estimate in the probe scale -/

private theorem slice_jet {f : Hy (Pt → E)} {A : Hy ℝ} {p : Hy Pt}
    (h : JetAt .base 3 A (f ∘ p.zoom) p) :
    JetAt .base 3 A (f ∘ atLayer p.x) (p.t, p.q) := by
  have inner : JetAt .base 3 1 (atLayer 0) 0 :=
    .of_near (layer_cd 0).contDiffAt (.const 0)
  refine .of_at_origin <| (inner.comp_left h.at_origin (.const 3)).congr ?_
  refine .of_forall (.of_forall fun z => congrArg f (Prod.ext (Prod.ext rfl ?_) rfl))
  change p.x = p.x * (1 + (p.x + 0) - p.x)
  ring

variable {b : Hy Box} {f : Hy (Pair E)} {d A : Hy ℝ} {n : ℕ}
    {p : Hy Pt} {i : Probe} (L : E →L[ℝ] E)

/-- Cost of the H³ density, from local higher probe bounds. -/
private theorem fees_bound (hp : Ev p.Regular) (hf : Smooth f p)
    (hi : i.cost + 3 ≤ n)
    (tap : ∀ j : Probe, j.cost ≤ n → L (j.eval d f p) ◁ A) :
    fees (L ∘ i.eval d f) p.x p ≲ A^2 := by
  refine (Budget.bound_base.mp (slice_jet ?_).bound).pow 2
  refine (zoom_jet_iff hp ?_).mpr (fun l hl => ?_)
  · exact Ev.mono hf fun h => L.contDiff.contDiffAt.comp _ (i.eval_smooth h)
  · refine (tap (i.more l) (by rw [i.cost_more]; omega)).congr ?_
    filter_upwards [hf] with _ h
    rw [i.eval_more _ h]
    exact walk_map _ L ((i.eval_smooth h).of_le (WithTop.coe_le_coe.mpr le_top))

/-- Sobolev estimate: loss of three probes.
From pointwise bounds A √P through order n and ∫P ≲ R²,
we get bounds A R through three orders less. -/
public theorem sobolev [CompleteSpace E] (hf : Ev (Round w b f))
    (hb : Ev (b.Ok w)) (hp : Ev (b.Within w p)) (hi : i.cost + 3 ≤ n)
    {P : Hy (Pt → ℝ)} {cost R : Hy ℝ}
    (sums : Ev (SumsTo w b p.x P cost)) (le : cost ≲ R^2)
    (pos : ∀ z : Hy Tang, Ev (z ∈ slab w b p.x) → Ev (0 ≤ P (atLayer p.x z)))
    (bound : ∀ z : Hy Tang, Ev (z ∈ slab w b p.x) →
      ∀ j : Probe, j.cost ≤ n → L (j.eval d f (atLayer p.x z)) ◁ A * √(P (atLayer p.x z))) :
    L (i.eval d f p) ◁ A*R := by
  let g : Hy (Pt → ℝ) := fees (L ∘ i.eval d f) p.x
  have fees : Ev (SumsTo w b p.x g (slice w b p.x g)) := by
    filter_upwards [hf, hb, hp] with _ hf hb hp
    refine .of_cont (hb.right_gt hp.1).le fun z hz => ?_
    have cd := i.eval_smooth (d := d) (hf.cd (slab_mem hp.1 hz).1)
    exact fees_cd (L.contDiff.contDiffAt.comp _ cd)

  obtain ⟨c, hc, h⟩ := cone_eval (E := E)
  have raw : Ev (c * ‖L (i.eval d f p)‖ ≤ 5 * √(c * slice w b p.x g)) := by
    filter_upwards [hf, hb, hp, fees] with _ hf hb hp fee
    exact h hb hp hf i d _ _ fee
  have int : slice w b p.x g ≲ A^2 * cost := by
    refine sums_bound fees (sums.mono fun s => s.mul _) (fun z hz => ?_)
    have mem := (hp.and hz).mono fun r => slab_mem r.1.1 r.2
    have h := fees_bound L mem.right
      ((hf.and mem.left).mono fun h => h.1.cd h.2) hi (bound z hz)
    refine ⟨(pos z hz).mono fun hp => mul_nonneg (sq_nonneg _) hp, h.trans ?_⟩
    ugrow [pos z hz]
  unfold Costs
  ugrow [raw, int, le, hc]

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Entropy
