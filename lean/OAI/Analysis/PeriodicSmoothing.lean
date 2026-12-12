import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Tactic

/-!
Convolution approximates a family of embedded periodic curves by a smooth family. Local projected
slope bounds and separation of distant parameters preserve injectivity within each period.
-/

namespace OAI.Analysis.PeriodicSmoothing

noncomputable section
open Function Filter _root_.Topology Set Metric MeasureTheory ContinuousLinearMap
open scoped _root_.Topology ContDiff Convolution

abbrev ParameterPlane := ℝ × ℝ

variable {E : Type*}[NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

abbrev haarMeasure : Measure ParameterPlane := Measure.addHaar

abbrev mollify (f : ParameterPlane→E) (Φ : ContDiffBump (0 : ParameterPlane)) : ParameterPlane→E :=
  Φ.normed haarMeasure ⋆[lsmul ℝ ℝ, haarMeasure] f

omit [CompleteSpace E] in
lemma mollify.contDiff {f : ParameterPlane→E} (F : Continuous f)
    (Φ : ContDiffBump (0 : ParameterPlane)) :
    ContDiff ℝ ∞ (mollify f Φ) :=
  Φ.hasCompactSupport_normed.contDiff_convolution_left _ Φ.contDiff_normed F.locallyIntegrable

omit [CompleteSpace E] in
lemma mollify.periodic {f : ParameterPlane→E} {l : ℝ} (F : ∀ t, Periodic (fun x => f (t, x)) l)
    (Φ : ContDiffBump (0 : ParameterPlane)) (t : ℝ) :
    Periodic (fun x => mollify f Φ (t, x)) l := fun x => integral_congr_ae (Eventually.of_forall (fun y => by dsimp only; rw [show (t, x+l)-y = (t-y.1, x-y.2+l) from Prod.ext rfl (by change x+l-y.2 = x-y.2+l; abel), show f _ = _ from F (t-y.1) (x-y.2)]; rfl))

def PositiveSlopeAt (f : ParameterPlane→E) (x : ParameterPlane) : Prop :=
  ∃ (r : ℝ), 0 < r ∧ ∃ (B : E→L[ℝ]ℝ),
    ∀ a ∈ Metric.ball x r, ∀ b ∈ Metric.ball x r, a.1 = b.1 → a.2 < b.2 → b.2-a.2 ≤ B (f b)-B (f a)

lemma mollify.lower_bound {f : ParameterPlane→E} {x : ParameterPlane} (hf : Continuous f) {r : ℝ}
    (Φ : ContDiffBump (0 : ParameterPlane))
    (U:Φ.rOut < r/2) {B : E→L[ℝ]ℝ}
    (e : ∀ a ∈ Metric.ball x r, ∀ b ∈ Metric.ball x r, a.1 = b.1 → a.2 < b.2 → b.2-a.2 ≤
        B (f b)-B (f a))
    (a b : ParameterPlane)(u : a ∈ Metric.ball x (r/2))(v : b ∈ Metric.ball x (r/2))(p : a.1 =
        b.1)(h : a.2 < b.2) :
    b.2-a.2 ≤ B (mollify f Φ b)-B (mollify f Φ a) := by
  let K := Φ.normed haarMeasure
  have k (x) : Integrable (fun t => K t • f (x-t)) haarMeasure :=
    (Φ.hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ) (Φ.contDiff_normed (n := 1)).continuous (hf.locallyIntegrable) x)
  have L x : B (mollify f Φ x) = ∫ t, B (K t • f (x-t)) ∂haarMeasure :=
    (B.integral_comp_comm (k x)).symm
  let q := b.2-a.2
  have Q : Integrable (fun t : ParameterPlane => K t • q) haarMeasure :=
    Φ.integrable_normed.smul_const q
  change q ≤ _
  calc
    q = _ := (Φ.integral_normed_smul haarMeasure q).symm
    _ ≤ ∫ t, (B (K t • f (b-t))- B (K t • f (a-t))) ∂haarMeasure := by
      refine integral_mono Q ((B.integrable_comp (k b)).sub (B.integrable_comp (k a))) (fun t => ?_)
      change K t • q ≤ _
      by_cases eq : K t = 0
      · simp [eq]
      have i : t∈ Metric.ball (0:ParameterPlane) Φ.rOut := by rw [← Φ.support_normed_eq (μ:=haarMeasure)]; exact eq
      have l (c : ParameterPlane)(m : c ∈ Metric.ball x (r/2)) : c - t ∈ Metric.ball x r := by
        apply lt_of_le_of_lt (dist_triangle _ c _)
        rw [show dist (c-t) c = dist t 0 from ?_]; apply lt_of_lt_of_le (add_lt_add (lt_trans i U) m) (by linarith)
        simp [dist_eq_norm]
      have R := e (a-t) (l a u) (b-t) (l b v) (by simp [p]) (by simpa using h)
      rw [map_smul, map_smul, ← smul_sub]
      refine mul_le_mul_of_nonneg_left ?_ (Φ.nonneg_normed t)
      exact le_trans (le_of_eq (by dsimp [q]; abel)) R
    _ = _ := by rw [L,L,integral_sub (B.integrable_comp (k b)) (B.integrable_comp (k a))]

lemma mollify.dist_lt {f : ParameterPlane→E} {S : Set ParameterPlane} (hf : Continuous f)
    (v : IsCompact S) {ε : ℝ} (t : 0 < ε) :
    ∃ d > 0, ∀Φ : ContDiffBump (0 : ParameterPlane), Φ.rOut < d→∀x ∈ S, dist (mollify f Φ x) (f x) <
      ε := by
  obtain ⟨d, u, k⟩ :=
    Metric.uniformContinuousOn_iff.mp
      ((show IsCompact (cthickening 1 S) from v.cthickening).uniformContinuousOn_of_continuous
        hf.continuousOn) (ε/2) (half_pos t)
  refine ⟨min 1 d, lt_min one_pos u, fun Φ o x p => lt_of_le_of_lt
      (Φ.dist_normed_convolution_le hf.aestronglyMeasurable ?_) (half_lt_self t)⟩
  intro y i
  have v : dist y x < d := lt_trans i (lt_of_lt_of_le o (min_le_right ..)); have w : dist y x ≤ 1 := (lt_trans i (lt_of_lt_of_le o (min_le_left ..))).le
  exact (k _ (mem_cthickening_of_dist_le _ x _ _ p w) _ (self_subset_cthickening S p) v).le

/-- For sufficiently narrow Φ, on compact set S uniform cone test over balls radius *s independent of Φ*, choosing linear forms varying x. -/
lemma mollify.uniform_slope_bound {f : ParameterPlane→E} {S : Set ParameterPlane}
    (hf : Continuous f) (v : IsCompact S) (j : ∀ x ∈ S, PositiveSlopeAt f x) :
    ∃ d > 0, ∀ x ∈ S, ∃ B : E→L[ℝ]ℝ, ∀ a ∈ Metric.ball x d, ∀ b ∈ Metric.ball x d, a.1 = b.1→a.2 <
      b.2→
      b.2-a.2 ≤ B (f b)-B (f a) ∧ ∀Φ : ContDiffBump (0 : ParameterPlane), Φ.rOut < d→ b.2-a.2 ≤
        B (mollify f Φ b)-B (mollify f Φ a) := by
  choose l p B w using fun x : S => j x x.prop
  obtain ⟨D, u, g⟩ :=
    lebesgue_number_lemma_of_metric v (fun x : S => isOpen_ball (x := x.val) (ε := l x/3))
    (fun x k => mem_iUnion.mpr ⟨(⟨x, k⟩ : S), mem_ball_self (show 0 < l _/3 from div_pos (p ⟨x, k⟩) (by norm_num))⟩)

  refine ⟨D/6, by linarith, fun x t => ?_⟩
  obtain ⟨i, s⟩ := g x t
  have h1(x y : ParameterPlane)(_x : True) : True := trivial
  let y : ParameterPlane := x+(D/2, 0)
  have Y : dist y x=D/2 := by rw [dist_eq_norm, show y-x=(D/2,0) by unfold y; abel]; simp [Prod.norm_def,Real.norm_eq_abs,abs_of_pos u, (half_pos u).le]
  have M : D/6 ≤ l i / 2 := by
    have z : dist x i < l i/3 := s (mem_ball_self u)
    have t : dist y i < l i/3 := s (by rw [mem_ball, Y]; linarith)
    linarith [dist_triangle_right y x i]
  refine ⟨B i, fun a n b d c r => ⟨w i _ ?_ _ ?_ c r, fun k j => mollify.lower_bound hf k (j.trans_le M) a b ?_ ?_ c r (e := w i)⟩⟩ <;>
    apply (Metric.ball_subset_ball ?_) (s ((Metric.ball_subset_ball (by linarith : D/6 ≤ D)) (by assumption))) <;> linarith [p i]

end

end OAI.Analysis.PeriodicSmoothing

namespace OAI.Analysis.PeriodicSmoothing

noncomputable section
open Function Filter _root_.Topology Set Metric MeasureTheory ContinuousLinearMap
open scoped _root_.Topology ContDiff Convolution

variable {E : Type*}[NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

abbrev PeriodicFamily (L : ℝ) (f : ParameterPlane→E) : Prop := ∀t, Periodic (fun x => f (t, x)) L
-- Shift slope transport.
omit [CompleteSpace E] in
lemma PeriodicFamily.positiveSlopeAt_add_zsmul {L} {f : ParameterPlane→E} (F : PeriodicFamily L f)
    {x : ParameterPlane} (p : PositiveSlopeAt f x) (n : ℤ) :
    PositiveSlopeAt f (x.1, x.2+n • L) := by
  let N : ParameterPlane := (0, n • L); have l (x : ParameterPlane) : f (x-N) = f x := by
    rcases x with ⟨c, d⟩; simpa [N] using (F c).sub_zsmul_eq (x := d) n
  rcases p with ⟨r, v, B, p⟩
  have b{z : ParameterPlane}(i : z ∈ Metric.ball (x.1, x.2+n • L) r) : z - N ∈ Metric.ball x r := by
    erw [mem_ball, dist_eq_norm]; rw [mem_ball, dist_eq_norm] at i; rwa [show z-N-x = z-(x.1, x.2+n • L) from ?_]; have : x+N = (x.1, x.2+n • L) := Prod.ext (add_zero _) rfl; rw [← this]; abel
  refine ⟨r, v, B, fun a i c j u y => ?_⟩
  convert (p _ (b i) _ (b j) (show _ = _ from by simpa using u) (by simpa using y)) using 1
  · change a.1 = c.1 at u
    change _ = (c.2-_)-(a.2-_); abel
  simp_rw [l]

abbrev InjectiveWithinPeriod (L : ℝ) (f : ParameterPlane→E) (t : ℝ) : Prop :=
  ∀ a b : ℝ, a < b→ b < a+L → f (t, a) ≠ f (t, b)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] in
lemma injectiveWithinPeriod_iff_half {L : ℝ} (a : 0 < L) {f : ParameterPlane→E} (t : ℝ)
    (p : Periodic (fun x => f (t, x)) L) :
    InjectiveWithinPeriod L f t ↔
    ∀ x ∈ Icc 0 L, ∀ b : ℝ, 0 < b→ b ≤ L/2→ f (t, x) ≠ f (t, x+b) := by
  constructor
  · intro i x u b l r; exact i x _ (by linarith) (by linarith)
  intro s A B i h
  have l (x : ℝ) (b : ℝ)(v : 0 < b)(r : b ≤ L/2) : f (t, x) ≠ f (t, x+b) := by
    obtain ⟨n, v', _⟩ := existsUnique_add_zsmul_mem_Ico a x 0
    have g := s (x+n • L) (Ico_subset_Icc_self (by simpa only [zero_add] using v')) _ v r
    rwa [show x+n • L+b =
        x+b+n •
        L by abel, show f (t, x+b+n • L) = _ from p.zsmul n (x+b), show f (t, x+n • L) = _ from p.zsmul n x] at g
  rcases le_or_gt (B-A) (L/2) with p'|q
  · convert l A (B-A) (by linarith) p' using 2; (first | abel_nf)
  intro y; have u := l B (A+L-B) (by linarith) (by linarith)
  have U := p A
  apply u
  rw [show B+(A+L-B) = A+L from by abel]
  exact (U.trans y).symm

omit [NormedSpace ℝ E] [CompleteSpace E] in
lemma uniform_separation {f : ParameterPlane→E} (e : Continuous f) {L : ℝ} (h : 0 < L) {K : Set ℝ}
    (k : IsCompact K) (u : ∀t ∈ K, InjectiveWithinPeriod L f t) {δ : ℝ} (v : 0 < δ) :
    ∃ ε > 0, ∀t ∈ K, ∀ a ∈ Icc (0 : ℝ) L, ∀ b ∈ Icc δ (L/2), ε ≤ dist (f (t, a)) (f (t, a+b)) := by
  let D := K ×ˢ (Icc 0 L ×ˢ Icc δ (L/2))
  have d : IsCompact D := k.prod (isCompact_Icc.prod isCompact_Icc)
  let g := fun x : ℝ × ParameterPlane => dist (f (x.1, x.2.1)) (f (x.1, x.2.1+x.2.2))
  by_cases m : D.Nonempty
  · obtain ⟨r, w, U⟩ := d.exists_isMinOn m (show Continuous g from by unfold g; fun_prop).continuousOn
    exact ⟨g r, dist_pos.mpr (u r.1 w.1 _ _ (lt_add_of_pos_right _ (v.trans_le w.2.2.1))
          (by linarith [w.2.2.2])), fun t i a x b y => U (show (t, a, b) ∈ D from ⟨i, x, y⟩)⟩
  exact ⟨1, zero_lt_one, fun t i a x b y => False.elim (m ⟨(t, a, b), i, x, y⟩)⟩

open scoped Manifold

theorem exists_smooth_approximation {f : ParameterPlane→E} (h : Continuous f) {L : ℝ}
    (F : PeriodicFamily L f) (l : 0 < L)
    {K : Set ℝ}(k : IsCompact K)(i : ∀t ∈ K, InjectiveWithinPeriod L f t)(s : ∀x : ParameterPlane,
        x.1 ∈ K → PositiveSlopeAt f x)
    {A W : Set ℝ}(q : IsClosed A)(w : IsOpen W)(r : A ⊆ W)(b : ∀x : ParameterPlane,
        x.1 ∈ W→ ContDiffAt ℝ ∞ f x)
    {ε : ℝ}(p : 0 < ε) :
    ∃ g : ParameterPlane→E, ContDiff ℝ ∞ g ∧ PeriodicFamily L g ∧
      (∀ x : ParameterPlane, x.1 ∈ A → f=ᶠ[𝓝 x] g) ∧ (∀x : ParameterPlane, x.1 ∈
          K→PositiveSlopeAt g x ∧ dist (f x) (g x) < ε) ∧
      ∀ t ∈ K, InjectiveWithinPeriod L g t := by
  let V := Icc (0 : ℝ) (L+L)
  let S := K ×ˢ V
  have P0 : IsCompact S := k.prod isCompact_Icc
  obtain ⟨d, kd, ℰ⟩ := mollify.uniform_slope_bound h P0 (fun x n => s x n.1)
  obtain ⟨a, v, c⟩ := uniform_separation h l k i (δ := d) kd
  obtain ⟨y, t, Z⟩ := mollify.dist_lt h P0 (lt_min p (div_pos v (by norm_num : 0 < (3 : ℝ))))
  obtain ⟨θ, θ0, B⟩ := exists_between (lt_min kd t)
  let φ : ContDiffBump (0 : ParameterPlane) := ⟨θ/2, θ, half_pos θ0, half_lt_self θ0⟩
  let e : φ.rOut < min d y := B
  obtain ⟨J, j, j', j₂⟩ :=
    exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, ℝ) w.isClosed_compl q
      (show Disjoint Wᶜ A from disjoint_compl_left.mono_right r) (n := (⊤ : ENat))
  let g := fun x : ParameterPlane => (1-J x.1) • mollify f φ x+J x.1 • f x
  have gx (x : ParameterPlane) : ContDiffAt ℝ ∞ g x := by
    by_cases e : x.1 ∈ W
    · exact ((contDiffAt_const.sub ((contMDiff_iff_contDiff.mp J.contMDiff).contDiffAt.comp _
              contDiffAt_fst)).smul ((mollify.contDiff h φ).contDiffAt)).add
        (((contMDiff_iff_contDiff.mp J.contMDiff).contDiffAt.comp _ contDiffAt_fst).smul (b x e))
    apply ((mollify.contDiff h φ).contDiffAt).congr_of_eventuallyEq
    filter_upwards [(continuousAt_fst (p := x)) |>.eventually
        (j.filter_mono (nhds_le_nhdsSet (show x.1 ∈ Wᶜ from e)))] with y m
    simp [g, m]
  have gp : PeriodicFamily L g := fun t => by
    intro x
    change (1-J t)• _+J t • f (t, x+L) = _
    simp_rw [show f (t, x+L) = f (t, x) from F t x, show mollify f φ (t, x+L) = mollify f φ (t, x) from mollify.periodic F φ t x]; rfl
  have cost (x : ParameterPlane)(i : x ∈ S) : dist (f x) (g x) < min ε (a/3) := by
    rw [dist_eq_norm, show f x-g x = (1-J x.1) • (f x-mollify f φ x) from ?_, norm_smul]
    · obtain ⟨α, β⟩ := j₂ x.1
      rw [Real.norm_eq_abs, abs_of_nonneg (by change 0 ≤ 1-J x.1; linarith)]
      refine lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ?_) ?_
      · linarith
      rw [← dist_eq_norm, dist_comm]; exact Z _ (lt_of_lt_of_le e (min_le_right ..)) _ i
    · change _-(_+_) = _; simp [sub_smul, smul_sub]; abel
  have localCone (x : ParameterPlane)(h : x ∈ S) :
      ∃ B : E →L[ℝ] ℝ, ∀a ∈ Metric.ball x d, ∀b ∈ Metric.ball x d, a.1 = b.1→ a.2 < b.2→ b.2-a.2 ≤
        B (g b)-B (g a) := by
    obtain ⟨B, D⟩ := ℰ x h
    refine ⟨B, fun a i b k r l => ?_⟩
    obtain ⟨R, Y⟩ := D a i b k r l; specialize Y φ (lt_of_lt_of_le e (min_le_left ..))
    change _ ≤ B ((1-J b.1) • _ + J b.1 • _) - B ((1-J a.1) • _ + J a.1 • _)
    rw [map_add, map_add, map_smul, map_smul, map_smul, map_smul, r]
    simp only [smul_eq_mul]
    obtain ⟨H, T⟩ := j₂ b.1; nlinarith
  refine ⟨g, contDiff_iff_contDiffAt.mpr gx, gp, ?_, ?_,
      fun t m => (injectiveWithinPeriod_iff_half l t (gp t)).2 ?_⟩
  · intro x e
    filter_upwards [(continuousAt_fst (p := x)).eventually (j'.filter_mono
          (nhds_le_nhdsSet e))] with y i
    simp [g, i]
  · rintro ⟨t, x⟩ n
    obtain ⟨m, b, _⟩ := existsUnique_add_zsmul_mem_Ico l x 0
    let r : ParameterPlane := (t, x+m • L)
    have R : r ∈ S := ⟨n, b.1, (b.2.trans_le (by linarith)).le⟩
    obtain ⟨B, M⟩ := localCone r R
    refine ⟨by simpa [r] using gp.positiveSlopeAt_add_zsmul (x := r) (⟨d, kd, B, M⟩ : PositiveSlopeAt g r) (-m), ?_⟩
    rw [← show f r = f (t, x) from F t |>.zsmul m x, ← show g r = g (t, x) from gp t |>.zsmul m x]
    exact lt_of_lt_of_le (cost _ R) (min_le_left ..)
  intro a' j b h w
  by_cases z : b < d
  · let u : ParameterPlane := (t, a'); have s : u ∈ S := ⟨m, j.1, j.2.trans (by linarith)⟩
    obtain ⟨B, s'⟩ := localCone u s
    have k : (t, a'+b) ∈ Metric.ball u d :=
      (show Prod.mk t (a'+b) ∈ Metric.ball (t,
            a')
          d from by simpa [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, abs_of_pos h] using (show _ ∧ _ from And.intro kd z))
    intro p
    have w := s' (t, a') (mem_ball_self kd) (t, a'+b) k rfl (show a' < _ by simpa); rw [p, sub_self] at w; linarith
  intro p
  have k := cost (t, a') (show (t, a') ∈ S from ⟨m, j.1, j.2.trans (by linarith)⟩)
  have z' := cost (t, a'+b) (show (t, a'+b) ∈ S from ⟨m, by linarith[j.1], by linarith[j.2]⟩)
  have W := le_trans (c t m a' j b ⟨le_of_not_gt z, w⟩) (dist_triangle_right _ _ (g (t, a'+b)))
  rw [p] at k
  have L := min_le_right ε (a/3); linarith

omit [CompleteSpace E] in
lemma deriv_ne_zero {f : ParameterPlane→E} {x : ParameterPlane} (p : PositiveSlopeAt f x)
    (q : DifferentiableAt ℝ (fun t => f (x.1, t)) x.2) :
    deriv (fun t => f (x.1, t)) x.2 ≠ 0 := by
  obtain ⟨r, h, B, u⟩ := p
  intro v
  let g := fun t => B (f (x.1, t))
  have R : HasDerivAt g 0 x.2 := Eq.mp ?_ (B.hasFDerivAt.comp_hasDerivAt _ q.hasDerivAt)
  have d := (hasDerivAt_iff_tendsto_slope_left_right.mp R).2
  have s : ∀ᶠ t in 𝓝[>] x.2, 1 ≤ slope g x.2 t := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show x.2 < x.2+r by linarith)),
        self_mem_nhdsWithin] with y m w
    have w : x.2 < y := w; change y < x.2+r at m
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr w), one_mul]
    exact u _ (mem_ball_self h) _ (show (x.1, y) ∈ Metric.ball x r from by simp [mem_ball, Prod.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr w), h]; linarith) rfl w
  exact not_lt_of_ge (ge_of_tendsto d s) zero_lt_one
  congr 1; rw [v, map_zero]

end

end OAI.Analysis.PeriodicSmoothing
