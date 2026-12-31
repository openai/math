module

public import OAI.MathematicalPhysics.NewtonianGravity.Complex
import OAI.MathematicalPhysics.NewtonianGravity.Gateaux
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import OAI.MathematicalPhysics.NewtonianGravity.Est

/-!
# Holomorphic bounds

Calculus of `HolBound r f x M`, meaning analytic with sup bound `M` on the *open* ball.
In particular a Cauchy estimate `norm_iteratedFDeriv_le` in operator norm for the full
derivative and a fixed-point theorem `exists_fixed` on the same parameter ball.
The estimates don't require completeness; the fixed point uses a complete target.
-/

public section
noncomputable section

open Set Filter Metric
open scoped ContDiff Topology

namespace OAI.MathematicalPhysics.NewtonianGravity

variable {E F G H ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G]
  [NormedAddCommGroup H] [NormedSpace ℂ H]
  {f f' : E → F} {x y : E} {r s M N : ℝ}

namespace HolBound

theorem of_pos (h : 0 < r → HolBound r f x M) : HolBound r f x M :=
  ⟨fun z hz => (h (nonempty_ball.mp ⟨_, hz⟩)).analytic z hz,
    fun z hz => (h (nonempty_ball.mp ⟨_, hz⟩)).bound z hz⟩

theorem mono (h : HolBound r f x M) (hM : M ≤ N) : HolBound r f x N :=
  ⟨h.analytic, fun z hz => (h.bound z hz).trans hM⟩

theorem shrink (h : HolBound r f x M) (hs : s ≤ r) : HolBound s f x M :=
  ⟨h.analytic.mono (ball_subset_ball hs), fun _ hy => h.bound _ (ball_subset_ball hs hy)⟩

theorem move (h : HolBound r f x M) (hs : dist y x + s ≤ r) : HolBound s f y M := by
  have H := ball_subset_ball' ((add_comm ..).trans_le hs)
  exact ⟨h.analytic.mono H, fun z hz => h.bound z (H hz)⟩

theorem congr (h : HolBound r f x M) (he : EqOn f' f (ball x r)) :
    HolBound r f' x M :=
  ⟨h.analytic.congr isOpen_ball he.symm, fun z hz => he hz ▸ h.bound z hz⟩

theorem norm_le (h : HolBound r f x M) (hr : 0 < r) : ‖f x‖ ≤ M :=
  h.bound x (mem_ball_self hr)

theorem nonneg (h : HolBound r f x M) (hr : 0 < r) : 0 ≤ M :=
  (norm_nonneg _).trans (h.norm_le hr)

theorem contDiffAt (h : HolBound r f x M) (hr : 0 < r) {k : ℕ∞ω} : ContDiffAt ℂ k f x :=
  (h.analytic.contDiffOn isOpen_ball.uniqueDiffOn).contDiffAt (ball_mem_nhds _ hr)

theorem analyticAt (h : HolBound r f x M) (hr : 0 < r) : AnalyticAt ℂ f x :=
  h.analytic x (mem_ball_self hr)

/-! ### Algebra -/

theorem const (c : F) : HolBound r (fun _ => c) x ‖c‖ :=
  ⟨analyticOnNhd_const, fun _ _ => le_rfl⟩

theorem zero : HolBound r (fun _ => (0 : F)) x 0 := by
  simpa only [norm_zero] using (const (x := x) (r := r) (0 : F))

theorem add (h : HolBound r f x M) (h' : HolBound r f' x N) :
    HolBound r (fun y => f y + f' y) x (M + N) :=
  ⟨h.analytic.add h'.analytic, fun z hz => by est [h.bound z hz, h'.bound z hz]⟩

theorem neg (h : HolBound r f x M) :
    HolBound r (fun y => -f y) x M :=
  ⟨h.analytic.neg, fun z hz => by est [h.bound z hz]⟩

theorem sub (h : HolBound r f x M) (h' : HolBound r f' x N) :
    HolBound r (fun y => f y - f' y) x (M + N) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

theorem sum {S : Finset ι} {f : ι → E → F} {M : ι → ℝ}
    (h : ∀ i ∈ S, HolBound r (f i) x (M i)) :
    HolBound r (fun y => ∑ i ∈ S, f i y) x (∑ i ∈ S, M i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem tsum [CompleteSpace F] {f : ι → E → F} {x : E} {M : ι → ℝ} {L : ℝ}
    (hs : HasSum M L) (h : ∀ i, HolBound r (f i) x (M i)) :
    HolBound r (fun y => ∑' i, f i y) x L := by
  constructor
  · have ht := tendstoUniformlyOn_tsum hs.summable (fun i => (h i).bound)
    refine TendstoLocallyUniformlyOn.analyticOnNhd ht.tendstoLocallyUniformlyOn (.of_forall fun s =>
      ?_) isOpen_ball
    exact (sum (fun i _ => h i)).analytic.differentiableOn
  · exact fun y hy => tsum_of_norm_bounded hs fun i => (h i).bound y hy

theorem clm (A : F →L[ℂ] G) (h : HolBound r f x M) :
    HolBound r (fun y => A (f y)) x (‖A‖ * M) :=
  ⟨fun z hz => (A.analyticAt _).comp (h.analytic z hz), fun z hz => A.le_opNorm_of_le (h.bound z hz)⟩

theorem iso (A : F ≃ₗᵢ[ℂ] G) (h : HolBound r f x M) :
    HolBound r (fun y => A (f y)) x M :=
  ⟨(h.clm A.toLinearIsometry.toContinuousLinearMap).analytic,
    fun z hz => (A.norm_map _).trans_le (h.bound z hz)⟩

theorem clm_apply {A : E → F →L[ℂ] G}
    (h : HolBound r A x M) (h' : HolBound r f x N) :
    HolBound r (fun y => A y (f y)) x (M * N) :=
  ⟨fun z hz => ((ContinuousLinearMap.id ℂ (F →L[ℂ] G)).analyticAt_bilinear _).comp₂
    (h.analytic z hz) (h'.analytic z hz),
    fun z hz => (A z).le_of_opNorm_le_of_le (h.bound z hz) (h'.bound z hz)⟩

theorem bilin {g : E → G} (B : F →L[ℂ] G →L[ℂ] H)
    (h : HolBound r f x M) (h' : HolBound r g x N) :
    HolBound r (fun y => B (f y) (g y)) x (‖B‖ * M * N) :=
  (h.clm B).clm_apply h'

theorem smul {g : E → ℂ} (h : HolBound r g x M) (h' : HolBound r f x N) :
    HolBound r (fun y => g y • f y) x (M * N) :=
  ⟨h.analytic.smul h'.analytic, fun z hz => by est [h.bound z hz, h'.bound z hz]⟩

theorem mul {f g : E → ℂ} (h : HolBound r f x M) (h' : HolBound r g x N) :
    HolBound r (fun y => f y * g y) x (M * N) :=
  h.smul h'

theorem pow {f : E → ℂ} (h : HolBound r f x M) (n : ℕ) :
    HolBound r (fun y => f y ^ n) x (M ^ n) := by
  induction n with
  | zero => simpa only [pow_zero, norm_one] using (const (x := x) (r := r) (1 : ℂ))
  | succ n ih => simpa only [pow_succ] using ih.mul h

theorem prodMk {g : E → G} (h : HolBound r f x M) (h' : HolBound r g x N) :
    HolBound r (fun y => (f y, g y)) x (max M N) :=
  ⟨fun z hz => (h.analytic z hz).prod (h'.analytic z hz),
    fun z hz => max_le_max (h.bound z hz) (h'.bound z hz)⟩

theorem fst {f : E → F × G} (h : HolBound r f x M) :
    HolBound r (fun y => (f y).1) x M :=
  ⟨fun z hz => ((ContinuousLinearMap.fst ℂ F G).analyticAt _).comp (h.analytic z hz),
    fun z hz => (le_max_left ..).trans (h.bound z hz)⟩

theorem snd {f : E → F × G} (h : HolBound r f x M) :
    HolBound r (fun y => (f y).2) x M :=
  ⟨fun z hz => ((ContinuousLinearMap.snd ℂ F G).analyticAt _).comp (h.analytic z hz),
    fun z hz => (le_max_right ..).trans (h.bound z hz)⟩

section
variable {V : ι → Type*} [Fintype ι]
  [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℂ (V i)]
  {f : E → (i : ι) → V i}

theorem pi (hM : 0 ≤ M) (h : ∀ i, HolBound r (fun y => f y i) x M) :
    HolBound r f x M :=
  ⟨fun z hz => analyticAt_pi_iff.mpr fun i => (h i).analytic z hz,
    fun z hz => (pi_norm_le_iff_of_nonneg hM).mpr fun i => (h i).bound z hz⟩

theorem apply (h : HolBound r f x M) (i : ι) :
    HolBound r (fun y => f y i) x M :=
  ⟨fun z hz => analyticAt_pi_iff.mp (h.analytic z hz) i,
    fun z hz => (norm_le_pi_norm ..).trans (h.bound z hz)⟩

end

protected theorem id : HolBound r (fun y => y) x (‖x‖ + r) :=
  ⟨analyticOnNhd_id, fun _ hz => by est [mem_ball.mp hz]⟩

theorem sub_center : HolBound r (fun y => y - x) x r :=
  ⟨analyticOnNhd_id.sub analyticOnNhd_const, fun _ hz => by est [mem_ball.mp hz]⟩

/-! ### Cauchy and Schwarz -/

theorem norm_fderiv_le (h : HolBound r f x M) (hr : 0 < r) :
    ‖fderiv ℂ f x‖ ≤ M / r := by
  -- Apply Schwarz to the odd difference around x to center both balls.
  let j (y : E) := x + x - y
  let g := f - f ∘ j
  have jx : j x = x := add_sub_cancel_right ..
  have jm : MapsTo j (ball x r) (ball x r) := by
    intro y hy
    rw [mem_ball, dist_eq_norm_sub, show j y - x = x - y by unfold j; abel]
    exact (norm_sub_rev ..).trans_lt (by est [mem_ball.mp hy])
  have gm : MapsTo g (ball x r) (closedBall (g x) (M + M)) := by
    rw [show g x = 0 by simp [g, jx]]
    intro y hy
    change f y - f (j y) ∈ _
    rw [mem_closedBall, dist_zero_right]
    est [h.bound y hy, h.bound _ (jm hy)]
  have ga : AnalyticOnNhd ℂ g (ball x r) :=
    h.analytic.sub (h.analytic.comp (analyticOnNhd_const.sub analyticOnNhd_id) jm)
  have H := Complex.norm_fderiv_le_div_of_mapsTo_ball ga.differentiableOn gm hr
  have df := (h.analyticAt hr).differentiableAt.hasFDerivAt
  have df' : HasFDerivAt f (fderiv ℂ f x) (j x) := by rwa [jx]
  rw [(df.sub (df'.comp x ((hasFDerivAt_id x).const_sub _))).fderiv,
    ContinuousLinearMap.comp_neg, ContinuousLinearMap.comp_id, sub_neg_eq_add,
    ← two_smul ℂ, norm_smul, Complex.norm_ofNat] at H
  rw [add_div] at H
  rw [← two_mul] at H
  exact le_of_mul_le_mul_left H (by norm_num)

protected theorem fderiv (h : HolBound r f x M) (hs : s < r) :
    HolBound s (fderiv ℂ f) x (M / (r - s)) :=
  ⟨((h.shrink hs.le).analytic.fderiv_of_isOpen isOpen_ball),
    fun y hy => (h.move (by est [mem_ball.mp hy])).norm_fderiv_le (sub_pos.mpr hs)⟩

theorem norm_iteratedFDeriv_le (h : HolBound r f x M) (hr : 0 < r) (n : ℕ) :
    ‖iteratedFDeriv ℂ n f x‖ ≤ (n / r) ^ n * M := by
  -- Each differentiation spends a radius d.
  have aux (d : ℝ) (hd : 0 < d) (k : ℕ) (y : E) (hy : y ∈ ball x r)
      (hle : dist y x + k*d ≤ r) :
      ‖iteratedFDeriv ℂ k f y‖ ≤ d⁻¹ ^ k * M := by
    induction k generalizing y with
    | zero => rw [norm_iteratedFDeriv_zero, pow_zero, one_mul]; exact h.bound y hy
    | succ k ih =>
      push_cast at hle
      have sub : ball y d ⊆ ball x r := ball_subset_ball' (by est [hle, hd])
      have H : HolBound d (iteratedFDeriv ℂ k f) y (d⁻¹ ^ k * M) :=
        ⟨(h.analytic.iteratedFDeriv_of_isOpen isOpen_ball k).mono sub, fun z hz =>
          ih z (sub hz) (by est [hle, mem_ball.mp hz, dist_triangle z y x])⟩
      rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, LinearIsometryEquiv.norm_map,
        pow_succ', mul_assoc, ← div_eq_inv_mul]
      exact H.norm_fderiv_le hd
  rcases n.eq_zero_or_pos with h0 | hn
  · rw [h0, norm_iteratedFDeriv_zero, pow_zero, one_mul]
    exact h.norm_le hr
  rw [← inv_div]
  apply aux _ (by positivity) n x (mem_ball_self hr)
  rw [dist_self, zero_add, mul_div_cancel₀]
  positivity

theorem bound_iterated_scaled (h : HolBound r f x M) (hr : 0 < r) {j k : ℕ} (hj : j ≤ k) :
    ‖iteratedFDeriv ℂ j f x‖ * r ^ j ≤ (k : ℝ) ^ k * M := by
  refine (mul_le_mul_of_nonneg_right (h.norm_iteratedFDeriv_le hr j) (by positivity)).trans ?_
  rw [mul_right_comm, ← mul_pow, div_mul_cancel₀ _ hr.ne']
  apply mul_le_mul_of_nonneg_right _ (h.nonneg hr)
  rcases hj.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hj) _).trans
      (pow_le_pow_right₀ (by exact_mod_cast show 1 ≤ k by omega) hj)

theorem cScaled [NormedSpace ℝ E] [NormedSpace ℝ F] (h : HolBound r f x M) (hr : 0 < r)
    (k : ℕ) : CScaled k r f x ((k : ℝ) ^ k * M) := by
  refine ⟨(h.contDiffAt hr).restrict_scalars ℝ, fun j hj => ?_⟩
  rw [← (h.contDiffAt hr).restrictScalars_iteratedFDeriv, Function.comp_apply,
    ContinuousMultilinearMap.norm_restrictScalars, abs_of_pos hr]
  exact h.bound_iterated_scaled hr hj

theorem schwarz (h : HolBound r f x M) (hx : f x = 0) (hy : y ∈ ball x r) :
    ‖f y‖ ≤ M * dist y x / r := by
  have hm : MapsTo f (ball x r) (closedBall (f x) M) := by
    rw [hx]; intro z hz
    rw [mem_closedBall, dist_zero_right]
    exact h.bound z hz
  simpa only [hx, dist_zero_right, div_mul_eq_mul_div] using
    Complex.dist_le_div_mul_dist_of_mapsTo_ball h.analytic.differentiableOn hm hy

theorem schwarz_bound (h : HolBound r f x M) (hx : f x = 0) (hs : s ≤ r) :
    HolBound s f x (M * s / r) := by
  refine ⟨(h.shrink hs).analytic, fun z hz => ?_⟩
  have hy := ball_subset_ball hs hz
  have hr := nonempty_ball.mp ⟨_, hy⟩
  exact (h.schwarz hx hy).trans (by est [hr, h.nonneg hr, mem_ball.mp hz])

theorem variation (h : HolBound r f x M) (hs : s ≤ r) :
    HolBound s (fun y => f y - f x) x (2 * M * s / r) := by
  refine of_pos fun hs' => ?_
  have hx := h.norm_le (hs'.trans_le hs)
  exact ((h.sub (const _)).mono (by est [hx])).schwarz_bound (sub_self _) hs

theorem lip (h : HolBound r f x M) (hs : s < r)
    {z : E} (hy : y ∈ closedBall x s) (hz : z ∈ closedBall x s) :
    dist (f y) (f z) ≤ M / (r - s) * dist y z := by
  let := NormedSpace.restrictScalars ℝ ℂ E
  rw [dist_eq_norm_sub, dist_eq_norm_sub]
  exact (convex_closedBall x s).norm_image_sub_le_of_norm_fderiv_le
    (fun w hw => (h.analytic w (closedBall_subset_ball hs hw)).differentiableAt)
    (fun w hw => (h.move (by est [mem_closedBall.mp hw])).norm_fderiv_le (sub_pos.mpr hs)) hz hy

private theorem analytic_sub {c : F} (h : HolBound r (fun y => f y - c) x M) :
    AnalyticOnNhd ℂ f (ball x r) :=
  (h.analytic.add (analyticOnNhd_const (v := c))).congr isOpen_ball
    (fun _ _ => sub_add_cancel ..)

/-! ### Composition -/

theorem comp_mapsTo {g : F → G} {c : F}
    (hg : HolBound s g c N)
    (ha : AnalyticOnNhd ℂ f (ball x r))
    (hm : MapsTo f (ball x r) (ball c s)) :
    HolBound r (fun y => g (f y)) x N :=
  ⟨hg.analytic.comp ha hm, fun _ hy => hg.bound _ (hm hy)⟩

theorem comp {g : F → G}
    (hg : HolBound s g (f x) N)
    (hf : HolBound r (fun y => f y - f x) x s)
    (hs : 0 < s) :
    HolBound r (fun y => g (f y)) x N := by
  refine of_pos fun hr => hg.comp_mapsTo hf.analytic_sub ?_
  intro y hy
  rw [mem_ball, dist_eq_norm_sub]
  exact (hf.schwarz (sub_self _) hy).trans_lt ((div_lt_iff₀ hr).mpr
    (mul_lt_mul_of_pos_left (mem_ball.mp hy) hs))

theorem comp_lt {g : F → G} {c : F}
    (hg : HolBound s g c N)
    (hf : HolBound r (fun y => f y - c) x M)
    (hs : M < s) :
    HolBound r (fun y => g (f y)) x N := by
  refine hg.comp_mapsTo hf.analytic_sub ?_
  intro y hy
  rw [mem_ball, dist_eq_norm_sub]
  exact (hf.bound y hy).trans_lt hs

theorem comp_zero {g : F → G}
    (hg : HolBound s g 0 N)
    (hf : HolBound r f x M)
    (hs : M < s) :
    HolBound r (fun y => g (f y)) x N :=
  hg.comp_lt (by simpa only [sub_zero] using hf) hs

theorem translate {c : E} (h : HolBound r f (c + x) M) :
    HolBound r (fun y => f (c + y)) x M := by
  refine h.comp_mapsTo (analyticOnNhd_const.add analyticOnNhd_id) ?_
  intro y hy
  rwa [mem_ball, dist_add_left]

theorem comp_iso (A : G ≃ₗᵢ[ℂ] E) {z : G} (h : HolBound r f (A z) M) :
    HolBound r (fun y => f (A y)) z M :=
  h.comp_mapsTo (A.toLinearIsometry.toContinuousLinearMap.analyticOnNhd _)
    fun _ hy => (A.isometry.dist_eq _ _).trans_lt hy

theorem comp_clm {A : G →L[ℂ] E} {z : G} (h : HolBound r f (A z) M)
    (hr : 0 < r) (ha : ‖A‖ * s ≤ r) :
    HolBound s (fun y => f (A y)) z M := by
  refine h.comp ?_ hr
  exact ((sub_center.clm A).mono ha).congr (fun y _ => (map_sub A y z).symm)

/-- Lipschitz composition estimate using bounds relative to a reference point. -/
theorem comp_sub {g : F → G} {c : F} {ε : ℝ}
    (hg : HolBound s g c N)
    (hf : HolBound r (fun y => f y - c) x M)
    (hf' : HolBound r (fun y => f' y - c) x M)
    (h : HolBound r (fun y => f y - f' y) x ε)
    (hs : M < s) :
    HolBound r (fun y => g (f y) - g (f' y)) x (N / (s - M) * ε) := by
  refine of_pos fun hr => ⟨(hg.comp_lt hf hs).analytic.sub (hg.comp_lt hf' hs).analytic, ?_⟩
  intro y hy
  have hN := hg.nonneg ((hf.nonneg hr).trans_lt hs)
  rw [← dist_eq_norm_sub]
  refine (hg.lip hs ?_ ?_).trans ?_
  · rw [mem_closedBall, dist_eq_norm_sub]
    exact hf.bound y hy
  · rw [mem_closedBall, dist_eq_norm_sub]
    exact hf'.bound y hy
  · rw [dist_eq_norm_sub]
    exact mul_le_mul_of_nonneg_left (h.bound y hy) (div_nonneg hN (sub_nonneg.mpr hs.le))

theorem inv {f : E → ℂ} {c : ℂ}
    (h : HolBound r (fun y => f y - c) x M) (hc : M < ‖c‖) :
    HolBound r (fun y => (f y)⁻¹) x ((‖c‖ - M)⁻¹) := by
  have hp := sub_pos.mpr hc
  have hl y (hy : y ∈ ball x r) : ‖c‖ - M ≤ ‖f y‖ :=
    by est [h.bound y hy, norm_sub_norm_le c (f y)]
  refine ⟨fun y hy => (h.analytic_sub y hy).inv (norm_pos_iff.mp (hp.trans_le (hl y hy))), ?_⟩
  intro y hy
  rw [norm_inv]
  exact inv_anti₀ hp (hl y hy)

/-! ### Slices -/

theorem slice {f : E × F → G} {c : F} (h : HolBound r f (x, c) M)
    {a : E} (ha : a ∈ ball x r) :
    HolBound r (fun y => f (a, y)) c M :=
  h.comp_mapsTo ((const a).prodMk HolBound.id).analytic fun _ hy =>
    max_lt (mem_ball.mp ha) (mem_ball.mp hy)

theorem slice_sub {f : G × E → F} {s t : G} {x : E} {M : ℝ}
    (h : HolBound r f (s, x) M) (ht : t ∈ ball s r) :
    HolBound r (fun y => f (t, y) - f (s, y)) x (2 * M * dist t s / r) := by
  have hs : s ∈ ball s r := mem_ball_self ((dist_nonneg (x := t)).trans_lt ht)
  constructor
  · exact ((h.slice ht).sub (h.slice hs)).analytic
  · intro y hy
    have sl : HolBound r (fun a => f (a, y)) s M :=
      h.comp_mapsTo (HolBound.id.prodMk (.const y)).analytic
        (fun _ ha => max_lt (mem_ball.mp ha) (mem_ball.mp hy))
    have hc := (const (r := r) (x := s) (f (s, y))).mono (sl.bound s hs)
    rw [two_mul]
    exact (sl.sub hc).schwarz (sub_self _) ht

theorem subst_snd {f : E × F → G} {p : E → F} (h : HolBound r f (x, 0) M)
    (hp : HolBound r p x N) (hN : N < r) :
    HolBound r (fun a => f (a, p a)) x M := by
  refine h.comp_mapsTo (HolBound.id.prodMk hp).analytic ?_
  intro a ha
  have : dist (p a) 0 < r := (dist_zero_right _).trans_lt ((hp.bound a ha).trans_lt hN)
  exact max_lt (mem_ball.mp ha) this

/-! ### Fixed points -/

variable {f : E × F → F}

/-- Analytic contraction: iterate uniformly in parameter `a`. The bound on `f` itself
supplies the strict contraction factor (on the closed ball with radius `M`). -/
theorem exists_fixed [CompleteSpace F] (h : HolBound r f (x, 0) M)
    (hr : 0 < r) (hM : M < r/2) :
    ∃ g : E → F, HolBound r g x M ∧ ∀ a ∈ ball x r,
      f (a, g a) = g a ∧
      (∀ y, ‖y‖ < r → f (a, y) = y → y = g a) ∧
      Tendsto (fun n => (fun y => f (a, y))^[n] 0) atTop (𝓝 (g a)) := by
  have hM0 := h.nonneg hr
  have hMr : M < r := by est [hr, hM]
  let p n a := (fun y => f (a, y))^[n] 0
  have step n : p (n+1) = fun a => f (a, p n a) :=
    funext fun _ => Function.iterate_succ_apply' _ _ _
  have hp n : HolBound r (p n) x M := by
    induction n with
    | zero => exact zero.mono hM0
    | succ n ih => rw [step]; exact h.subst_snd ih hMr
  have pm n a (ha : a ∈ ball x r) : p n a ∈ closedBall 0 M := by
    rw [mem_closedBall, dist_zero_right]
    exact (hp n).bound a ha

  let q := M / (r - M)
  have q0 : 0 ≤ q := div_nonneg hM0 (by est [hMr])
  have q1 : q < 1 := (div_lt_one (sub_pos.mpr hMr)).mpr (by est [hM])
  have tail m n a (ha : a ∈ ball x r) k :
      dist (p (m+k) a) (p (n+k) a) ≤ q ^ k * (M+M) := by
    induction k with
    | zero =>
      rw [pow_zero, one_mul]
      exact (dist_triangle_right _ _ 0).trans (add_le_add (pm _ _ ha) (pm _ _ ha))
    | succ k ih =>
      rw [← add_assoc, ← add_assoc, step, step, pow_succ', mul_assoc]
      exact ((h.slice ha).lip hMr (pm _ _ ha) (pm _ _ ha)).trans
        (mul_le_mul_of_nonneg_left ih q0)
  have ht : Tendsto (fun k => q ^ k * (M+M)) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one q0 q1).mul_const (M+M)
  have hc : UniformCauchySeqOn p atTop (ball x r) := by
    refine uniformCauchySeqOn_iff.mpr fun ε hε => ?_
    obtain ⟨k, hk⟩ := (ht.eventually (gt_mem_nhds hε)).exists
    refine ⟨k, fun m hm n hn a ha => ?_⟩
    rw [← Nat.sub_add_cancel hm, ← Nat.sub_add_cancel hn]
    exact (tail _ _ a ha k).trans_lt hk

  let g a := limUnder atTop fun n => p n a
  have hu : TendstoUniformlyOn p g atTop (ball x r) :=
    hc.tendstoUniformlyOn_of_tendsto fun _ ha => (hc.cauchySeq ha).tendsto_limUnder
  have gm a (ha : a ∈ ball x r) : g a ∈ closedBall 0 M :=
    isClosed_closedBall.mem_of_tendsto (hu.tendsto_at ha)
      (Eventually.of_forall fun n => pm n a ha)
  refine ⟨g, ⟨?_, fun a ha => (dist_zero_right _).symm.trans_le (gm a ha)⟩, ?_⟩
  · exact TendstoLocallyUniformlyOn.analyticOnNhd hu.tendstoLocallyUniformlyOn
      (Eventually.of_forall fun n => (hp n).analytic.differentiableOn) isOpen_ball

  intro a ha
  have hslice := h.slice ha
  have fix : f (a, g a) = g a := by
    have hlim : Tendsto (fun n => f (a, p n a)) atTop (𝓝 (f (a, g a))) :=
      (hslice.analytic _ (closedBall_subset_ball hMr (gm a ha))).continuousAt.tendsto.comp
        (hu.tendsto_at ha)
    apply tendsto_nhds_unique hlim
    have shift : Tendsto (fun n => p (n+1) a) atTop (𝓝 (g a)) :=
      (tendsto_add_atTop_iff_nat 1).mpr (hu.tendsto_at ha)
    simpa only [step] using shift
  refine ⟨fix, fun y hy he => ?_, hu.tendsto_at ha⟩
  have ym : y ∈ closedBall 0 M := by
    rw [mem_closedBall, dist_zero_right, ← he]
    exact hslice.bound y ((dist_zero_right _).trans_lt hy)
  have hb : dist (f (a, y)) (f (a, g a)) ≤ q * dist y (g a) :=
    hslice.lip hMr ym (gm a ha)
  rw [he, fix] at hb
  by_contra hne
  exact (mul_lt_of_lt_one_left (dist_pos.mpr hne) q1).not_ge hb

end HolBound
end OAI.MathematicalPhysics.NewtonianGravity
