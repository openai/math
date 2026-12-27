module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Compact
public import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.Convex.Caratheodory

/-! Maximum principle for prices along analytic curves.
Via powers, closed convex hulls and polynomial dimension.
Corollary: convexity along separable scores. -/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open BSD.H BSD.Flat Metric

variable {E I : Type} {b : Box E} {lam : ℝ}

namespace BSD.Ad.Price
variable [PseudoMetricSpace E] (P : Price E lam)

/-- Price bound extended to convex hull, paying loss according to the
number of distinct indices (not the ambient dimension). -/
theorem closed_hull_read [Finite I] (f : b.I → I)
    {s : Finset E} (hb : b.On s) {u : Set (I → ℂ)} {a : WithBot ℝ}
    (bound : ∀ x ∈ u, P (b.tensor (x ∘ f)) ≤ a)
    {x} (hx : x ∈ closure (convexHull ℝ u)) :
    P (b.tensor (x ∘ f)) ≤ a + ↑(P.slope s * Real.log (Nat.card I * 2 + 1)) := by
  let := Fintype.ofFinite I
  apply le_on_closure (f := fun x => P (b.tensor (x ∘ f))) ?_
    ((continuous_tensor continuous_const
      (continuous_pi fun i => _root_.continuous_apply (f i))).continuousOn)
    continuousOn_const hx
  intro x hx
  obtain ⟨L,_,z,w,hz,ha,hw,h₁,rfl⟩ := eq_pos_convex_span_of_mem_convexHull hx
  have card : Fintype.card L ≤ Nat.card I * 2 + 1 := by
    apply ha.card_le_finrank_succ.trans ((Nat.add_le_add_right (Submodule.finrank_le _) 1).trans _)
    rw [Module.finrank_pi_fintype]; simp [Nat.card_eq_fintype_card]
  have : Nonempty L := by by_contra! he; simp at h₁
  rw [show (∑ i, w i • z i) ∘ f = ∑ᶠ i, (w i : ℂ) • (z i ∘ f) by
    funext; simp [finsum_eq_sum_of_fintype]]
  apply (P.finsum_le hb _ (x := a) ?_).trans
  · apply add_le_add le_rfl
    rw [WithBot.coe_le_coe, Nat.card_eq_fintype_card]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by exact_mod_cast card))
      (P.slope_pos s).le
  · intro i
    rw [P.apply_tensor_smul]
    apply (add_le_of_nonpos_left ?_).trans (bound _ (hz ⟨i,rfl⟩))
    apply fee_nonpos P.pos.le
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hw i), ← h₁]
    exact Finset.single_le_sum (fun j _ => (hw j).le) (Finset.mem_univ _)

private def moment (n : ℕ) (x : I → ℂ) : (I → Fin (n+1)) → ℂ :=
  fun m => ∏ᶠ i, x i ^ (m i : ℕ)

omit [PseudoMetricSpace E] in
private theorem moment_hist (n : ℕ) (x : b.I → ℂ) :
    (b^n).tensor (moment n x ∘ hist) = (b.tensor x)^n := by
  let := Fintype.ofFinite b.I
  apply congrArg (b^n).tensor
  funext w
  rw [finprod_eq_prod_of_fintype, ← Equiv.prod_comp (histSort w _ rfl), Fintype.prod_sigma]
  simp [moment, finprod_eq_prod_of_fintype, histSort_ok]

private theorem moment_hull {u : Set (b.I → ℂ)} {a : WithBot ℝ}
    (bound : ∀ x ∈ u, P (b.tensor x) ≤ a) (x)
    (h : ∀ n, moment n x ∈ closure (convexHull ℝ (moment n '' u))) :
    P (b.tensor x) ≤ a := by
  apply le_of_binary_loss ((Nat.card b.I + 2) * Real.log 2 * P.slope b.support)
  intro k n e
  by_cases hz : k = 0
  · simp [hz] at e
    simp [hz,e]
  have B := P.closed_hull_read hist (b.on_support.pow n) (a := n • a) (by
    rintro _ ⟨y,hy,rfl⟩
    rw [moment_hist, P.pow]
    exact nsmul_le_nsmul_right (bound y hy) _) (h n)
  rw [moment_hist, P.pow, Nat.card_fun, Nat.card_fin, e] at B
  refine B.trans (add_le_add le_rfl (WithBot.coe_le_coe.mpr ?_))
  push_cast
  have h₂ : (2:ℝ) ≤ 2^k := by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.one_le_iff_ne_zero.mpr hz)
  have hb : 1 ≤ ((2:ℝ)^k)^(Nat.card b.I) := one_le_pow₀ (by linarith)
  have hi : ((2:ℝ)^k)^(Nat.card b.I) * 2 + 1 ≤ (2^k)^(Nat.card b.I+2) := by
    rw [pow_add]
    apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h₂ 2) (by positivity))
    linarith
  refine (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hi) (P.slope_pos _).le).trans_eq ?_
  rw [Real.log_pow, Real.log_pow]
  push_cast; ring

open Bornology
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [Nontrivial V]
variable [Fintype b.I]

/-- Boundary/maximum principle along a holomorphic family. -/
theorem frontier_bound {U : Set V} (hU : IsBounded U) {f : V → b.I → ℂ}
    (hf : DiffContOnCl ℂ f U) {a : WithBot ℝ}
    (bound : ∀ z ∈ frontier U, P (b.tensor (f z)) ≤ a)
    {z} (hz : z ∈ closure U) :
    P (b.tensor (f z)) ≤ a := by
  refine P.moment_hull (u := f '' frontier U) (by rintro _ ⟨_,h,rfl⟩; exact bound _ h) _ ?_
  classical
  intro n
  by_contra he
  obtain ⟨L,r,hL,hzL⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := ℂ)
    (convex_convexHull _ _).closure isClosed_closure he
  have dg : Differentiable ℂ (fun x => Complex.exp (L (moment n x))) := by
    unfold moment
    simp only [finprod_eq_prod_of_fintype]
    fun_prop
  have := Complex.norm_le_of_forall_mem_frontier_norm_le hU (dg.comp_diffContOnCl hf)
    (C := Real.exp r) ?_ hz
  · simp only [Function.comp_apply, Complex.norm_exp, Real.exp_le_exp] at this
    exact hzL.not_ge this
  · intro w hw
    simp only [Function.comp_apply, Complex.norm_exp, Real.exp_le_exp]
    exact (hL _ (subset_closure (subset_convexHull _ _ ⟨_,⟨_,hw,rfl⟩,rfl⟩))).le

section

variable {c z : ℂ} {r : ℝ} {f : ℂ → b.I → ℂ} {g : ℂ → ℂ}

theorem exists_sphere_le (hr : 0 < r) (hf : DiffContOnCl ℂ f (ball c r))
    (hz : z ∈ closedBall c r) :
    ∃ w ∈ sphere c r, P (b.tensor (f z)) ≤ P (b.tensor (f w)) := by
  rw [← closure_ball _ hr.ne'] at hz
  have hc : ContinuousOn (fun z => P (b.tensor (f z))) (sphere c r) :=
    (continuousOn_tensor continuousOn_const hf.continuousOn).mono
      (by rw [← frontier_ball c hr.ne']; exact frontier_subset_closure)
  obtain ⟨w,hw,h⟩ := (isCompact_sphere c r).exists_isMaxOn (NormedSpace.sphere_nonempty.mpr hr.le) hc
  exact ⟨w,hw,P.frontier_bound isBounded_ball hf
    (fun _ hq => h (by rwa [frontier_ball _ hr.ne'] at hq)) hz⟩

theorem disk (hr : 0 < r) (hf : DiffContOnCl ℂ f (ball c r))
    (hg : DiffContOnCl ℂ g (ball c r)) (hz : z ∈ closedBall c r) :
    ∃ w ∈ sphere c r,
      P (b.tensor (f z)) + ↑(-(g z).re) ≤ P (b.tensor (f w)) + ↑(-(g w).re) := by
  have d : Differentiable ℂ (fun x : ℂ => Complex.exp (-x / lam)) := by fun_prop
  obtain ⟨w,hw,h⟩ := P.exists_sphere_le hr ((d.comp_diffContOnCl hg).smul hf) hz
  simp only [Function.comp_apply, P.apply_tensor_smul, Complex.norm_exp, fee_exp,
    Complex.div_ofReal_re, Complex.neg_re, mul_div_cancel₀ _ P.pos.ne'] at h
  refine ⟨_,hw,?_⟩
  rwa [add_comm, add_comm (P (b.tensor (f w)))]

theorem real_disk (hr : 0 < r) (hf : DiffContOnCl ℂ f (ball c r))
    (hg : DiffContOnCl ℂ g (ball c r)) (hz : z ∈ closedBall c r) (hn : f z ≠ 0) :
    ∃ w ∈ sphere c r, f w ≠ 0 ∧
      P.real (b.tensor (f z)) - (g z).re ≤ P.real (b.tensor (f w)) - (g w).re := by
  obtain ⟨w,hw,h⟩ := P.disk hr hf hg hz
  rw [← P.coe_real (t := b.tensor (f z)) hn, ← WithBot.coe_add] at h
  have he := WithBot.add_ne_bot.mp (ne_bot_of_le_ne_bot WithBot.coe_ne_bot h)
  have hn' := (P.ne_bot_iff _).mp he.1
  rw [← P.coe_real hn', ← WithBot.coe_add, WithBot.coe_le_coe] at h
  exact ⟨_,hw,hn',by simpa only [sub_eq_add_neg] using h⟩

end

end BSD.Ad.Price
namespace BSD.Ad

open Filter Topology

theorem convexOn_of_disk {f : ℝ → ℝ} (hf : Continuous f)
    (test : ∀ (x r : ℝ), 0 < r → ∀ (g : ℂ → ℂ), Differentiable ℂ g →
      ∃ z ∈ sphere (x : ℂ) r, f x - (g x).re ≤ f z.re - (g z).re) :
    ConvexOn ℝ Set.univ f := by
  refine convexOn_iff_slope_mono_adjacent.mpr ⟨convex_univ,?_⟩
  intro a b c _ _ hab hbc
  by_contra! h
  obtain ⟨m,hc,ha⟩ := exists_between h
  rw [lt_div_iff₀ (sub_pos.mpr hab)] at ha
  rw [div_lt_iff₀ (sub_pos.mpr hbc)] at hc
  let F (e t : ℝ) := f t - m*t + 2*e*t^2
  have hF t : Tendsto (fun e => F e t) (𝓝[>] 0) (𝓝 (F 0 t)) :=
    (show Continuous (fun e => F e t) from by unfold F; fun_prop).continuousWithinAt
  obtain ⟨e,he,hea,hec⟩ := (eventually_mem_nhdsWithin.and
    (((hF a).eventually_lt (hF b) (by unfold F; linarith)).and
      ((hF c).eventually_lt (hF b) (by unfold F; linarith)))).exists
  change 0 < e at he
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (hab.trans hbc).le)
    (show Continuous (F e) from by unfold F; fun_prop).continuousOn
  have hb := hm (show b ∈ Set.Icc a c from ⟨hab.le,hbc.le⟩)
  have hi : Set.Icc a c ∈ 𝓝 (x : ℂ).re := Icc_mem_nhds
    (hx.1.lt_of_ne (ne_of_apply_ne _ (hea.trans_le hb).ne))
    (hx.2.lt_of_ne (ne_of_apply_ne _ (hec.trans_le hb).ne'))
  obtain ⟨r,hr,hsub⟩ := nhds_basis_closedBall.mem_iff.mp (Complex.continuous_re.continuousAt hi)
  let g (z : ℂ) := m*z - 2*e*z^2 + e*(z-x)^2
  have eg (z : ℂ) : f z.re - (g z).re = F e z.re - e * dist z (x : ℂ) ^ 2 := by
    rw [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply]
    simp [g,pow_two,F]
    ring
  obtain ⟨z,hz,h⟩ := test x r hr g (by unfold g; fun_prop)
  have hxg : f x - (g x).re = F e x := by simpa using eg x
  rw [hxg, eg, mem_sphere.mp hz] at h
  exact h.not_gt ((sub_lt_self _ (show 0 < e*r^2 by positivity)).trans_le
    (hm (hsub (sphere_subset_closedBall hz))))

namespace Price
variable [PseudoMetricSpace E] (P : Price E lam)

theorem mul_weight_le {w : b.I → ℂ} (hw : b.fmt.Sep w) (hn : ∀ i, ‖w i‖ ≤ 1) (x) :
    P (b.tensor (w * x)) ≤ P (b.tensor x) := by
  let k := (Ker.id b ℂ).preWeight hw
  suffices h : k.matrix.opNorm ≤ 1 by simpa [k] using P.act_le k h x
  let := Fintype.ofFinite b.I
  rw [k.opNorm_le_iff zero_le_one]
  intro y
  rw [one_mul, ← sq_le_sq₀ (l2_nonneg _) (l2_nonneg _), l2_sq, l2_sq]
  refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ _
  simpa [k] using mul_le_of_le_one_left (norm_nonneg (y i)) (hn i)

theorem exp_weight_le {u v : b.I → ℂ} (h : b.fmt.ASep (fun i => u i - v i))
    (he : ∀ i, (u i).re ≤ (v i).re) (x : b.I → ℂ) :
    P (b.tensor (fun i => Complex.exp (u i) * x i)) ≤
    P (b.tensor (fun i => Complex.exp (v i) * x i)) := by
  let w := fun i => Complex.exp (u i - v i)
  rw [show (fun i => Complex.exp (u i) * x i) =
      w * (fun i => Complex.exp (v i) * x i) by
    funext; simp [w, ← mul_assoc, ← Complex.exp_add]]
  apply P.mul_weight_le
  · intro s i j
    dsimp only [w]; rw [← Complex.exp_add, ← Complex.exp_add]
    exact congrArg _ (h s i j)
  · simpa [w,Complex.norm_exp] using he

/-- Convexity along any separable score. -/
theorem convex_score {v : b.I → ℝ} (hv : b.fmt.ASep v) (x : b.I → ℂ) :
    ConvexOn ℝ Set.univ (fun t : ℝ => P.real (b.tensor
      (fun i => (Real.exp (t*v i) : ℂ) * x i))) := by
  let := Fintype.ofFinite b.I
  by_cases hx : x = 0
  · subst x
    simp only [Pi.zero_apply, mul_zero]
    exact convexOn_const _ convex_univ
  let f (z : ℂ) (i) := Complex.exp (z*v i) * x i
  have hd : Differentiable ℂ f := by unfold f; fun_prop
  have hn z : f z ≠ 0 := by
    simpa [funext_iff, f] using hx
  have sep (z y : ℂ) : b.fmt.ASep (fun i => z*v i - y*v i) := by
    simp only [← sub_mul]
    intro s i j
    rw [← mul_add, ← Complex.ofReal_add, hv, Complex.ofReal_add, mul_add]
  have he z : P.real (b.tensor (f z)) = P.real (b.tensor (f z.re)) := by
    unfold real; congr 1
    exact le_antisymm (P.exp_weight_le (sep z z.re) (by simp) x)
      (P.exp_weight_le (sep z.re z) (by simp) x)
  push_cast
  refine convexOn_of_disk (f := fun t => P.real (b.tensor (f t))) ?_ ?_
  · exact continuous_real_tensor continuous_const (hd.continuous.comp Complex.continuous_ofReal)
      (fun _ => hn _)
  · intro y r hr g dg
    obtain ⟨z,hz,-,h⟩ := P.real_disk (c := ↑y) hr hd.diffContOnCl dg.diffContOnCl
      (mem_closedBall_self hr.le) (hn _)
    rw [he z] at h
    exact ⟨z,hz,h⟩

end Price
end BSD.Ad

namespace BSD.Ad.Price

variable [PseudoMetricSpace E] (P : Price E lam)

theorem convex_segment_score {u v : b.I → ℝ} (h : b.fmt.ASep (v-u)) (x : b.I → ℂ) :
    ConvexOn ℝ Set.univ (fun t : ℝ => P.real (b.tensor
      (fun i => (Real.exp ((1-t)*u i + t*v i) : ℂ) * x i))) := by
  have e (t : ℝ) i : (Real.exp ((1-t)*u i + t*v i) : ℂ) * x i =
      (Real.exp (t*(v-u) i) : ℂ) * (↑(Real.exp (u i)) * x i) := by
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, Pi.sub_apply]
    ring_nf
  simp_rw [e]
  exact P.convex_score h _

/-- Scores are monotone even for the order on support. -/
theorem score_le {u v : b.I → ℝ} (h : b.fmt.ASep (u-v)) {x : b.I → ℂ}
    (he : ∀ i, x i ≠ 0 → u i ≤ v i) :
    P.real (b.tensor (fun i => (Real.exp (u i) : ℂ) * x i)) ≤
    P.real (b.tensor (fun i => (Real.exp (v i) : ℂ) * x i)) := by
  by_cases hx : x = 0
  · simp [hx]
  let y (t : ℝ) i := (Real.exp ((1-t)*v i + t*u i) : ℂ) * x i
  let f t := P.real (b.tensor (y t))
  have hf : ConvexOn ℝ Set.univ f := P.convex_segment_score h x
  suffices f 1 ≤ f 0 by simpa [f,y]
  obtain ⟨C,hC⟩ := uniformBox lam b
  let D := lam * Real.log (l2 (y 0)) + C
  have hb (t) (ht : 0 ≤ t) : f t ≤ D := by
    have nz : y t ≠ 0 := by simpa [funext_iff, y] using hx
    unfold f D
    rw [← WithBot.coe_le_coe, P.coe_real (t := b.tensor (y t)) nz, WithBot.coe_add]
    refine (hC P _).trans (add_le_add ((fee_mono P.pos.le ?_).trans (fee_le_log ..)) le_rfl)
    refine l2_mono fun i => ?_
    by_cases hi : x i = 0
    · simp [y,hi]
    simp only [y,norm_mul,Complex.norm_real,Real.norm_eq_abs,Real.abs_exp]
    apply mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
    linarith [mul_le_mul_of_nonneg_left (he i hi) ht]
  by_contra! hc
  obtain ⟨t,ht,hg⟩ := exists_gt (max (1:ℝ) (1 + (D-f 1)/(f 1-f 0))) |>.imp (fun _ => max_lt_iff.mp)
  rw [add_comm, ← lt_sub_iff_add_lt, div_lt_iff₀ (sub_pos.mpr hc)] at hg
  have hs := hf.slope_mono_adjacent trivial trivial zero_lt_one ht
  rw [sub_zero, div_one, le_div_iff₀ (sub_pos.mpr ht)] at hs
  linarith [hb t (zero_le_one.trans ht.le)]

theorem interpolate_score {u v w : b.I → ℝ}
    (hu : b.fmt.ASep u) (hv : b.fmt.ASep v) (hw : b.fmt.ASep w)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (e : s+t = 1)
    {x : b.I → ℂ} (h : ∀ i, x i ≠ 0 → w i ≤ s*u i + t*v i) :
    P.real (b.tensor (fun i => (Real.exp (w i) : ℂ) * x i)) ≤
      s * P.real (b.tensor (fun i => (Real.exp (u i) : ℂ) * x i)) +
      t * P.real (b.tensor (fun i => (Real.exp (v i) : ℂ) * x i)) := by
  refine (P.score_le (v := fun i => s*u i + t*v i) ?_ h).trans ?_
  · intro S i j
    simp only [Pi.sub_apply]
    linear_combination hw S i j - s * hu S i j - t * hv S i j
  · have hvu : b.fmt.ASep (v-u) := by
      intro S i j
      simp only [Pi.sub_apply]; linear_combination hv S i j - hu S i j
    have := (P.convex_segment_score hvu x).2 (Set.mem_univ 0) (Set.mem_univ 1) hs ht e
    simpa [smul_eq_mul,show 1-t=s by linarith] using this

end BSD.Ad.Price

end OAI.NumberTheory.BirchSwinnertonDyer
