module

public import Mathlib.Analysis.Matrix.Normed
public import OAI.NumberTheory.BirchSwinnertonDyer.Project
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Tactic.Linarith

/-!
# Smoothing orbits without Haar measure

For a finite-dimensional real linear group (not necessarily closed)
acting isometrically on a complete
CAT(0) space, smooth a point with locally bounded orbit map to one
with locally Lipschitz orbit map.

We minimize maximal squared distance to a small part of the orbit, penalized
by a large multiple of squared norm there. To get Lipschitz rather than
half-Hölder, test against midpoint of opposite translates of the minimizer,
taking advantage of second differences.

For Ad F.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set _root_.Filter Filter Topology

namespace BSD.CAT

variable {X : Type*} [MetricSpace X] [CAT0 X] [CompleteSpace X]

/-- Simultaneous squared distance minimization, with offsets. -/
lemma offset_center {ι : Type*} [Nonempty ι] (p : ι → X) (w : ι → ℝ)
    (h : ∃ (x : X) (b : ℝ), ∀ i, dist (p i) x ^ 2 ≤ b + w i) :
    ∃ z ∈ mixHull (range p), ∃ b : ℝ,
      (∀ i, dist (p i) z ^ 2 ≤ b + w i) ∧
      ∀ (x : X) (c : ℝ), (∀ i, dist (p i) x ^ 2 ≤ c + w i) → b + dist z x ^ 2 ≤ c := by
  let J := {t : X × ℝ // ∀ i, dist (p i) t.1 ^ 2 ≤ t.2 + w i}
  have : Nonempty J := by obtain ⟨x,b,h⟩ := h; exact ⟨⟨(x,b),h⟩⟩
  let g (j : J) := j.val.1
  let f (j : J) := j.val.2
  have hj (j : J) i : dist (p i) (g j) ^ 2 ≤ f j + w i := j.property i
  have hb : BddBelow (range f) := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    refine ⟨-w i, ?_⟩
    rintro _ ⟨j,rfl⟩
    linarith [hj j i, sq_nonneg (dist (p i) (g j))]
  have step (j k : J) t (ht : t ∈ Icc (0:ℝ) 1) :
      ∃ m, f m ≤ (1-t)*f j + t*f k - t*(1-t)*dist (g j) (g k) ^ 2 := by
    refine ⟨⟨(mix t (g j) (g k), _), ?_⟩, le_rfl⟩
    intro i
    dsimp only
    refine (dist_mix_sq_le ht (p i) (g j) (g k)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left (hj j i) (in_flip ht).1,
      mul_le_mul_of_nonneg_left (hj k i) ht.1]
  obtain ⟨z, ⟨u,hz,hf⟩, hv⟩ := exists_center g f hb step
  let b := ⨅ j, f j
  have cover (i) : dist (p i) z ^ 2 ≤ b + w i :=
    le_of_tendsto_of_tendsto' ((tendsto_const_nhds.dist hz).pow 2)
      (hf.add_const (w i)) (fun n => hj (u n) i)
  have variance (x : X) (c : ℝ) (hc : ∀ i, dist (p i) x ^ 2 ≤ c + w i) :
      b + dist z x ^ 2 ≤ c := hv ⟨(x,c),hc⟩
  refine ⟨z, ?_, b, cover, variance⟩
  let s := mixHull (range p)
  have hs : Region s := ⟨closed_mixHull _, mixClosed_mixHull _,
    (range_nonempty p).mono (subset_mixHull _)⟩
  have a : b + dist z (project s z) ^ 2 ≤ b := variance _ _ fun i => by
    refine le_trans ?_ (cover i)
    have hi : p i ∈ s := subset_mixHull _ (mem_range_self _)
    exact pow_le_pow_left₀ dist_nonneg ((Nearest.self hi).short (hs.nearest_project z)) _
  have e : z = project s z :=
    dist_eq_zero.mp <| sq_eq_zero_iff.mp <| by linarith [sq_nonneg (dist z (project s z))]
  rw [e]
  exact hs.project_mem z

variable {G : Type*} [Group G]
variable {E : Type*} [NormedAddCommGroup E] {v : G → E} {C : ℝ}

/-- Vector coordinate centered at 1 and controlled left difference. Typical
example is image in a matrix representation minus the identity. -/
structure AffineControl (v : G → E) (C : ℝ) : Prop where
  nn : 0 ≤ C
  one : v 1 = 0
  bound (h g k : G) :
    ‖v (h*g) - v g - (v (h*k) - v k)‖ ≤ C * ‖v h‖ * ‖v g - v k‖

namespace AffineControl

variable (h : AffineControl v C)
include h

lemma upper (a g k : G) : ‖v (a*g) - v (a*k)‖ ≤ (1 + C * ‖v a‖) * ‖v g - v k‖ := by
  have e : v (a*g) - v g - (v (a*k) - v k) = v (a*g) - v (a*k) - (v g - v k) := by abel
  have H := h.bound a g k
  rw [e] at H
  linarith [norm_sub_norm_le (v (a*g) - v (a*k)) (v g - v k)]

lemma lower {a : G} (ha : C * ‖v a‖ ≤ 1/2) (g k : G) :
    ‖v g - v k‖ ≤ 2 * ‖v (a*g) - v (a*k)‖ := by
  have e : v (a*g) - v g - (v (a*k) - v k) = v (a*g) - v (a*k) - (v g - v k) := by abel
  have H := h.bound a g k
  rw [e, norm_sub_rev] at H
  linarith [norm_sub_norm_le (v g - v k) (v (a*g) - v (a*k)),
    mul_le_mul_of_nonneg_right ha (norm_nonneg (v g - v k))]

lemma move {g : G} (hg : C * ‖v g‖ ≤ 1) (a : G) :
    ‖v (a*g) - v g‖ ≤ 2 * ‖v a‖ := by
  have H := h.bound a g 1
  rw [h.one, mul_one, sub_zero, sub_zero] at H
  linarith [norm_sub_norm_le (v (a*g) - v g) (v a),
    mul_le_mul_of_nonneg_right hg (norm_nonneg (v a))]

lemma move_inv {a g : G} (hg : C * ‖v g‖ ≤ 1) (ha : C * ‖v a‖ ≤ 1/2) :
    ‖v (a⁻¹*g) - v g‖ ≤ 4 * ‖v a‖ := by
  have H := h.lower ha (a⁻¹*g) g
  rw [mul_inv_cancel_left, norm_sub_rev (v g)] at H
  linarith [h.move hg a]

private lemma second [InnerProductSpace ℝ E] {a g : G}
    (hg : C * ‖v g‖ ≤ 1) (ha : C * ‖v a‖ ≤ 1/2) :
    ‖v (a*g)‖^2 + ‖v (a⁻¹*g)‖^2 ≤ 2 * ‖v g‖^2 + 28 * ‖v a‖^2 := by
  let p := v (a*g) - v g
  let q := v (a⁻¹*g) - v g
  have hp : ‖p‖ ≤ 2 * ‖v a‖ := h.move hg _
  have hq : ‖q‖ ≤ 4 * ‖v a‖ := h.move_inv hg ha
  have hpq : ‖p + q‖ ≤ C * ‖v a‖ * (4 * ‖v a‖) := by
    have H := h.bound a g (a⁻¹*g)
    rw [mul_inv_cancel_left, sub_sub_eq_add_sub, norm_sub_rev (v g)] at H
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hq (mul_nonneg h.nn (norm_nonneg _)))
    simpa [p,q, add_sub_assoc] using H
  rw [show v (a*g) = p + v g by simp [p], show v (a⁻¹*g) = q + v g by simp [q],
    norm_add_sq_real, norm_add_sq_real]
  have i := (real_inner_le_norm (p+q) (v g)).trans
    (mul_le_mul_of_nonneg_right hpq (norm_nonneg _))
  rw [inner_add_left] at i
  linarith only [i, mul_le_mul_of_nonneg_right hg (sq_nonneg ‖v a‖),
    pow_le_pow_left₀ (norm_nonneg _) hp 2, pow_le_pow_left₀ (norm_nonneg _) hq 2]

variable {A : G → X → X}
variable (haction : ∀ g k x y, dist (A g x) (A k y) = dist (A (k⁻¹ * g) x) y)
include haction

omit [CompleteSpace X] in
private lemma lip_estimate [InnerProductSpace ℝ E]
    {x z : X} {r b L : ℝ} (hr : 0 < r) (hr' : C * r ≤ 1) (hL : 0 ≤ L)
    (cover : ∀ g, ‖v g‖ ≤ 2*r → dist (A g x) z ^ 2 ≤ b + L^2 * ‖v g‖^2)
    (var : ∀ y c, (∀ g, ‖v g‖ ≤ r → dist (A g x) y ^ 2 ≤ c + L^2 * ‖v g‖^2) →
      b + dist z y ^ 2 ≤ c)
    {a : G} (ha : ‖v a‖ ≤ r/4) :
    dist z (A a z) ≤ 6 * L * ‖v a‖ := by
  have ha' : C * ‖v a‖ ≤ 1/2 := by linarith [mul_le_mul_of_nonneg_left ha h.nn]
  let m := mix (1/2) (A a z) (A (a⁻¹) z)
  let c := b + 14 * L^2 * ‖v a‖^2 - dist (A a z) (A (a⁻¹) z) ^ 2 / 4
  have vm : b + dist z m ^ 2 ≤ c := by
    apply var
    intro g hg
    have hg' : C * ‖v g‖ ≤ 1 := (mul_le_mul_of_nonneg_left hg h.nn).trans hr'
    have h1 := cover (a*g) (by linarith [h.move hg' a, norm_sub_norm_le (v (a*g)) (v g)])
    have h2 := cover (a⁻¹*g) (by
      linarith [h.move_inv hg' ha', norm_sub_norm_le (v (a⁻¹*g)) (v g)])
    refine (dist_mix_sq_le in_half (A g x) (A a z) (A (a⁻¹) z)).trans ?_
    rw [haction, haction g, inv_inv]
    dsimp [c]
    linarith only [h1, h2, mul_le_mul_of_nonneg_left (h.second hg' ha') (sq_nonneg L)]
  have ht := dist_triangle (A a z) m z
  rw [dist_comm _ z, dist_comm m z, dist_mix_left in_half] at ht
  refine ht.trans (le_of_sq_le_sq ?_ (by positivity))
  dsimp [c] at vm
  linarith only [vm, sq_nonneg (dist z m - dist (A a z) (A (a⁻¹) z) / 2),
    sq_nonneg (L * ‖v a‖)]

private lemma smooth_inner [InnerProductSpace ℝ E]
    {x : X} {ε δ : ℝ} (hd : 0 < δ)
    (hx : ∀ g, ‖v g‖ ≤ δ → dist (A g x) x ≤ ε) :
    ∃ z ∈ mixHull ((fun g => A g x) '' {g | ‖v g‖ ≤ δ}), dist z x ≤ ε ∧
      ∃ r > 0, ∃ K ≥ 0, ∀ g, ‖v g‖ ≤ r → dist z (A g z) ≤ K * ‖v g‖ := by
  have hC := h.nn
  let r := min (δ/2) (1/(C+1))
  have hr : 0 < r := by unfold r; positivity
  have hr' : C * r ≤ 1 := by
    have hh := (le_div_iff₀ (by positivity : 0 < C+1)).mp (min_le_right (δ/2) (1/(C+1)))
    linarith
  have hd' : 2*r ≤ δ := by linarith [show r ≤ δ/2 from min_le_left ..]
  have ho : ‖v 1‖ ≤ r := by simpa [h.one] using hr.le
  have he : 0 ≤ ε := dist_nonneg.trans (hx 1 (by linarith))
  let L := 2*ε/r
  have hL : 0 ≤ L := by unfold L; positivity
  have hLe : L*r = 2*ε := div_mul_cancel₀ _ hr.ne'
  let J := {g // ‖v g‖ ≤ r}
  have : Nonempty J := ⟨⟨1,ho⟩⟩
  have hj (j : J) : ‖v j.val‖ ≤ δ := j.property.trans (by linarith)
  obtain ⟨z,hz,b,cover,var⟩ := offset_center (fun j : J => A j.val x)
    (fun j => L^2 * ‖v j.val‖^2)
    ⟨x, ε^2, fun j => (pow_le_pow_left₀ dist_nonneg (hx _ (hj j)) _).trans
      (le_add_of_nonneg_right (by positivity))⟩
  have hb : 0 ≤ b := by
    have H := cover ⟨1,ho⟩
    simp only [h.one, norm_zero] at H
    linarith [sq_nonneg (dist (A 1 x) z)]
  have hz' : z ∈ mixHull ((fun g => A g x) '' {g | ‖v g‖ ≤ δ}) := by
    refine mixHull_mono ?_ hz
    rintro _ ⟨j,rfl⟩
    exact ⟨_, hj j, rfl⟩
  have hz'' : z ∈ Metric.closedBall x ε := by
    refine mixHull_min Metric.isClosed_closedBall (.closedBall ..) ?_ hz'
    rintro _ ⟨g,hg,rfl⟩
    exact hx g hg
  refine ⟨z,hz',hz'',r/4,by positivity,6*L,by positivity, fun a ha => ?_⟩
  refine h.lip_estimate haction (x := x) hr hr' hL ?_
    (fun y c h' => var y c (fun j => h' _ j.property)) ha
  intro g hg
  by_cases hg' : ‖v g‖ ≤ r
  · exact cover ⟨g,hg'⟩
  have hxz : dist x z ≤ ε := dist_comm x z ▸ hz''
  refine le_trans ?_ (le_add_of_nonneg_left hb)
  rw [← mul_pow]
  apply pow_le_pow_left₀ dist_nonneg
  linarith only [hLe, hxz, hx _ (hg.trans hd'), dist_triangle (A g x) x z,
    mul_le_mul_of_nonneg_left (not_le.mp hg').le hL]

variable [NormedSpace ℝ E]

private lemma smooth_via {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (T : E ≃L[ℝ] Y)
    {x : X} {ε δ : ℝ} (hd : 0 < δ)
    (hx : ∀ g, ‖v g‖ ≤ δ → dist (A g x) x ≤ ε) :
    ∃ z ∈ mixHull ((fun g => A g x) '' {g | ‖v g‖ ≤ δ}), dist z x ≤ ε ∧
      ∃ r > 0, ∃ K ≥ 0, ∀ g, ‖v g‖ ≤ r → dist z (A g z) ≤ K * ‖v g‖ := by
  let D := 1 + ‖T.toContinuousLinearMap‖
  let B := 1 + ‖T.symm.toContinuousLinearMap‖
  have hD : 0 < D := by unfold D; positivity
  have hB : 0 < B := by unfold B; positivity
  have hi (y : E) : ‖T y‖ ≤ D * ‖y‖ :=
    (T.toContinuousLinearMap.le_opNorm y).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _))
  have lo (y : E) : ‖y‖ ≤ B * ‖T y‖ := by
    nth_rw 1 [← T.symm_apply_apply y]
    exact (T.symm.toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _))
  have hC := h.nn
  have ht : AffineControl (fun g => T (v g)) (D*C*B^2) := by
    refine ⟨by positivity, by simp [h.one], ?_⟩
    intro a g k
    simp only [← map_sub]
    refine (hi _).trans ?_
    calc
      _ ≤ D * (C * ‖v a‖ * ‖v g - v k‖) :=
        mul_le_mul_of_nonneg_left (h.bound ..) hD.le
      _ ≤ D * (C * (B * ‖T (v a)‖) * (B * ‖T (v g - v k)‖)) := by
        gcongr <;> apply lo
      _ = _ := by ring
  have hv (g) (hg : ‖T (v g)‖ ≤ δ/B) : ‖v g‖ ≤ δ :=
    (lo _).trans (by linarith [(le_div_iff₀ hB).mp hg])
  obtain ⟨z,hz,hzx,r,hr,K,hK,hzK⟩ := ht.smooth_inner haction (div_pos hd hB)
    (fun g hg => hx _ (hv g hg))
  refine ⟨z, mixHull_mono (image_mono (fun g => hv g)) hz, hzx,
    r/D, div_pos hr hD, K*D, by positivity, ?_⟩
  intro g hg
  refine (hzK g ((hi _).trans (by linarith [(le_div_iff₀ hD).mp hg]))).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hi _) hK

lemma smooth [FiniteDimensional ℝ E]
    {x : X} {ε δ : ℝ} (hd : 0 < δ)
    (hx : ∀ g, ‖v g‖ ≤ δ → dist (A g x) x ≤ ε) :
    ∃ z ∈ mixHull ((fun g => A g x) '' {g | ‖v g‖ ≤ δ}), dist z x ≤ ε ∧
      ∃ r > 0, ∃ K ≥ 0, ∀ g, ‖v g‖ ≤ r → dist z (A g z) ≤ K * ‖v g‖ :=
  h.smooth_via haction toEuclidean hd hx

omit h haction

lemma normedRing {R : Type*} [NormedRing R] (ρ : G → R) (h1 : ρ 1 = 1)
    (hm : ∀ a b, ρ (a*b) = ρ a * ρ b) :
    AffineControl (fun a => ρ a - 1) 1 := by
  refine ⟨zero_le_one, by simp [h1], ?_⟩
  intro a g k
  simpa [hm, mul_sub, sub_mul] using norm_mul_le (ρ a - 1) (ρ g - ρ k)

open scoped Matrix.Norms.Elementwise in
lemma matrices {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    (ρ : G → ι → Matrix n n ℂ) (h1 : ρ 1 = 1)
    (hm : ∀ a b, ρ (a*b) = ρ a * ρ b) :
    AffineControl (fun a => ρ a - 1) (Fintype.card n) := by
  have mul (p q : ι → Matrix n n ℂ) : ‖p*q‖ ≤ Fintype.card n * ‖p‖ * ‖q‖ := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    rw [Matrix.norm_le_iff (by positivity)]
    intro x y
    rw [Pi.mul_apply, Matrix.mul_apply]
    refine le_trans (norm_sum_le_of_le _ (n := fun _ => ‖p‖ * ‖q‖) ?_) (by simp [mul_assoc])
    intro j _
    rw [norm_mul]
    exact mul_le_mul ((Matrix.norm_entry_le_entrywise_sup_norm _).trans (norm_le_pi_norm p i))
      ((Matrix.norm_entry_le_entrywise_sup_norm _).trans (norm_le_pi_norm q i))
      (norm_nonneg _) (norm_nonneg _)
  refine ⟨by positivity, by simp [h1], ?_⟩
  intro a g k
  simpa [hm, mul_sub, sub_mul] using mul (ρ a - 1) (ρ g - ρ k)

end AffineControl
end BSD.CAT

end OAI.NumberTheory.BirchSwinnertonDyer
