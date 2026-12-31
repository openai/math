module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormBounds
import Mathlib.Analysis.Calculus.MeanValue
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances

/-!
# Stability of smooth iterations, including triangular systems

We give here a general lemma for the long chains of returns needed
in ADS.

`Flight` models transitions `F i j` written in moving coordinates with
an exact trajectory at the origin. If short-step maps have bounded
jets, while the linearizations of all the transitions (at zero)
satisfy polynomial bounds, we propagate jets of input perturbations
up to **polynomial** losses. In particular we get high derivatives of
the flow at a polynomially reduced scale (independent of how high
once the large parameter dominates order charges).

* `Flight.stable` is the stability lemma. We telescope jet errors
  against the linear evolutions.
* `Flight.of_triangle`: in case of a triangular differential, we give
  linear control in terms of that of the diagonal blocks (and
  short steps).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Optic

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter
open scoped ContDiff Topology FastInstances FastInstances.Normed

variable {E G P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-! ## Quadratic error at a small jet -/

section

variable {f : E → G} {k : ℕ} {r B : ℝ}

lemma iterated_rescale {x : E} (hf : ContDiffAt ℝ k f (r • x)) :
    iteratedFDeriv ℝ k (fun z => f (r • z)) x =
      r ^ k • iteratedFDeriv ℝ k f (r • x) := by
  refine (iteratedFDeriv_comp_clm (r • ContinuousLinearMap.id ℝ E) hf).trans ?_
  refine ContinuousMultilinearMap.ext fun v => ?_
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using!
    (iteratedFDeriv ℝ k f (r • x)).map_smul_univ (fun _ => r) v

private lemma clm_zero (L : E →L[ℝ] G) (x : E) (n : ℕ) :
    iteratedFDeriv ℝ (n + 2) L x = 0 := by
  rw [← norm_eq_zero, ← norm_iteratedFDeriv_fderiv, funext (fun z => L.fderiv (x := z)),
    iteratedFDeriv_const_of_ne (Nat.succ_ne_zero _), Pi.zero_apply, norm_zero]

/-- A convenient Taylor bound using jets through order two. -/
lemma quadratic_bound {s : Set E} {x y : E} (hs : Convex ℝ s)
    (h : ∀ z ∈ s, ContDiffAt ℝ 2 f z ∧ jnorm 2 f z ≤ B)
    (hx : x ∈ s) (hy : y ∈ s) :
    ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ B * ‖y - x‖ ∧
    ‖f y - f x - fderiv ℝ f x (y - x)‖ ≤ B * ‖y - x‖ ^ 2 := by
  have hb := (jnorm_nonneg ..).trans (h x hx).2
  have est {z} (hz : z ∈ s) : ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ B * ‖z - x‖ := by
    refine hs.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun a ha =>
      ((h a ha).1.fderiv_right (show (1:ℕ∞ω) + 1 ≤ 2 from le_rfl)).differentiableAt one_ne_zero)
      (fun a ha => ?_) hx hz
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact (iteratedFDeriv_le_jnorm le_rfl).trans (h a ha).2
  refine ⟨est hy, ?_⟩
  rw [sq, ← mul_assoc]
  exact (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le'
    (fun a ha => (h a (hs.segment_subset hx hy ha)).1.differentiableAt (by simp))
    (fun a ha => (est (hs.segment_subset hx hy ha)).trans
      (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment ha) hb))
    (left_mem_segment ..) (right_mem_segment ..)

private lemma rescale_error {x : E} (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hz : f 0 = 0)
    (h : ∀ y, ‖y‖ ≤ r → ContDiffAt ℝ ∞ f y ∧ jnorm (k + 2) f y ≤ B)
    (hx : ‖r • x‖ ≤ r) :
    jnorm k (fun y => f (r • y) - fderiv ℝ f 0 (r • y)) x ≤ B * r ^ 2 := by
  have hb := (jnorm_nonneg ..).trans (h _ hx).2
  obtain ⟨hd, hv⟩ := quadratic_bound (convex_closedBall (0 : E) r)
    (f := f) (B := B) (fun z hz => by
      obtain ⟨hs, h'⟩ := h z (mem_closedBall_zero_iff.mp hz)
      exact ⟨hs.of_le (WithTop.coe_le_coe.mpr le_top), (jnorm_mono (Nat.le_add_left ..)).trans h'⟩)
    (Metric.mem_closedBall_self hr) (mem_closedBall_zero_iff.mpr hx)
  rw [hz, sub_zero, sub_zero] at hv
  rw [sub_zero] at hd
  refine jnorm_le_iff.mpr fun i hi => ?_
  have hs : ContDiffAt ℝ i f (r • x) := (h _ hx).1.of_le (WithTop.coe_le_coe.mpr le_top)
  let L := fderiv ℝ f 0
  change ‖iteratedFDeriv ℝ i (fun y => (f - ⇑L) (r • y)) x‖ ≤ _
  rw [iterated_rescale (f := f - ⇑L) (hs.sub L.contDiff.contDiffAt), norm_smul,
    Real.norm_of_nonneg (pow_nonneg hr _), mul_comm B]
  match i with
  | 0 =>
    rw [pow_zero, one_mul, norm_iteratedFDeriv_zero, mul_comm _ B]
    exact hv.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx _) hb)
  | 1 =>
    rw [pow_one, norm_iteratedFDeriv_one, fderiv_sub (hs.differentiableAt (by simp))
      L.differentiableAt, L.fderiv, sq, mul_assoc, mul_comm r B]
    exact mul_le_mul_of_nonneg_left (hd.trans (mul_le_mul_of_nonneg_left hx hb)) hr
  | j + 2 =>
    rw [iteratedFDeriv_sub_apply hs L.contDiff.contDiffAt, clm_zero, sub_zero]
    exact mul_le_mul (pow_le_pow_of_le_one hr hr1 (Nat.le_add_left ..))
      ((iteratedFDeriv_le_jnorm (hi.trans (Nat.le_add_right ..))).trans (h _ hx).2)
      (norm_nonneg _) (sq_nonneg _)

lemma jnorm_quadratic_error {u : P → E} {x : P}
    (hr : 0 < r) (hr1 : r ≤ 1)
    (hz : f 0 = 0)
    (h : ∀ y, ‖y‖ ≤ r → ContDiffAt ℝ ∞ f y ∧ jnorm (k + 2) f y ≤ B)
    (hu : ContDiffAt ℝ k u x) (hu' : jnorm k u x ≤ r) :
    jnorm k (fun y => f (u y) - fderiv ℝ f 0 (u y)) x ≤ k.factorial * (B * r ^ 2) := by
  let v (y) := r⁻¹ • u y
  have e (y) : r • v y = u y := smul_inv_smul₀ hr.ne' _
  have hx : ‖r • v x‖ ≤ r := (e x).symm ▸ ((norm_le_jnorm ..).trans hu')
  have hf : ContDiffAt ℝ k (fun y => f (r • y) - fderiv ℝ f 0 (r • y)) (v x) :=
    (((h _ hx).1.of_le (WithTop.coe_le_coe.mpr le_top)).sub
      (fderiv ℝ f 0).contDiff.contDiffAt).comp _ (contDiffAt_const.smul contDiffAt_id)
  have hv : jnorm k v x ≤ 1 := by
    change jnorm k (r⁻¹ • u) x ≤ _
    rw [jnorm_const_smul _ hu, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    exact (inv_mul_le_one₀ hr).mpr hu'
  have b := jnorm_comp (f := v) hf (contDiffAt_const.smul hu)
  rw [max_eq_left hv, one_pow, mul_one] at b
  simpa only [Function.comp_def, e] using b.trans <|
    mul_le_mul_of_nonneg_left (rescale_error hr.le hr1 hz h hx) (Nat.cast_nonneg _)

end

/-! ## Iteration -/

/-- Smooth steps and transitions around an exact orbit.
Coordinates can move from section to section; in each,
the orbit is at zero. Only `F i j` with `i < j` are used. -/
structure Flight (k n : ℕ) (B : ℝ) (F : ℕ → ℕ → E → E) : Prop where
  big : 2 ≤ B
  length : ↑n ≤ B
  order : ↑k.factorial ≤ B
  zero {i j : ℕ} : i < j → j ≤ n → F i j 0 = 0
  compose {i j l : ℕ} : i < j → j < l → l ≤ n →
    ∀ x, ‖x‖ < B⁻¹ → F j l (F i j x) = F i l x
  diff {i j : ℕ} : i < j → j ≤ n → DifferentiableAt ℝ (F i j) 0
  step {i : ℕ} : i < n → ∀ x, ‖x‖ < B⁻¹ →
    ContDiffAt ℝ ∞ (F i (i + 1)) x ∧ jnorm (k + 2) (F i (i + 1)) x ≤ B

namespace Flight

private def D (F : ℕ → ℕ → E → E) (i j : ℕ) : E →L[ℝ] E :=
  if i = j then .id ℝ E else fderiv ℝ (F i j) 0

variable {F : ℕ → ℕ → E → E} {k n i j l : ℕ} {B : ℝ}

private theorem D_diag : D F i i = .id ℝ E := ite_eq_left rfl

private theorem D_of_lt (h : i < j) :
    D F i j = fderiv ℝ (F i j) 0 := ite_eq_right h.ne

variable (h : Flight k n B F)
include h

private theorem one_le : 1 ≤ B := one_le_two.trans h.big

private theorem pos : 0 < B := zero_lt_one.trans_le h.one_le

private theorem ball : ‖(0:E)‖ < B⁻¹ := norm_zero.trans_lt (inv_pos.mpr h.pos)

private theorem D_step (hi : i < n) : ‖D F i (i + 1)‖ ≤ B := by
  rw [D_of_lt (Nat.lt_succ_self i), ← norm_iteratedFDeriv_one]
  exact (iteratedFDeriv_le_jnorm (by omega : 1 ≤ k + 2)).trans (h.step hi _ h.ball).2

private theorem pass (hi : i ≤ j) (hj : j ≤ l) (hl : l ≤ n) (v : E) :
    D F j l (D F i j v) = D F i l v := by
  rcases hi.eq_or_lt with rfl | hi
  · rw [D_diag]; rfl
  rcases hj.eq_or_lt with rfl | hj
  · rw [D_diag]; rfl
  have hjn := hj.le.trans hl
  have he : F j l ∘ F i j =ᶠ[𝓝 0] F i l :=
    (continuous_norm.continuousAt.eventually (gt_mem_nhds h.ball)).mono <|
      fun x hx => h.compose hi hj hl x hx
  rw [D_of_lt hi, D_of_lt hj, D_of_lt (hi.trans hj), ← he.fderiv_eq,
    fderiv_comp _ (by rw [h.zero hi hjn]; exact h.diff hj hl) (h.diff hi hjn),
    h.zero hi hjn]
  rfl

omit h in
/-- Hypothesis of controlled linear growth. -/
def Linear (n : ℕ) (B : ℝ) (F : ℕ → ℕ → E → E) : Prop :=
  ∀ ⦃i j : ℕ⦄, i < j → j ≤ n → ‖fderiv ℝ (F i j) 0‖ ≤ B ^ 5

private theorem D_bound (hd : Linear n B F) (hi : i ≤ j) (hj : j ≤ n) :
    ‖D F i j‖ ≤ B ^ 5 := by
  rcases hi.eq_or_lt with rfl | hij
  · rw [D_diag]
    exact ContinuousLinearMap.norm_id_le.trans (one_le_pow₀ h.one_le)
  · rw [D_of_lt hij]
    exact hd hij hj

/-! ### Nonlinear stability -/

private theorem count (hi : i ≤ n) : (i:ℝ) + 1 ≤ B ^ 2 := by
  rw [sq]
  exact (add_le_add ((Nat.cast_le.mpr hi).trans h.length) h.one_le).trans
    ((two_mul _).ge.trans (mul_le_mul_of_nonneg_right h.big h.pos.le))

variable {δ : ℝ} {x : P}

private theorem advance
    (hd : Linear n B F)
    (hi : i < j) (hj : j ≤ n)
    {r : ℝ} (hr : 0 < r) (hr' : r < B⁻¹)
    (he : B * (B * r ^ 2) ≤ δ)
    {u : P → E} (hs : ContDiffAt ℝ k u x) (hu : jnorm k u x ≤ r) :
    jnorm k (fun y => D F (i + 1) j (F i (i + 1) (u y))) x ≤
      jnorm k (fun y => D F i j (u y)) x + B ^ 5 * δ := by
  have hin := hi.trans_le hj
  have hii := Nat.lt_succ_self i
  have hr1 := hr'.le.trans (inv_le_one_of_one_le₀ h.one_le)
  let e (y) := F i (i + 1) (u y) - D F i (i + 1) (u y)
  have hed : jnorm k e x ≤ δ := by
    unfold e
    rw [D_of_lt hii]
    exact (jnorm_quadratic_error hr hr1 (h.zero hii hin)
      (fun z hz => h.step hin z (hz.trans_lt hr')) hs hu).trans
      ((mul_le_mul_of_nonneg_right h.order (mul_nonneg h.pos.le (sq_nonneg _))).trans he)
  have hes : ContDiffAt ℝ k e x :=
    let hstep := h.step hin _ (((norm_le_jnorm ..).trans hu).trans_lt hr')
    ((hstep.1.of_le (WithTop.coe_le_coe.mpr le_top)).comp _ hs).sub
      ((D F i (i + 1)).contDiff.comp_contDiffAt _ hs)
  have eq (y) : D F (i + 1) j (F i (i + 1) (u y)) =
      D F i j (u y) + D F (i + 1) j (e y) := by
    rw [← h.pass hii.le hi hj, ← map_add]
    exact congrArg _ (add_sub_cancel _ _).symm
  rw [funext eq]
  refine (jnorm_add ((D F i j).contDiff.comp_contDiffAt _ hs)
    ((D F (i + 1) j).contDiff.comp_contDiffAt _ hes)).trans (add_le_add le_rfl ?_)
  exact (jnorm_clm_comp_of_le _ hes (h.D_bound hd hi hj)).trans
    (mul_le_mul_of_nonneg_left hed (pow_nonneg h.pos.le _))

/-- Propagate small jets almost linearly. -/
theorem stable (hd : Linear n B F) (hn : 0 < n)
    {u : P → E} (hs : ContDiffAt ℝ ∞ u x) (hu : jnorm k u x ≤ δ)
    (hδ : 0 < δ) (htiny : B ^ 16 * δ < 1) :
    ContDiffAt ℝ ∞ (F 0 n ∘ u) x ∧ jnorm k (F 0 n ∘ u) x ≤ B ^ 7 * δ := by
  -- Bootstrap radius
  let r := B ^ 7 * δ
  have hr : 0 < r := mul_pos (pow_pos h.pos _) hδ
  have hr' : r < B⁻¹ := by
    rw [← one_div, lt_div_iff₀' h.pos]
    unfold r
    rw [← mul_assoc, ← pow_succ']
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.one_le (by decide : 8 ≤ 16))
      hδ.le).trans_lt htiny
  have he : B * (B * r ^ 2) ≤ δ := by
    rw [show B * (B * r ^ 2) = B ^ 16 * δ * δ by unfold r; ring]
    exact mul_le_of_le_one_left hδ.le htiny.le
  have hub : ∀ᶠ y in 𝓝 x, ‖u y‖ < B⁻¹ :=
    let hδr : δ ≤ r := le_mul_of_one_le_left hδ.le (one_le_pow₀ h.one_le)
    hs.continuousAt.norm.eventually (gt_mem_nhds
      (((norm_le_jnorm ..).trans (hu.trans hδr)).trans_lt hr'))
  let v (i : ℕ) := if i = 0 then u else F 0 i ∘ u
  have vz : v 0 = u := ite_eq_left rfl
  have vv (i) (hi : 0 < i) : v i = F 0 i ∘ u := ite_eq_right hi.ne'
  -- Test jets against all remaining linearized tails.
  let fine (i : ℕ) := ∀ j, i ≤ j → j ≤ n →
    jnorm k (fun y => D F i j (v i y)) x ≤ (i + 1 : ℝ) * (B ^ 5 * δ)
  have diagonal i (hi : i ≤ n) (hf : fine i) : jnorm k (v i) x ≤ r := by
    have hj := hf i le_rfl hi
    rw [D_diag] at hj
    refine hj.trans ?_
    unfold r
    rw [show (7:ℕ) = 2 + 5 from rfl, pow_add, mul_assoc]
    exact mul_le_mul_of_nonneg_right (h.count hi) (mul_nonneg (pow_nonneg h.pos.le _) hδ.le)
  have main i (hi : i ≤ n) : ContDiffAt ℝ ∞ (v i) x ∧ fine i := by
    induction i with
    | zero =>
      refine ⟨vz.symm ▸ hs, fun j hij hj => ?_⟩
      rw [vz, Nat.cast_zero, zero_add, one_mul]
      exact (jnorm_clm_comp_of_le _
        (hs.of_le (WithTop.coe_le_coe.mpr le_top)) (h.D_bound hd hij hj)).trans
          (mul_le_mul_of_nonneg_left hu (pow_nonneg h.pos.le _))
    | succ i ih =>
      have e : v (i + 1) =ᶠ[𝓝 x] F i (i + 1) ∘ v i := by
        rw [vv _ i.succ_pos]
        rcases Nat.eq_zero_or_pos i with rfl | hi0
        · rw [vz]
        rw [vv i hi0]
        exact hub.mono fun _ hy => (h.compose hi0 (Nat.lt_succ_self i) hi _ hy).symm
      have hi' : i ≤ n := Nat.le_of_succ_le hi
      obtain ⟨his, hif⟩ := ih hi'
      have hir := diagonal i hi' hif
      constructor
      · have hb := ((norm_le_jnorm ..).trans hir).trans_lt hr'
        exact ((h.step hi _ hb).1.comp x his).congr_of_eventuallyEq e
      intro j hij hj
      refine (jnorm_congr (e.fun_comp (D F (i + 1) j))).le.trans ?_
      refine (h.advance hd hij hj hr hr' he
        (his.of_le (WithTop.coe_le_coe.mpr le_top)) hir).trans ?_
      rw [Nat.cast_succ, add_mul (_ + 1), one_mul]
      exact add_le_add (hif j (Nat.le_of_succ_le hij) hj) le_rfl
  obtain ⟨hns, hnf⟩ := main n le_rfl
  rw [← vv _ hn]
  exact ⟨hns, diagonal n le_rfl hnf⟩

end Flight

namespace Flight

/-! ### Triangular linearization -/

/-- Control of a lower-triangular block map, except for the off-diagonal. -/
structure Triangle (B : ℝ) (L : E × G →L[ℝ] E × G) : Prop where
  fst (v : E × G) : ‖(L v).1‖ ≤ B * ‖v.1‖
  snd (p : G) : ‖(L (0, p)).2‖ ≤ B * ‖p‖

variable {B : ℝ}

private def P₂ (v : E × G) : E × G := (0, v.2)

private theorem kick {L : E × G →L[ℝ] E × G} (h : Triangle B L) (hL : ‖L‖ ≤ B) (v) :
    ∃ p, P₂ (L v) = L (P₂ v) + (0, p) ∧ ‖p‖ ≤ B * ‖v.1‖ := by
  refine ⟨(L (v.1, 0)).2, Prod.ext ?_ ?_, ?_⟩
  · have hzero : (L (0, v.2)).1 = 0 := by
      have := h.fst (0, v.2)
      rwa [norm_zero, mul_zero, norm_le_zero_iff] at this
    rw [P₂, P₂, Prod.fst_add, hzero, zero_add]
  · change (L v).2 = ((L (0, v.2)) + L (v.1, 0)).2
    rw [← map_add, Prod.mk_add_mk, zero_add, add_zero]
  · refine (norm_snd_le _).trans ((L.le_opNorm _).trans ?_)
    rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_right hL (norm_nonneg _)

/-- Control of diagonal blocks of the differentials gives linear control. -/
theorem of_triangle {F : ℕ → ℕ → E × G → E × G} {k n : ℕ}
    (h : Flight k n B F)
    (ht : ∀ i j, i < j → j ≤ n → Triangle B (fderiv ℝ (F i j) 0)) :
    Linear n B F := by
  have t i j (hi : i ≤ j) (hj : j ≤ n) : Triangle B (D F i j) := by
    rcases hi.eq_or_lt with rfl | hij
    · rw [D_diag]
      exact ⟨fun v => le_mul_of_one_le_left (norm_nonneg v.1) h.one_le,
        fun p => le_mul_of_one_le_left (norm_nonneg p) h.one_le⟩
    · rw [D_of_lt hij]
      exact ht i j hij hj
  intro a b hab hb
  rw [← D_of_lt hab]
  apply ContinuousLinearMap.opNorm_le_bound _ (pow_nonneg h.pos.le _)
  intro v
  let w i := D F a i v
  have wf i (hi : a ≤ i) (hin : i ≤ n) : ‖(w i).1‖ ≤ B * ‖v‖ :=
    ((t a i hi hin).fst v).trans (mul_le_mul_of_nonneg_left (norm_fst_le v) h.pos.le)
  -- Second component at b of the second-component datum at i:
  -- it picks up at most one kick from each step.
  let C := B ^ 3 * ‖v‖
  have hc : B * ‖v‖ ≤ C :=
    mul_le_mul_of_nonneg_right (le_self_pow₀ h.one_le (by decide)) (norm_nonneg _)
  have hc0 : 0 ≤ C := (mul_nonneg h.pos.le (norm_nonneg v)).trans hc
  have test i (hi : a ≤ i) (hib : i ≤ b) :
      ‖(D F i b (P₂ (w i))).2‖ ≤ (i + 1 : ℝ) * C := by
    induction i, hi using Nat.le_induction with
    | base =>
      have wa : w a = v := by unfold w; rw [D_diag]; rfl
      rw [wa]
      exact ((t a b hib hb).snd v.2).trans
        ((mul_le_mul_of_nonneg_left (norm_snd_le v) h.pos.le).trans
          (hc.trans (le_mul_of_one_le_left hc0 (le_add_of_nonneg_left (Nat.cast_nonneg _)))))
    | succ i hi ih =>
      have hii := i.le_succ
      have hin := hib.trans hb
      have wi : w (i + 1) = D F i (i + 1) (w i) := (h.pass hi hii hin v).symm
      obtain ⟨p, jump, small⟩ := kick (t _ _ hii hin) (h.D_step hin) (w i)
      rw [wi, jump, map_add, h.pass hii hib hb, Prod.snd_add,
        Nat.cast_succ, add_mul (_ + 1), one_mul]
      refine (norm_add_le ..).trans (add_le_add (ih (hii.trans hib)) ?_)
      rw [show C = B * (B * (B * ‖v‖)) by unfold C; rw [pow_succ, sq, mul_assoc, mul_assoc]]
      exact ((t _ _ hib hb).snd p).trans (mul_le_mul_of_nonneg_left
        (small.trans (mul_le_mul_of_nonneg_left (wf i hi (hii.trans hin)) h.pos.le)) h.pos.le)
  rw [Prod.norm_def]
  refine max_le ((wf b hab.le hb).trans (mul_le_mul_of_nonneg_right
    (le_self_pow₀ h.one_le (by decide)) (norm_nonneg _))) ?_
  have htest := test b hab.le le_rfl
  rw [D_diag] at htest
  rw [show (5:ℕ) = 2 + 3 from rfl, pow_add, mul_assoc]
  exact htest.trans (mul_le_mul_of_nonneg_right (h.count hb) hc0)

end Flight

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Optic
