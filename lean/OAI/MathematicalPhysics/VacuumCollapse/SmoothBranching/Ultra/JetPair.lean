module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Comparing two jets

`PairAt b k A f g x y` says we have C^k jets of f, g at x and y of
bounded size, differing by O(A); bounds with loss budget b. Here k is
standard finite. See also JetAt.

* Left and right jets are bounded; their difference (in translated
  coordinates) is bounded by A.
* `.iter` and `of_iter` relate this to iterated derivatives (`.sub_jet`,
  `mk_same` directly in terms of JetAt if at the same point).
* `.comp` composes pairs: the maps, points, jets on one side need not
  be the same as on the other. Assume the outer jet comparison at the
  image-point pair. `.comp_sub` allows the inner maps to include large
  translations (useful for long times).
* `of_segment` compares the same map at two points via derivative
  bounds on their joining segment.
* `of_near`, `of_compact`, `.map_smooth` for fixed functions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra

set_option autoImplicit false

@[expose] public section

open Filter Topology
open scoped FastInstances FastInstances.Normed

variable {E F G H : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

structure PairAt (b : Budget) (k : ℕ) (A : Hy ℝ) (f g : Hy (E → F)) (x y : Hy E) : Prop where
  left : JetAt b k 1 f x
  right : JetAt b k 1 g y
  diff : JetAt b k A (fun z => f (x + z) - g (y + z)) 0

variable {b : Budget} {j k : ℕ} {A B : Hy ℝ}
  {f g : Hy (E → F)} {x y : Hy E}

theorem JetAt.at_origin (h : JetAt b k A f x) :
    JetAt b k A (fun z => f (x + z)) 0 :=
  .comp_add_left x (h.congr_point (.of_forall (add_zero _).symm))

theorem JetAt.of_at_origin (h : JetAt b k A (fun z => f (x + z)) 0) :
    JetAt b k A f x := by
  have H := h.congr_point (y := -x + x) (.of_forall (neg_add_cancel _).symm)
  simpa only [← add_assoc, add_neg_cancel, zero_add] using JetAt.comp_add_left (-x) H

namespace PairAt

theorem mono (h : PairAt b k A f g x y) (hA : A ≲[b] B) :
    PairAt b k B f g x y :=
  ⟨h.left, h.right, h.diff.mono hA⟩

theorem mono_budget {c : Budget} (h : PairAt b k A f g x y) (hb : b ≤ c) :
    PairAt c k A f g x y :=
  ⟨h.left.mono_budget hb, h.right.mono_budget hb, h.diff.mono_budget hb⟩

theorem of_le (h : PairAt b k A f g x y) (hj : j ≤ k) : PairAt b j A f g x y :=
  ⟨h.left.of_le (.of_forall hj), h.right.of_le (.of_forall hj), h.diff.of_le (.of_forall hj)⟩

theorem val (h : PairAt b k A f g x y) : ‖f x - g y‖ ≲[b] A := by
  simpa only [add_zero] using h.diff.val

private theorem fixed_nat (m : Hy ℕ) (n : ℕ) (h : Ev (m ≤ n)) : ∃ i ≤ n, Ev (m = i) := by
  induction n with
  | zero => exact ⟨0, le_rfl, h.mono Nat.eq_zero_of_le_zero⟩
  | succ n ih =>
    have H : Ev (m ≤ n ∨ m = n + 1) := h.mono fun hn => by omega
    rcases ev_or.mp H with hn | hn
    · obtain ⟨i, hi, he⟩ := ih hn
      exact ⟨i, Nat.le_succ_of_le hi, he⟩
    · exact ⟨_, le_rfl, hn⟩

private theorem iter_eq (hf : JetAt b k 1 f x) (hg : JetAt b k 1 g y) (hj : j ≤ k) :
    Ev (iteratedFDeriv ℝ j (fun z => f (x + z) - g (y + z)) 0 =
        iteratedFDeriv ℝ j f x - iteratedFDeriv ℝ j g y) := by
  have h₁ := (hf.at_origin.of_le (.of_forall hj)).cd
  have h₂ := (hg.at_origin.of_le (.of_forall hj)).cd
  filter_upwards [h₁, h₂] with i hi hi'
  exact (iteratedFDeriv_sub_apply hi hi').trans (by
    rw [iteratedFDeriv_comp_add_left, iteratedFDeriv_comp_add_left, add_zero, add_zero])

theorem iter (h : PairAt b k A f g x y) (hj : j ≤ k) :
    ‖iteratedFDeriv ℝ j f x - iteratedFDeriv ℝ j g y‖ ≲[b] A :=
  .trans (.of_le (.of_forall (norm_nonneg _))
    ((iter_eq h.left h.right hj).mono fun he => le_of_eq (congrArg norm he.symm)))
    (h.diff.iter (.of_forall hj))

theorem of_iter (hf : JetAt b k 1 f x) (hg : JetAt b k 1 g y)
    (h : ∀ j ≤ k, ‖iteratedFDeriv ℝ j f x - iteratedFDeriv ℝ j g y‖ ≲[b] A) :
    PairAt b k A f g x y := by
  refine ⟨hf, hg, .of_iter (hf.at_origin.sub hg.at_origin).cd fun i hi => ?_⟩
  obtain ⟨j, hj, hij⟩ := fixed_nat i k hi
  refine .trans (.of_le (.of_forall (norm_nonneg _)) ?_) (h j hj)
  filter_upwards [iter_eq hf hg hj, hij] with _ he hij
  rw [hij, he]

theorem refl (hf : JetAt b k 1 f x) : PairAt b k A f f x x :=
  ⟨hf, hf, by simp only [sub_self]; exact .zero⟩

theorem symm (h : PairAt b k A f g x y) : PairAt b k A g f y x :=
  ⟨h.right, h.left, by simpa only [neg_sub] using h.diff.neg⟩

theorem trans {f' : Hy (E → F)} {x' : Hy E}
    (h : PairAt b k A f g x y) (h' : PairAt b k A g f' y x') :
    PairAt b k A f f' x x' :=
  ⟨h.left, h'.right, by simpa only [sub_add_sub_cancel] using h.diff.add h'.diff⟩

theorem congr {f' g' : Hy (E → F)} (h : PairAt b k A f g x y)
    (he : Ev (f' =ᶠ[𝓝 x] f)) (he' : Ev (g' =ᶠ[𝓝 y] g)) : PairAt b k A f' g' x y := by
  refine ⟨h.left.congr he, h.right.congr he', h.diff.congr ?_⟩
  filter_upwards [he, he'] with i h1 h2
  have cont (p : E) : Tendsto (fun z => p + z) (𝓝 0) (𝓝 p) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := p)).add
      (show Tendsto (fun z : E => z) (𝓝 0) (𝓝 0) from tendsto_id)
  exact (h1.comp_tendsto (cont x)).sub (h2.comp_tendsto (cont y))

theorem congr_point {x' y' : Hy E} (h : PairAt b k A f g x y)
    (he : Ev (x = x')) (he' : Ev (y = y')) : PairAt b k A f g x' y' := by
  refine ⟨h.left.congr_point he, h.right.congr_point he', h.diff.congr ?_⟩
  filter_upwards [he, he'] with i h1 h2
  rw [h1, h2]

theorem sub_jet (h : PairAt b k A f g x x) : JetAt b k A (fun z => f z - g z) x :=
  .of_at_origin h.diff

theorem mk_same (hf : JetAt b k 1 f x) (hg : JetAt b k 1 g x)
    (hd : JetAt b k A (fun z => f z - g z) x) : PairAt b k A f g x x :=
  ⟨hf, hg, hd.at_origin⟩

theorem of_right (hg : JetAt b k 1 g x) (hA : A ≲[b] 1)
    (hd : JetAt b k A (fun z => f z - g z) x) : PairAt b k A f g x x :=
  mk_same (by simpa only [sub_add_cancel] using (hd.mono hA).add hg) hg hd

/-! ## Derivatives -/

private theorem deriv_eq (hf : JetAt b (k + 1) 1 f x) (hg : JetAt b (k + 1) 1 g y) :
    Ev (∀ᶠ z in 𝓝 0, HasFDerivAt (fun w => f (x + w) - g (y + w))
      (fderiv ℝ f (x + z) - fderiv ℝ g (y + z)) z) := by
  filter_upwards [hf.at_origin.cd, hg.at_origin.cd] with i h1 h2
  filter_upwards [h1.eventually (by simp), h2.eventually (by simp)] with z hz hz'
  have h := (hz.differentiableAt (by simp)).hasFDerivAt.sub
    (hz'.differentiableAt (by simp)).hasFDerivAt
  rw [fderiv_comp_add_left, fderiv_comp_add_left] at h
  exact h

protected theorem fderiv (h : PairAt b (k + 1) A f g x y) :
    PairAt b k A (fderiv ℝ f) (fderiv ℝ g) x y :=
  ⟨h.left.fderiv, h.right.fderiv,
    h.diff.fderiv.congr ((deriv_eq h.left h.right).mono fun he =>
      he.mono fun _ hz => hz.fderiv.symm)⟩

theorem succ (hf : JetAt b (k + 1) 1 f x) (hg : JetAt b (k + 1) 1 g y)
    (hv : ‖f x - g y‖ ≲[b] A) (hd : PairAt b k A (fderiv ℝ f) (fderiv ℝ g) x y) :
    PairAt b (k + 1) A f g x y :=
  ⟨hf, hg, .of_hasFDerivAt hd.diff (by simpa only [add_zero] using hv) (deriv_eq hf hg)⟩

theorem of_hasFDerivAt {f' g' : Hy (E → E →L[ℝ] F)}
    (hf : Ev (∀ᶠ z in 𝓝 x, HasFDerivAt f (f' z) z))
    (hg : Ev (∀ᶠ z in 𝓝 y, HasFDerivAt g (g' z) z))
    (hv : ‖f x‖ ≲[b] 1) (hv' : ‖g y‖ ≲[b] 1) (hv'' : ‖f x - g y‖ ≲[b] A)
    (hd : PairAt b k A f' g' x y) : PairAt b (k + 1) A f g x y :=
  succ (.of_hasFDerivAt hd.left hv hf) (.of_hasFDerivAt hd.right hv' hg) hv''
    (hd.congr (hf.mono fun he => he.mono fun _ hz => hz.fderiv)
      (hg.mono fun he => he.mono fun _ hz => hz.fderiv))

theorem of_order_zero (hf : JetAt b 0 1 f x) (hg : JetAt b 0 1 g y)
    (hv : ‖f x - g y‖ ≲[b] A) : PairAt b 0 A f g x y :=
  ⟨hf, hg, .of_order_zero (by simpa using (hf.at_origin.sub hg.at_origin).cd)
    (by simpa only [add_zero] using hv)⟩

/-! ## Operations -/

theorem const {a c : Hy F} (ha : ‖a‖ ≲[b] 1) (hc : ‖c‖ ≲[b] 1) (h : ‖a - c‖ ≲[b] A) :
    PairAt b k A (fun _ => a) (fun _ => c) x y :=
  ⟨.const ha, .const hc, .const h⟩

theorem zero : PairAt b k A (fun _ => (0 : F)) (fun _ => 0) x y := by
  refine ⟨.zero, .zero, ?_⟩
  simp only [sub_self]
  exact .zero

protected theorem id (hx : ‖x‖ ≲[b] 1) (hy : ‖y‖ ≲[b] 1) (h : ‖x - y‖ ≲[b] A) :
    PairAt b k A (fun z => z) (fun z => z) x y := by
  refine ⟨.id hx, .id hy, ?_⟩
  simp only [add_sub_add_right_eq_sub]
  exact .const h

theorem add {f' g' : Hy (E → F)} (h : PairAt b k A f g x y)
    (h' : PairAt b k A f' g' x y) :
    PairAt b k A (fun z => f z + f' z) (fun z => g z + g' z) x y := by
  refine ⟨h.left.add h'.left, h.right.add h'.right, (h.diff.add h'.diff).congr ?_⟩
  exact .of_forall (Eventually.of_forall fun _ => add_sub_add_comm ..)

theorem map (L : F →L[ℝ] G) (h : PairAt b k A f g x y) :
    PairAt b k A (fun z => L (f z)) (fun z => L (g z)) x y :=
  ⟨h.left.map L, h.right.map L, by simpa only [map_sub] using h.diff.map L⟩

theorem neg (h : PairAt b k A f g x y) :
    PairAt b k A (fun z => -f z) (fun z => -g z) x y :=
  h.map (-(ContinuousLinearMap.id ℝ F))

theorem sub {f' g' : Hy (E → F)} (h : PairAt b k A f g x y)
    (h' : PairAt b k A f' g' x y) :
    PairAt b k A (fun z => f z - f' z) (fun z => g z - g' z) x y := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

theorem prodMk {f' g' : Hy (E → G)} (h : PairAt b k A f g x y)
    (h' : PairAt b k A f' g' x y) :
    PairAt b k A (fun z => (f z, f' z)) (fun z => (g z, g' z)) x y :=
  ⟨h.left.prodMk h'.left, h.right.prodMk h'.right, h.diff.prodMk h'.diff⟩

theorem fst {f g : Hy (E → F × G)} (h : PairAt b k A f g x y) :
    PairAt b k A (fun z => (f z).1) (fun z => (g z).1) x y := h.map (.fst ..)

theorem snd {f g : Hy (E → F × G)} (h : PairAt b k A f g x y) :
    PairAt b k A (fun z => (f z).2) (fun z => (g z).2) x y := h.map (.snd ..)

section Pi
variable {ι : Type} [Fintype ι] {W : ι → Type}
  [∀ i, NormedAddCommGroup (W i)] [∀ i, NormedSpace ℝ (W i)]
  {f g : Hy (E → ∀ i, W i)}

theorem pi (h : ∀ i, PairAt b k A (fun z => f z i) (fun z => g z i) x y) :
    PairAt b k A f g x y :=
  ⟨.pi fun i => (h i).left, .pi fun i => (h i).right, .pi fun i => (h i).diff⟩

theorem apply (h : PairAt b k A f g x y) (i : ι) :
    PairAt b k A (fun z => f z i) (fun z => g z i) x y := h.map (.proj i)

end Pi

theorem bilinear (L : F →L[ℝ] G →L[ℝ] H) {f' g' : Hy (E → G)}
    (h : PairAt b k A f g x y) (h' : PairAt b k A f' g' x y) :
    PairAt b k A (fun z => L (f z) (f' z)) (fun z => L (g z) (g' z)) x y := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [mul_one] using h.left.bilinear L h'.left (.const _)
  · simpa only [mul_one] using h.right.bilinear L h'.right (.const _)
  · have h₁ := h.diff.bilinear L h'.left.at_origin (.const _)
    have h₂ := h.right.at_origin.bilinear L h'.diff (.const _)
    simp only [mul_one] at h₁
    simp only [one_mul] at h₂
    simpa only [map_sub, sub_apply, sub_add_sub_cancel] using h₁.add h₂

theorem smul {f g : Hy (E → ℝ)} {f' g' : Hy (E → F)}
    (h : PairAt b k A f g x y) (h' : PairAt b k A f' g' x y) :
    PairAt b k A (fun z => f z • f' z) (fun z => g z • g' z) x y :=
  h.bilinear (ContinuousLinearMap.lsmul ℝ ℝ) h'

theorem mul {R : Type} [NormedRing R] [NormedAlgebra ℝ R] {f g f' g' : Hy (E → R)}
    (h : PairAt b k A f g x y) (h' : PairAt b k A f' g' x y) :
    PairAt b k A (fun z => f z * f' z) (fun z => g z * g' z) x y :=
  h.bilinear (.mul ℝ R) h'

theorem clm_apply {f g : Hy (E → F →L[ℝ] G)} {f' g' : Hy (E → F)}
    (h : PairAt b k A f g x y) (h' : PairAt b k A f' g' x y) :
    PairAt b k A (fun z => f z (f' z)) (fun z => g z (g' z)) x y :=
  h.bilinear (.id ..) h'

theorem clm_comp {f g : Hy (E → G →L[ℝ] H)} {f' g' : Hy (E → F →L[ℝ] G)}
    (h : PairAt b k A f g x y) (h' : PairAt b k A f' g' x y) :
    PairAt b k A (fun z => (f z).comp (f' z)) (fun z => (g z).comp (g' z)) x y :=
  h.bilinear (ContinuousLinearMap.compL ℝ F G H) h'

protected theorem pd {ι : Type} [Fintype ι] [DecidableEq ι]
    {f g : Hy ((ι → ℝ) → F)} {x y : Hy (ι → ℝ)}
    (h : PairAt b (k + 1) A f g x y) (i : ι) :
    PairAt b k A (pd i f) (pd i g) x y :=
  h.fderiv.map ((ContinuousLinearMap.apply ℝ F) (Pi.single i 1))

/-! ## Composition -/

private theorem comp_der {q : Hy (F → G)}
    (hf : JetAt b (k + 1) 1 f x) (hq : JetAt b (k + 1) 1 q (f x)) :
    Ev (fderiv ℝ (fun z => q (f z)) =ᶠ[𝓝 x]
        fun z => (fderiv ℝ q (f z)).comp (fderiv ℝ f z)) := by
  filter_upwards [hf.cd, hq.cd] with i hf hq
  filter_upwards [hf.eventually (by simp), hf.continuousAt.eventually (hq.eventually (by simp))]
    with z hz hz'
  exact fderiv_comp z (hz'.differentiableAt (by simp)) (hz.differentiableAt (by simp))

/-- Composition, including between jets at different points. -/
theorem comp {q r : Hy (F → G)} (hq : PairAt b k A q r (f x) (g y))
    (hf : PairAt b k A f g x y) :
    PairAt b k A (fun z => q (f z)) (fun z => r (g z)) x y := by
  induction k generalizing G with
  | zero =>
    exact of_order_zero (hf.left.comp_left hq.left (.const _))
      (hf.right.comp_left hq.right (.const _)) hq.val
  | succ k ih =>
    refine succ (hf.left.comp_left hq.left (.const _))
      (hf.right.comp_left hq.right (.const _)) hq.val ?_
    have dl := comp_der hf.left hq.left
    have dr := comp_der hf.right hq.right
    exact ((ih hq.fderiv (hf.of_le (Nat.le_succ _))).clm_comp hf.fderiv).congr dl dr

theorem comp_add_left (c d : Hy E) (h : PairAt b k A f g (c + x) (d + y)) :
    PairAt b k A (fun z => f (c + z)) (fun z => g (d + z)) x y :=
  ⟨.comp_add_left c h.left, .comp_add_left d h.right, by
    simpa only [add_assoc] using h.diff⟩

theorem comp_left {q r : Hy (F → G)} (hf : PairAt b k A f g x y)
    (hq : PairAt b k A q r (f x) (g y)) :
    PairAt b k A (fun z => q (f z)) (fun z => r (g z)) x y := hq.comp hf

/-- Less than a bounded jet suffices on the inside:
allow for arbitrary translations in target. -/
theorem comp_sub (c d : Hy F) {q r : Hy (F → G)}
    (hq : PairAt b k A q r (f x) (g y))
    (hf : PairAt b k A (fun z => f z - c) (fun z => g z - d) x y) :
    PairAt b k A (fun z => q (f z)) (fun z => r (g z)) x y := by
  have h : PairAt b k A q r (c + (f x - c)) (d + (g y - d)) := by
    simpa only [add_sub_cancel] using hq
  simpa only [add_sub_cancel] using hf.comp_left (comp_add_left c d h)

/-! ## Change of base point -/

theorem of_segment
    (hf : ∀ z : Hy E, Ev (z ∈ segment ℝ x y) → JetAt b (k + 1) 1 f z)
    (h : ‖x - y‖ ≲[b] A) : PairAt b k A f f x y := by
  have hj (z : Hy E) (hz : Ev (z ∈ segment ℝ x y)) :=
    (hf z hz).of_le (.of_forall (Nat.le_succ k))
  obtain ⟨C, hC, _, hb⟩ := jetAt_uniform b (· ∈ segment ℝ x y)
    (fun _ => k + 1) (fun _ => 1) (fun _ => f) (fun z => z) hf
  simp only [abs_one, mul_one] at hb
  refine of_iter (hj x (.of_forall (left_mem_segment ..)))
    (hj y (.of_forall (right_mem_segment ..))) fun j hj =>
    .trans (.of_le (.of_forall (norm_nonneg _)) ?_) (hC.mul_left h)
  filter_upwards [hb] with i hb
  refine (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    ?_ ?_ (right_mem_segment ..) (left_mem_segment ..)
  · exact fun z hz => (hb z hz).1.differentiableAt_iteratedFDeriv
      (by exact_mod_cast Nat.lt_succ_of_le hj)
  · intro z hz
    have h₁ : ‖iteratedFDeriv ℝ (j + 1) f z‖ ≤ C :=
      (iteratedFDeriv_le_jnorm (Nat.succ_le_succ hj)).trans (hb z hz).2
    rwa [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, LinearIsometryEquiv.norm_map] at h₁

theorem of_near {f : E → F} {p : E} (hf : ContDiffAt ℝ (k + 1) f p)
    (hx : Near (𝓝 p) x) (hy : Near (𝓝 p) y)
    (h : ‖x - y‖ ≲[b] A) : PairAt b k A f f x y := by
  refine of_segment (fun z hz => JetAt.of_near (by simpa using hf) ?_) h
  intro s hs
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.mp hs
  have h₁ := hx.ev (p := fun z => z ∈ Metric.ball p r) (Metric.ball_mem_nhds p hr)
  have h₂ := hy.ev (p := fun z => z ∈ Metric.ball p r) (Metric.ball_mem_nhds p hr)
  exact ((((h₁.and h₂).and hz).mono fun hg =>
    hrs ((convex_ball p r).segment_subset hg.1.1 hg.1.2 hg.2)) : Ev (z ∈ s))

theorem of_compact {f : E → F} {s : Set E}
    (hs : IsCompact s) (hf : ∀ p ∈ s, ContDiffAt ℝ (k + 1) f p)
    (hx : Ev (x ∈ s)) (hy : Ev (y ∈ s)) (h : ‖x - y‖ ≲[b] A) :
    PairAt b k A f f x y := by
  have h₀ : ∀ p ∈ s, ContDiffAt ℝ k f p := fun p hp => (hf p hp).of_le (by simp)
  refine of_iter (.of_compact hs h₀ hx) (.of_compact hs h₀ hy) fun j hj => ?_
  have hg : LocallyLipschitzOn s (iteratedFDeriv ℝ j f) := by
    intro p hp
    have hc : ContDiffAt ℝ 1 (iteratedFDeriv ℝ j f) p :=
      (hf p hp).iteratedFDeriv_right (by rw [add_comm]; exact_mod_cast Nat.succ_le_succ hj)
    obtain ⟨K, t, ht, hK⟩ := hc.exists_lipschitzOnWith
    exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, hK⟩
  obtain ⟨K, hK⟩ := hg.exists_lipschitzOnWith_of_compact hs
  exact .trans (.of_le (.of_forall (norm_nonneg _))
    ((hx.and hy).mono fun hxy => hK.norm_sub_le hxy.1 hxy.2)) (.mul_left (.const _) h)

theorem map_compact {q : F → G} {s : Set F}
    (h : PairAt b k A f g x y) (hs : IsCompact s) (hq : ∀ p ∈ s, ContDiffAt ℝ (k + 1) q p)
    (hf : Ev (f x ∈ s)) (hg : Ev (g y ∈ s)) :
    PairAt b k A (fun z => q (f z)) (fun z => q (g z)) x y :=
  h.comp_left (of_compact hs hq hf hg h.val)

/-- Composition with arbitrary fixed smooth map (ordinary finite-dimensional
bounds). -/
theorem map_smooth [ProperSpace F] {q : F → G}
    (h : PairAt Budget.base k A f g x y) (hq : ContDiff ℝ (k + 1) q) :
    PairAt Budget.base k A (fun z => q (f z)) (fun z => q (g z)) x y := by
  obtain ⟨C, hC⟩ := bound_one_iff.mp (Budget.bound_base.mp (h.left.val.max h.right.val))
  simp only [abs_of_nonneg (le_max_of_le_left (norm_nonneg _)), max_le_iff] at hC
  exact h.map_compact (isCompact_closedBall (0 : F) C) (fun _ _ => hq.contDiffAt)
    (by simpa using hC.left) (by simpa using hC.right)

end PairAt

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra
