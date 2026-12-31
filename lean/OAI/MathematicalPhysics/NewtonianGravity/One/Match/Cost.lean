module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Match.Profile
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Uniform costs on compact sets

Lipschitz costs (`Match.Cost`); basic API and the rectangle estimate
on compact sets. We use this in particular for small tilt errors,
in order to retain smallness also for differences.
-/

public section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Match.Cost
open Filter Set

variable {E F G : Type}

section Basic

variable [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] [SeminormedAddCommGroup G]
variable {s : Set E} {f g : E → F} {c d : ℝ}

lemma weaken (h : Cost c s f) (le : c ≤ d) : Cost d s f where
  bound _ hx := (h.bound _ hx).trans le
  lip _ hx _ hy := (h.lip _ hx _ hy).trans (mul_le_mul_of_nonneg_right le (norm_nonneg _))

lemma congr (h : Cost c s f) (eq : EqOn f g s) : Cost c s g where
  bound x hx := eq hx ▸ h.bound x hx
  lip x hx y hy := by rw [← eq hx, ← eq hy]; exact h.lip x hx y hy

lemma fst {v : E → F × G} (h : Cost c s v) : Cost c s (fun x => (v x).1) where
  bound x hx := (max_le_iff.mp (h.bound x hx)).1
  lip x hx y hy := (max_le_iff.mp (h.lip x hx y hy)).1

lemma snd {v : E → F × G} (h : Cost c s v) : Cost c s (fun x => (v x).2) where
  bound x hx := (max_le_iff.mp (h.bound x hx)).2
  lip x hx y hy := (max_le_iff.mp (h.lip x hx y hy)).2

lemma pull (h : Cost c s f) {u : G → E} {t : Set G} (map : MapsTo u t s)
    (one : 1 ≤ d) (lip : ∀ x ∈ t, ∀ y ∈ t, ‖u x - u y‖ ≤ d * ‖x - y‖) :
    Cost (c * d) t (fun x => f (u x)) := by
  have b x (hx : x ∈ t) := h.bound _ (map hx)
  have pos x hx := (norm_nonneg _).trans (b x hx)
  refine ⟨fun x hx => (b x hx).trans (le_mul_of_one_le_right (pos x hx) one), fun x hx y hy => ?_⟩
  rw [mul_assoc]
  exact (h.lip _ (map hx) _ (map hy)).trans
    (mul_le_mul_of_nonneg_left (lip x hx y hy) (pos x hx))

lemma pull_one (h : Cost c s f) {u : G → E} {t : Set G} (map : MapsTo u t s)
    (lip : ∀ x y, ‖u x - u y‖ ≤ ‖x - y‖) :
    Cost c t (fun x => f (u x)) :=
  (h.pull map le_rfl (fun _ _ _ _ => by rw [one_mul]; apply lip)).weaken (mul_one _).le

end Basic

variable [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]

lemma compact {s : Set E} (ks : IsCompact s) {f : E → F}
    (h : ∀ x ∈ s, ContDiffAt ℝ 1 f x) :
    ∀ᶠ C in atTop, Cost C s f := by
  obtain ⟨B, hB⟩ := ks.exists_bound_of_continuousOn
    (fun x hx => (h x hx).continuousAt.continuousWithinAt)

  have localLip : LocallyLipschitzOn s f := by
    intro x hx
    obtain ⟨K, t, m, h⟩ := (h x hx).exists_lipschitzOnWith
    exact ⟨K, t, nhdsWithin_le_nhds m, h⟩
  obtain ⟨L, lip⟩ := localLip.exists_lipschitzOnWith_of_compact ks
  filter_upwards [eventually_ge_atTop B, eventually_ge_atTop (L : ℝ)] with C sup le
  exact ⟨fun x hx => (hB x hx).trans sup, fun _ hx _ hy => (lip.norm_sub_le hx hy).trans
    (mul_le_mul_of_nonneg_right le (norm_nonneg _))⟩

lemma analytic [CompleteSpace F] {s : Set E} (ks : IsCompact s) {f : E → F}
    (h : AnalyticOnNhd ℝ f s) :
    ∀ᶠ C in atTop, Cost C s f :=
  compact ks fun _ hx => (h _ hx).contDiffAt

/-! ## Differences on a rectangle -/

structure Rect (C : ℝ) (s : Set E) (t : Set F) (f : E × F → G) : Prop where
  slice : ∀ a ∈ s, Cost C t (fun y => f (a, y))
  diff : ∀ a ∈ s, ∀ b ∈ s, Cost (C * ‖a - b‖) t (fun y => f (a, y) - f (b, y))

variable {s : Set E} {t : Set F} {f : E × F → G}

open ContinuousLinearMap in
lemma rect_of_cost (hs : Convex ℝ s)
    (d : ∀ x ∈ s ×ˢ t, DifferentiableAt ℝ f x)
    {C} (c : Cost C (s ×ˢ t) f) (c' : Cost C (s ×ˢ t) (fderiv ℝ f)) :
    Rect C s t f := by
  have same (a : E) (x y : F) : ‖(a, x) - (a, y)‖ = ‖x - y‖ :=
    show max ‖a - a‖ ‖x - y‖ = _ by rw [sub_self, norm_zero, max_eq_right (norm_nonneg _)]
  constructor
  · exact fun a ha=> c.pull_one (u := fun x => (a, x)) (fun _ hx => ⟨ha, hx⟩)
      (fun x y => (same a x y).le)
  intro a ha b hb
  constructor
  · intro x hx
    have same' : ‖(a, x) - (b, x)‖ = ‖a - b‖ :=
      show max ‖a - b‖ ‖x - x‖ = _ by rw [sub_self, norm_zero, max_eq_left (norm_nonneg _)]
    rw [← same']
    exact c.lip _ ⟨ha, hx⟩ _ ⟨hb, hx⟩
  intro x hx y hy
  let D := fderiv ℝ f
  let I := inl ℝ E F
  have slice (x) (hx : x ∈ t) (a) (ha : a ∈ s) :
      HasFDerivAt (fun a => f (a, x)) ((D (a, x)).comp I) a :=
    (d _ ⟨ha, hx⟩).hasFDerivAt.comp a ((hasFDerivAt_id a).prodMk (hasFDerivAt_const _ _))

  have i : ‖I‖ ≤ 1 := by
    refine opNorm_le_bound _ zero_le_one (fun v => ?_)
    rw [one_mul]
    exact max_le le_rfl (by change ‖(0 : F)‖ ≤ _; rw [norm_zero]; exact norm_nonneg _)
  rw [sub_sub_sub_comm, mul_right_comm]
  refine hs.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun a ha => ((slice x hx a ha).sub (slice y hy a ha)).hasFDerivWithinAt) ?_ hb ha
  intro a ha
  rw [← sub_comp]
  refine (opNorm_comp_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) i).trans ?_)
  rw [← same a x y]
  exact c'.lip _ ⟨ha, hx⟩ _ ⟨ha, hy⟩

lemma rect_C2 (ks : IsCompact s) (kt : IsCompact t) (hs : Convex ℝ s)
    (h : ∀ x ∈ s ×ˢ t, ContDiffAt ℝ 2 f x) :
    ∀ᶠ C in atTop, Rect C s t f := by
  have h' x hx : ContDiffAt ℝ 1 f x := (h x hx).of_le (by decide)
  filter_upwards [compact (ks.prod kt) h',
    compact (ks.prod kt) (fun x hx => (h x hx).fderiv_right le_rfl)] with C c c'
  exact rect_of_cost hs (fun x hx => (h' x hx).differentiableAt one_ne_zero) c c'

lemma rect [CompleteSpace G] (ks : IsCompact s) (kt : IsCompact t) (hs : Convex ℝ s)
    (h : AnalyticOnNhd ℝ f (s ×ˢ t)) :
    ∀ᶠ C in atTop, Rect C s t f :=
  rect_C2 ks kt hs (fun _ hx => (h _ hx).contDiffAt)

end OAI.MathematicalPhysics.NewtonianGravity.One.Match.Cost
