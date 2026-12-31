module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Box

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Calculus at positive weights

Right directional derivatives and stability under differentiable
perturbations.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price.Entropy

open Set Filter Topology

/-- Laws of the function of the weights. -/
structure Shape {I : Type} (H : (I → ℝ) → ℝ) : Prop where
  cont : Continuous H
  nn x : 0 ≤ H x
  scale {c : ℝ} (hc : 0 ≤ c) (x) : H (c • x) = c * H x
  mono : Monotone H
  add x y : H (x + y) ≤ H x + H y
  sub x y : H (x ⊓ y) + H (x ⊔ y) ≤ H x + H y

lemma rightD_iff {f d} : RightD f d ↔
    Tendsto (fun t => t⁻¹ * (f t - f 0)) (𝓝[>] 0) (𝓝 d) := by
  unfold RightD
  rw [hasDerivWithinAt_iff_tendsto_slope]
  simp [show slope f 0 = fun t => t⁻¹ * (f t - f 0) from funext fun t => by simp [slope]]

lemma rightD_le {f g d e} (hf : RightD f d) (hg : RightD g e)
    (eq : f 0 = g 0) (le : ∀ t, 0 < t → f t ≤ g t) : d ≤ e := by
  refine le_of_tendsto_of_tendsto (rightD_iff.mp hf) (rightD_iff.mp hg) ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [eq]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right (le _ ht) _) (by positivity)

lemma rightD_eq {f g d e} (hf : RightD f d) (hg : RightD g e)
    (eq : ∀ t, f t = g t) : d = e := by
  rw [← hf.derivWithin (uniqueDiffWithinAt_Ioi _), funext eq]
  exact hg.derivWithin (uniqueDiffWithinAt_Ioi _)

namespace Shape
variable {I : Type} {H : (I → ℝ) → ℝ} (h : Shape H)
include h

lemma zero : H 0 = 0 := by simpa using h.scale (c := 0) le_rfl 0

lemma convex : ConvexOn ℝ univ H :=
  ⟨convex_univ, fun x _ y _ a b ha hb _ => (h.add _ _).trans_eq
    (by rw [h.scale ha, h.scale hb]; rfl)⟩

lemma line (x v) : RightD (fun t => H (x + t • v)) (change H x v) := by
  have c : ConvexOn ℝ univ (fun t : ℝ => H (x + t • v)) := by
    refine ⟨convex_univ, ?_⟩
    intro s _ t _ a b ha hb e
    dsimp
    rw [show x + (a * s + b * t) • v = a • (x + s • v) + b • (x + t • v) from ?_]
    · exact h.convex.2 (mem_univ _) (mem_univ _) ha hb e
    · ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [show b = 1 - a by linarith]
      ring
  exact c.hasDerivWithinAt_rightDeriv_of_mem_interior (by simp)

/-- Right derivative of a curve through the origin. -/
lemma origin {v} {p : ℝ → I → ℝ} (hp : p 0 = 0)
    (d : ∀ i, RightD (fun t => p t i) (v i)) :
    RightD (fun t => H (p t)) (H v) := by
  have l : Tendsto (fun t => t⁻¹ • p t) (𝓝[>] 0) (𝓝 v) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    simpa [hp] using rightD_iff.mp (d i)
  apply rightD_iff.mpr
  apply ((h.cont.tendsto _).comp l).congr'
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  simp [hp, h.zero, h.scale (inv_nonneg.mpr ht.le)]

lemma path {x v} {p : ℝ → I → ℝ} (hp : p 0 = x)
    (d : ∀ i, RightD (fun t => p t i) (v i)) :
    RightD (fun t => H (p t)) (change H x v) := by
  let L (t : ℝ) := x + t • v
  have l0 : L 0 = x := by simp [L]
  have dl i : RightD (fun t => L t i) (v i) := by
    simpa [L] using (((hasDerivAt_id' (0 : ℝ)).mul_const (v i)).const_add (x i)).hasDerivWithinAt
      (s := Ioi 0)
  have dh : RightD (fun t => H (L t)) (change H x v) := h.line x v
  have hi : RightD (fun t => H (p t - L t)) 0 := by
    rw [← h.zero]
    refine h.origin (by rw [hp, l0, sub_self]) ?_
    exact fun i => by simpa only [Pi.zero_apply, sub_self] using! (d i).sub (dl i)
  have lo : RightD (fun t => H (L t - p t)) 0 := by
    rw [← h.zero]
    refine h.origin (by rw [hp, l0, sub_self]) ?_
    exact fun i => by simpa only [Pi.zero_apply, sub_self] using! (dl i).sub (d i)
  have h1 := rightD_iff.mp (dh.sub lo)
  have h2 := rightD_iff.mp (hi.add dh)
  rw [sub_zero] at h1
  rw [zero_add] at h2
  rw [rightD_iff]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_ <;>
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t) <;>
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  · simpa [hp, l0, h.zero, sub_le_iff_le_add', add_comm] using h.add (L t - p t) (p t)
  · simpa [hp, l0, h.zero] using h.add (p t - L t) (L t)

lemma change_mono (x) : Monotone (change H x) := by
  intro v w le
  refine rightD_le (h.line ..) (h.line ..) (by simp) ?_
  exact fun t ht => h.mono fun i => add_le_add le_rfl (mul_le_mul_of_nonneg_left (le i) ht.le)

lemma change_le (x v) : change H x v ≤ H v := by
  have d : RightD (fun t => H x + t * H v) (H v) := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const (H v)).const_add (H x)).hasDerivWithinAt
      (s := Ioi 0)
  exact rightD_le (h.line ..) d (by simp)
    (fun _ ht => by rw [← h.scale ht.le]; exact h.add ..)

lemma change_zero (x) : change H x 0 = 0 := by
  refine rightD_eq (h.line ..) (hasDerivWithinAt_const _ _ (H x)) (by simp)

lemma change_scale (x) {c : ℝ} (hc : 0 ≤ c) (v) :
    change H x (c • v) = c * change H x v := by
  rcases hc.eq_or_lt with rfl|pos
  · simp [h.change_zero]
  refine rightD_eq (h.line ..) (g := fun t => H (x + (t * c) • v)) ?_ ?_
  · have d : RightD (fun t => t * c) c := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const c).hasDerivWithinAt (s := Ioi 0)
    have d' : HasDerivWithinAt (fun t => H (x + t • v)) (change H x v) (Ioi 0) (0 * c) := by
      rw [zero_mul]; exact h.line ..
    rw [mul_comm c]
    exact d'.comp 0 d (fun _ ht => mul_pos ht pos)
  · intro t; rw [mul_smul]

lemma change_add (x v w) :
    change H x (v + w) ≤ change H x v + change H x w := by
  -- midpoint
  suffices change H x ((1 / 2 : ℝ) • (v + w)) ≤
      1 / 2 * (change H x v + change H x w) by
    rwa [h.change_scale x (by norm_num), mul_le_mul_iff_right₀ (by norm_num)] at this
  refine rightD_le (h.line ..) (((h.line x v).add (h.line x w)).const_mul (1 / 2))
    (by simp; ring) ?_
  intro t _
  have eq : x + t • (1 / 2 : ℝ) • (v + w) = (1 / 2 : ℝ) • ((x + t • v) + (x + t • w)) := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [eq, h.scale (by norm_num)]
  exact mul_le_mul_of_nonneg_left (h.add ..) (by norm_num)

lemma change_sub (x v w) :
    change H x (v ⊓ w) + change H x (v ⊔ w) ≤ change H x v + change H x w := by
  refine rightD_le ((h.line ..).add (h.line ..)) ((h.line ..).add (h.line ..))
    (by simp) ?_
  intro t ht
  have e₁ : x + t • (v ⊓ w) = (x + t • v) ⊓ (x + t • w) := by
    ext i; exact (congrArg (x i + ·) (mul_min_of_nonneg _ _ ht.le)).trans (add_min ..)
  have e₂ : x + t • (v ⊔ w) = (x + t • v) ⊔ (x + t • w) := by
    ext i; exact (congrArg (x i + ·) (mul_max_of_nonneg _ _ ht.le)).trans (add_max ..)
  simp only [Pi.add_apply]
  rw [e₁, e₂]
  exact h.sub ..

lemma exp_path (x v) :
    RightD (fun t => H (fun i => x i * Real.exp (t * v i))) (change H x (x * v)) := by
  refine h.path ?_ ?_
  · ext; simp
  · intro i
    simpa using
      ((((hasDerivAt_id' (0 : ℝ)).mul_const (v i)).exp).const_mul (x i)).hasDerivWithinAt
        (s := Ioi 0)

lemma change_radial (x) (a : ℝ) : change H x (a • x) = a * H x := by
  have d := h.exp_path x (fun _ => a)
  rw [show x * (fun _ => a) = a • x by ext; exact mul_comm _ _] at d
  have e : RightD (fun t => Real.exp (t * a) * H x) (a * H x) := by
    simpa using ((((hasDerivAt_id' (0 : ℝ)).mul_const a).exp).mul_const (H x)).hasDerivWithinAt
      (s := Ioi 0)
  refine rightD_eq d e fun t => ?_
  rw [← h.scale (Real.exp_pos _).le]
  exact congrArg H (funext fun i => mul_comm _ _)

lemma normalize {z} (hz : 0 ≤ z) :
    Shape (fun v => H (z * v) / H z) where
  cont := by have := h.cont; fun_prop
  nn x := div_nonneg (h.nn _) (h.nn _)
  scale hc x := by rw [mul_smul_comm, h.scale hc, mul_div_assoc]
  mono _ _ le := div_le_div_of_nonneg_right
    (h.mono fun i => mul_le_mul_of_nonneg_left (le i) (hz i)) (h.nn _)
  add x y := by rw [mul_add, ← add_div]
                exact div_le_div_of_nonneg_right (h.add ..) (h.nn _)
  sub x y := by
    have e₁ : z * (x ⊓ y) = z * x ⊓ z * y := funext fun i => mul_min_of_nonneg _ _ (hz i)
    have e₂ : z * (x ⊔ y) = z * x ⊔ z * y := funext fun i => mul_max_of_nonneg _ _ (hz i)
    rw [e₁, e₂, ← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (h.sub ..) (h.nn _)

lemma change_normalize {z} (hz : 0 ≤ z) (v) :
    change (fun w => H (z * w) / H z) 1 v = change H z (z * v) / H z := by
  refine rightD_eq ((h.normalize hz).line ..) ((h.line ..).div_const _) fun t => ?_
  rw [mul_add, mul_one, mul_smul_comm]

lemma change_clamp {z} (hz : 0 ≤ z) {v} (vlo : 0 ≤ v) (vhi : v ≤ 1) :
    change H z (z * v) ∈ Icc 0 (H z) :=
  ⟨(h.change_zero z).symm.trans_le
    (h.change_mono z (show 0 ≤ z * v from fun i => mul_nonneg (hz i) (vlo i))),
   (h.change_le z _).trans
     (h.mono fun i => mul_le_of_le_one_right (hz i) (vhi i))⟩

end Shape

end OAI.NumberTheory.Langlands.BlochKato.Price.Entropy
