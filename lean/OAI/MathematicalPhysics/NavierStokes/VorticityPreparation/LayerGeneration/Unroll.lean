module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Needle
import OAI.Analysis.Calculus.JetBounds.Special
import Mathlib.Order.Monotone.Union


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.IncompressibleFlow.VolumePreserving
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace VorticityPreparation.LayerGeneration.Unroll

open Set

/-! ## Gluing -/

structure Glue {X : Type*} (b : ℝ) (f g h : ℝ → X) : Prop where
  left : EqOn h f (Iic b)
  right : EqOn h g (Ici b)

namespace Glue
variable {X Y : Type*} {f g h : ℝ → X} {b : ℝ}

theorem mk_of_eq (e : f b = g b) : ∃ h, Glue b f g h := by
  refine ⟨(Iic b).piecewise f g, piecewise_eqOn .., ?_⟩
  intro x hx
  rcases eq_or_lt_of_le (show b ≤ x from hx) with rfl | ht
  · simp [e]
  · simp [ht.not_ge]

theorem unique {k} (e : Glue b f g h) (d : Glue b f g k) : h = k := by
  simpa [eqOn_univ] using
    (e.left.trans d.left.symm).union (e.right.trans d.right.symm)

theorem map (e : Glue b f g h) (p : X → Y) : Glue b (p ∘ f) (p ∘ g) (p ∘ h) :=
  ⟨fun _ hx => congrArg _ (e.left hx), fun _ hx => congrArg _ (e.right hx)⟩

theorem mono [Preorder X] (e : Glue b f g h)
    (hf : Monotone f) (hg : Monotone g) : Monotone h := by
  have l : MonotoneOn h (Iic b) := (hf.monotoneOn _).congr e.left.symm
  have r : MonotoneOn h (Ici b) := (hg.monotoneOn _).congr e.right.symm
  exact l.Iic_union_Ici r

theorem anti [Preorder X] (e : Glue b f g h)
    (hf : Antitone f) (hg : Antitone g) : Antitone h :=
  mono (X := Xᵒᵈ) e hf hg

theorem cont [TopologicalSpace X] (e : Glue b f g h)
    (hf : Continuous f) (hg : Continuous g) : Continuous h := by
  simpa using (hf.continuousOn.congr e.left).union_of_isClosed
    (hg.continuousOn.congr e.right) isClosed_Iic isClosed_Ici

theorem all (e : Glue b f g h) {P : X → Prop}
    (l : ∀ t, P (f t)) (r : ∀ t, P (g t)) (t) : P (h t) :=
  (le_total t b).elim (fun ht => e.left ht ▸ l t) (fun ht => e.right ht ▸ r t)

end Glue

/-! ## Dials -/

variable {R S H : ℝ → ℝ} {G a b c d e z : ℝ}

theorem Dial.diff (h : Dial R G a z d e) : Differentiable ℝ R :=
  h.smooth.differentiable one_ne_zero

theorem Dial.ge (h : Dial R G a z d e) (t) : 1 ≤ R t :=
  h.one _ trivial

theorem Dial.up (h : Dial R G a z d e) (g : Monotone R) (t) : R t ∈ Icc d e :=
  ⟨(h.left _ (min_le_left a t)).symm.trans_le (g (min_le_right ..)),
   (g (le_max_right z t)).trans_eq (h.right _ (le_max_left ..))⟩

theorem Drop.range (h : Drop R G a z d e) (t : ℝ) : R t ∈ Icc e d :=
  ⟨(h.right (max z t) (le_max_left ..)).symm.trans_le (h.anti (le_max_right ..)),
   (h.anti (min_le_right a t)).trans_eq (h.left _ (min_le_left ..))⟩

theorem Dial.down (h : Dial R G a z d e) (g : Antitone R) (t) : R t ∈ Icc e d :=
  Drop.range ⟨h, g⟩ t

theorem Dial.reverse (h : Dial R G a b d e) :
    Dial (fun t => R (a + b - t)) G a b e d := by
  refine ⟨⟨fun _ _ => h.ge _, h.smooth.comp (contDiff_const.sub contDiff_id),
    fun t _ => ?_⟩, fun _ ht => h.right _ (by linarith), fun _ ht => h.left _ (by linarith)⟩
  change |deriv (R ∘ _) t| ≤ _
  rw [((h.diff _).hasDerivAt.comp t ((hasDerivAt_id' t).const_sub (a + b))).deriv]
  simpa using h.rate (a + b - t) trivial

/-- For dials meeting at the value e: a formula for the glued dial,
useful for smoothness. -/
def lace (R S : ℝ → ℝ) (e t : ℝ) := R t + S t - e

theorem Dial.lace_right (h : Dial R G a z d e) (S : ℝ → ℝ) {t} (ht : z ≤ t) :
    lace R S e t = S t := by rw [lace, h.right t ht, add_sub_cancel_left]

theorem Dial.lace_left (h : Dial S G a z d e) (R : ℝ → ℝ) {t} (ht : t ≤ a) :
    lace R S d t = R t := by rw [lace, h.left t ht, add_sub_cancel_right]

theorem lace_glue {w} (h : Dial R G a b d e) (k : Dial S G b c e w) :
    Glue b R S (lace R S e) :=
  ⟨fun _ => k.lace_left R, fun _ => h.lace_right S⟩

private theorem local_rate (h : Dial R G a z d e)
    (c : ContDiff ℝ 1 S) {I : Set ℝ} {t} (ht : t ∈ I)
    (u : UniqueDiffOn ℝ I) (eq : EqOn S R I) :
    |deriv S t| ≤ G * S t := by
  rw [(u _ ht).eq_deriv I (c.differentiable one_ne_zero t).hasDerivAt.hasDerivWithinAt
    ((h.diff t).hasDerivAt.hasDerivWithinAt.congr eq (eq ht)), eq ht]
  exact h.rate _ trivial

theorem Dial.append {w} (h : Dial R G a b d e) (k : Dial S G b c e w)
    (l : a ≤ b) (r : b ≤ c) (g : Glue b R S H) : Dial H G a c d w := by
  have sm : ContDiff ℝ 1 H := by
    rw [g.unique (lace_glue h k)]
    exact (h.smooth.add k.smooth).sub contDiff_const
  refine ⟨⟨fun t _ => g.all h.ge k.ge t, sm, fun t _ => ?_⟩,
    fun t ht => (g.left (ht.trans l)).trans (h.left t ht),
    fun t ht => (g.right (r.trans ht)).trans (k.right t ht)⟩
  rcases le_total t b with p | p
  · exact local_rate h sm (I := Iic b) p (uniqueDiffOn_Iic _) g.left
  · exact local_rate k sm (I := Ici b) p (uniqueDiffOn_Ici _) g.right

theorem lace_drop (h : Drop R G a z d e) {z' e'} (k : Drop S G z z' e e')
    (l : a ≤ z) (r : z ≤ z') : Drop (lace R S e) G a z' d e' :=
  let g := lace_glue h.toDial k.toDial
  ⟨h.append k.toDial l r g, g.anti h.anti k.anti⟩

/-! ## A dial for an elementary drop -/

open Real

def sweep (a z d e t : ℝ) :=
  d - (d - e) * smoothTransition ((t - a) / (z - a))

private theorem bound_deriv (x : ℝ) :
    |deriv smoothTransition x| ≤ 100000 := by
  have h := (jetAt_smoothTransition x).fderiv_le (by norm_num) le_rfl
  rw [← Real.norm_eq_abs, norm_deriv_eq_norm_fderiv]
  exact h.trans (by norm_num)

theorem sweep_drop (hz : a < z) (he : 1 ≤ e) (hd : e ≤ d) (hG : 0 ≤ G)
    (rate : d * 100000 / (z - a) ≤ G * e) :
    Drop (sweep a z d e) G a z d e := by
  have c : ContDiff ℝ 1 smoothTransition := smoothTransition.contDiff
  have w := sub_pos.mpr hz
  have p := sub_nonneg.mpr hd
  have he0 : 0 ≤ e := zero_le_one.trans he
  have lo (t) : e ≤ sweep a z d e t := by
    rw [sweep, le_sub_comm]
    exact mul_le_of_le_one_right p (smoothTransition.le_one _)
  exact {
    one := fun t _ => he.trans (lo t)
    smooth := contDiff_const.sub (contDiff_const.mul (c.comp (by fun_prop)))
    rate := by
      intro t _
      have h := (c.differentiable one_ne_zero _).hasDerivAt.comp t
        (((hasDerivAt_id' t).sub_const a).div_const (z - a))
      rw [(show HasDerivAt (sweep a z d e) _ t from ((h.const_mul (d - e)).const_sub d)).deriv]
      refine le_trans ?_ (rate.trans (mul_le_mul_of_nonneg_left (lo _) hG))
      rw [abs_neg, abs_mul, abs_of_nonneg p, abs_mul, abs_of_pos (one_div_pos.mpr w),
        ← mul_assoc, ← div_eq_mul_one_div]
      exact div_le_div_of_nonneg_right
        (mul_le_mul (sub_le_self d he0) (bound_deriv _) (abs_nonneg _) (he0.trans hd)) w.le
    anti := fun _ _ l => sub_le_sub_left (mul_le_mul_of_nonneg_left
      (smoothTransition.monotone (by gcongr)) p) _
    left := fun t l => by
      rw [sweep, smoothTransition.zero_of_nonpos (by rw [div_le_iff₀ w]; simpa),
        mul_zero, sub_zero]
    right := fun t l => by
      rw [sweep, smoothTransition.one_of_one_le (by rw [le_div_iff₀ w]; simpa),
        mul_one, sub_sub_cancel]
  }

/-! ## Consecutive runs -/

open LocalizedVorticity.Lens
variable {n : Needle} {lo hi : ℕ} {M : Motion}
variable {P : ℝ} {f : ℕ → R3 → R3} {depth : ℕ → ℝ}

theorem seq (h : Unroll n P f depth lo hi a z R M)
    {lo' z' N} (k : Unroll n P f depth lo' lo z z' S N) :
    Unroll n P f depth lo' hi a z' (lace R S (depth lo)) (M.trans N) where
  order := k.order.trans h.order
  event := EventAPI.seq h.event k.event
  drop := lace_drop h.drop k.drop h.event.order k.event.order
  endpoint x := by rw [h.event.right N k.event.order, Function.comp_apply, h.endpoint, k.endpoint]
  factor u hu := by
    rcases le_total u z with p | p
    · rw [k.drop.lace_left R p, k.event.left M p]
      obtain ⟨i, m, rest⟩ := h.factor u ⟨hu.1, p⟩
      exact ⟨i, ⟨k.order.trans m.1, m.2⟩, rest⟩
    · rw [h.drop.lace_right S p, h.event.right N p]
      simp only [Function.comp_apply, h.endpoint]
      obtain ⟨i, m, rest⟩ := k.factor u ⟨p, hu.2⟩
      exact ⟨i, ⟨m.1, m.2.trans h.order⟩, rest⟩

end VorticityPreparation.LayerGeneration.Unroll

end

end OAI.MathematicalPhysics.NavierStokes
