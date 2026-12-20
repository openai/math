module

public import OAI.NumberTheory.HeckeWeil.AR.WBT
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Sliced energy comparison

Here is a way to recover displacement in WBT spaces without actually
building the tangent cone. When every pair clipped to a thin horizontal
slab has its distance bounded below by that of a score model, summing
gives domination of the absolute moment of score difference by d₁ in
the lattice.

The real potential measures length of part of the trimmed interval
`[min(u,v)+δ, max(u,v)-δ]` above the current slab cutoff.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace Slab

def within (a b u : ℝ) := min (max u a) b

def potential (δ a u v : ℝ) := max (max u v - δ - max a (min u v + δ)) 0

lemma bound {δ : ℝ} (h : 0 ≤ δ) (a u v : ℝ) : ‖potential δ a u v‖ ≤ |u - v| := by
  rw [potential, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _), abs_eq_max_neg]
  grind

lemma step {δ a b : ℝ} (h : a < b) (k : b - a ≤ δ) (u v : ℝ) :
    potential δ a u v - potential δ b u v ≤
      (within a b u - within a b v) ^ 2 / (b - a) := by
  rcases le_or_gt (potential δ a u v) (potential δ b u v) with g | g
  · exact (sub_nonpos.mpr g).trans (div_nonneg (sq_nonneg _) (sub_nonneg.mpr h.le))
  have e : (within a b u - within a b v) ^ 2 = (b - a) ^ 2 := by
    rw [sq_eq_sq_iff_eq_or_eq_neg]
    unfold potential at g
    unfold within
    grind
  rw [e, sq, mul_div_cancel_right₀ _ (sub_ne_zero.mpr h.ne')]
  unfold potential
  grind

variable {Z : Type*} [WBT Z]

def clipTo (z : Z) (a b : ℝ) (p : Z) : Z := (p ⊔ shift z a) ⊓ shift z b

/-- A slab, lattice side: d₁-sort on cutting, then the bounded range estimate. -/
lemma slice (z p q : Z) {a b : ℝ} (h : a < b) :
    dist (clipTo z a b p) (clipTo z a b q) ^ 2 / (b - a) ≤
      d1 (p ⊔ shift z a) (q ⊔ shift z a) - d1 (p ⊔ shift z b) (q ⊔ shift z b) := by
  have m := monotone_shift z h.le
  refine le_trans (b := d1 (clipTo z a b p) (clipTo z a b q)) ?_ ?_
  · rw [div_le_iff₀' (sub_pos.mpr h), d1_eq_sub, ← dist_inf_sup]
    apply dist_sq_le_of_le (inf_le_left.trans le_sup_left)
    refine (sup_le inf_le_right inf_le_right).trans ?_
    have l r : shift z a ≤ clipTo z a b r := le_inf le_sup_right m
    simpa [shift_shift] using shift_mono (b - a) (le_inf (l p) (l q))
  · rw [le_sub_iff_add_le]
    simpa only [clipTo, sup_assoc, sup_eq_right.mpr m, d1_self, add_zero]
      using d1_sort (p ⊔ shift z a) (shift z b) (q ⊔ shift z a) (shift z b)

lemma smallSteps {δ : ℝ} (h : 0 < δ) {F : ℝ → ℝ}
    (k : ∀ a b, a < b → b - a ≤ δ → F a ≤ F b) : Monotone F := by
  intro a b ab
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / δ)
  rw [div_lt_iff₀ h] at hn
  induction n generalizing a with
  | zero => simp at hn; exact False.elim (hn.not_ge ab)
  | succ n ih =>
    rcases ab.eq_or_lt with rfl | lt
    · exact le_rfl
    rcases le_or_gt (b - a) δ with w | w
    · exact k _ _ lt w
    refine (k a (a + δ) (by linarith) (by linarith)).trans (ih (by linarith) ?_)
    push_cast at hn; linarith

/-- If model energy is bounded by lattice energy on each slab, combining
`step` and `slice` and summing over slabs gives the d₁ bound for the
expected length of the trimmed interval. Let δ tend to zero. -/
lemma comparison {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {u v : Ω → ℝ} (hu : Integrable u μ) (hv : Integrable v μ)
    {z p q : Z}
    (energy : ∀ a b : ℝ, a < b →
      Integrable (fun w => (within a b (u w) - within a b (v w)) ^ 2) μ ∧
      (∫ w, (within a b (u w) - within a b (v w)) ^ 2 ∂μ) ≤
        dist (clipTo z a b p) (clipTo z a b q) ^ 2) :
    (∫ w, |u w - v w| ∂μ) ≤ d1 p q := by
  let P δ a w := potential δ a (u w) (v w)
  have ip δ a : Integrable (P δ a) μ :=
    ((((hu.sup hv).sub (integrable_const _)).sub ((integrable_const _).sup
      ((hu.inf hv).add (integrable_const _)))).sup (integrable_const _))
  let D a := d1 (p ⊔ shift z a) (q ⊔ shift z a)
  have mono {δ : ℝ} (hd : 0 < δ) : Monotone (fun a => (∫ w, P δ a w ∂μ) - D a) := by
    apply smallSteps hd
    intro a b h k
    apply (show ∀ {a b c d : ℝ}, a - c ≤ b - d → a - b ≤ c - d from by intros; linarith)
    rw [← integral_sub (ip ..) (ip ..)]
    obtain ⟨i, e⟩ := energy a b h
    refine le_trans ?_ ((div_le_div_of_nonneg_right e (sub_nonneg.mpr h.le)).trans
      (slice z p q h))
    rw [← integral_div]
    exact integral_mono ((ip ..).sub (ip ..)) (i.div_const _) fun w => step h k ..
  have ip₀ : Integrable (fun w => |u w - v w|) μ := (hu.sub hv).abs
  have upper {δ : ℝ} (hd : 0 < δ) (a : ℝ) : (∫ w, P δ a w ∂μ) ≤ d1 p q := by
    have zeroLim : Tendsto (fun b => ∫ w, P δ b w ∂μ) atTop (𝓝 0) := by
      rw [← integral_zero Ω ℝ (μ := μ)]
      refine tendsto_integral_filter_of_dominated_convergence _
        (.of_forall fun b => (ip ..).1) (.of_forall fun b => .of_forall fun _ => bound hd.le ..)
        ip₀ (.of_forall fun w => tendsto_const_nhds.congr' ?_)
      filter_upwards [eventually_ge_atTop (max (u w) (v w))] with b hb
      symm
      exact max_eq_right (sub_nonpos.mpr (le_max_of_le_left (by linarith)))
    suffices (∫ w, P δ a w ∂μ) - D a ≤ 0 from
      (sub_nonpos.mp this).trans (d1_sup_right_le ..)
    exact ge_of_tendsto zeroLim ((eventually_ge_atTop a).mono fun b hb =>
      (mono hd hb).trans (sub_le_self _ (d1_nonneg ..)))
  refine le_of_tendsto (f := fun t : ℝ => ∫ w, P t⁻¹ (-t) w ∂μ) ?_
    ((eventually_gt_atTop (0 : ℝ)).mono fun t ht => upper (inv_pos.mpr ht) (-t))
  refine tendsto_integral_filter_of_dominated_convergence _
    (.of_forall fun t => (ip ..).1) ((eventually_ge_atTop 0).mono fun t ht =>
      .of_forall fun _ => bound (inv_nonneg.mpr ht) ..)
    ip₀ (.of_forall fun w => ?_)
  have l : Tendsto (fun t : ℝ => max (|u w - v w| - 2 * t⁻¹) 0) atTop (𝓝 |u w - v w|) := by
    simpa using ((tendsto_inv_atTop_zero (𝕜 := ℝ) |>.const_mul 2).const_sub |u w - v w|).max
      (tendsto_const_nhds (x := 0))
  refine l.congr' ?_
  filter_upwards [eventually_ge_atTop (-(min (u w) (v w))), eventually_ge_atTop 0] with t ht h0
  unfold P potential
  rw [max_eq_right (show -t ≤ min (u w) (v w) + t⁻¹ from by linarith [inv_nonneg.mpr h0]),
    abs_eq_max_neg]
  grind

end OAI.NumberTheory.HeckeWeil.AR.Slab
