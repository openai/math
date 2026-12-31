module

public import OAI.NumberTheory.Langlands.BlochKato.CurveBasic
public import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

/-!
# Finite canopies

For the variance majorant in SW:X6 and SW:B:global. A convenient way to construct
the least nondecreasing concave majorant on a finite mesh is to project onto
the cone of nonnegative curvatures (this also proves continuity immediately).
Like the manuscript we use contacts with the data to optimize costs.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Curve
open scoped RealInnerProductSpace

variable {M : Mesh}

private lemma exists_proj (x : Curve M) :
    ∃ c : Curve M, 0 ≤ c.curv ∧ ∀ y : Curve M, 0 ≤ y.curv → ⟪x - c, y - c⟫ ≤ 0 := by
  let K := {c : Curve M | 0 ≤ c.curv}
  have h : Convex ℝ K := by
    rintro c (hc : 0 ≤ c.curv) d (hd : 0 ≤ d.curv) a b ha hb -
    exact fun i => add_nonneg (mul_nonneg ha (hc i)) (mul_nonneg hb (hd i))
  have hc : IsClosed K := isClosed_le continuous_const (continuous_curv continuous_id)
  obtain ⟨c, h₁, h₂⟩ := exists_norm_eq_iInf_of_complete_convex
    (show K.Nonempty from ⟨0, by simp [K]⟩) hc.isComplete h x
  exact ⟨_, h₁, (norm_eq_iInf_iff_real_inner_le_zero h h₁).1 h₂⟩

private def project (x : Curve M) : Curve M := (exists_proj x).choose

private lemma certificate (x : Curve M) :
    0 ≤ (project x).curv ∧
      ∀ y : Curve M, 0 ≤ y.curv → ⟪x - project x, y - project x⟫ ≤ 0 :=
  (exists_proj x).choose_spec

private lemma continuous_project : Continuous (project (M := M)) := by
  suffices LipschitzWith 1 (project (M := M)) from this.continuous
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
  rcases eq_or_ne (project x - project y) 0 with h | h
  · rw [h, norm_zero]
    exact norm_nonneg _
  apply le_of_mul_le_mul_right _ (norm_pos_iff.2 h)
  rw [← real_inner_self_eq_norm_mul_norm]
  apply le_trans _ (real_inner_le_norm (x - y) _)
  have hx := (certificate x).2 _ (certificate y).1
  have hy := (certificate y).2 _ (certificate x).1
  rw [← neg_sub (project x) (project y), inner_neg_right] at hx
  rw [inner_sub_left] at hx hy
  rw [inner_sub_left, inner_sub_left x]
  linarith

/-- Polygonal least nondecreasing concave majorant. -/
def canopy (h : M.Index → ℝ) : Curve M := project (valueEquiv.symm h)

lemma continuous_canopy : Continuous (canopy (M := M)) :=
  continuous_project.comp valueEquiv.symm.toContinuousLinearEquiv.continuous

variable (h : M.Index → ℝ)

lemma canopy_curv (i : M.Index) : 0 ≤ (canopy h).curv i := (certificate _).1 i

lemma le_canopy (i : M.Index) : h i ≤ (canopy h).eval i.val := by
  have eq := (certificate (valueEquiv.symm h)).2 (canopy h + tent i) (by
    intro j
    exact add_nonneg (canopy_curv h j)
      (show (0 : ℝ) ≤ if j = i then 1 else 0 by split <;> simp))
  change ⟪valueEquiv.symm h - canopy h, canopy h + tent i - canopy h⟫ ≤ 0 at eq
  rwa [add_sub_cancel_left, inner_tent_right, eval_sub, eval_valueEquiv_symm,
    sub_nonpos] at eq

lemma canopy_contact (i : M.Index) (hi : (canopy h).curv i ≠ 0) :
    (canopy h).eval i.val = h i := by
  refine le_antisymm ?_ (le_canopy _ _)
  let z := (canopy h).curv i
  have hz : 0 < z := lt_of_le_of_ne (canopy_curv h i) (Ne.symm hi)
  have hy : 0 ≤ (canopy h - z • tent i).curv := by
    intro j
    by_cases hj : j = i
    · simp [hj, z, tent]
    · simpa [tent, hj] using canopy_curv h j
  have eq : ⟪valueEquiv.symm h - canopy h, canopy h - z • tent i - canopy h⟫ ≤ 0 :=
    (certificate _).2 _ hy
  rw [sub_sub_cancel_left, inner_neg_right, real_inner_smul_right, inner_tent_right, eval_sub,
    eval_valueEquiv_symm, neg_nonpos, mul_nonneg_iff_of_pos_left hz, sub_nonneg] at eq
  exact eq

lemma canopy_start : (canopy h).eval 0 = 0 :=
  Finset.sum_eq_zero fun i _ => by rw [min_eq_right i.pos.le, mul_zero]

lemma canopy_mono : Monotone (canopy h).eval :=
  fun _ _ hst => Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (min_le_min le_rfl hst) (canopy_curv h i)

lemma canopy_concave : ConcaveOn ℝ (Set.Ici 0) (canopy h).eval := by
  have hi : Convex ℝ (Set.Ici (0 : ℝ)) := convex_Ici 0
  refine ⟨hi, ?_⟩
  intro s hs t ht a b ha hb hab
  unfold eval
  rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have f := (concaveOn_const i.val hi).inf (concaveOn_id hi)
  exact (f.smul (canopy_curv h i)).2 hs ht ha hb hab

/--
Finite form of comparison with a nondecreasing concave `u`. Uses just inequalities
at mesh points, 0, and the test point `t`. Suitable for application pointwise in phase.
-/
lemma canopy_compare {t : ℝ} (ht : 0 ≤ t) (u : ℝ → ℝ) (h₀ : 0 ≤ u 0)
    (h₁ : ∀ i : M.Index, h i ≤ u i.val)
    (hm : ∀ a ∈ insert 0 M.rays, a ≤ t → u a ≤ u t)
    (hc : ∀ a ∈ insert 0 M.rays, ∀ b ∈ M.rays, a ≤ t → t < b →
      (b-t)/(b-a) * u a + (t-a)/(b-a) * u b ≤ u t) :
    (canopy h).eval t ≤ u t := by
  let c := canopy h
  let breaks := (Finset.univ.filter (fun i => c.curv i ≠ 0)).image Subtype.val
  let low := insert 0 (breaks.filter (· ≤ t))
  let high := breaks.filter (t < ·)
  have breaks_iff (s) : s ∈ breaks ↔ ∃ i : M.Index, c.curv i ≠ 0 ∧ i.val = s := by simp [breaks]
  have bound {b} (hb : b ∈ breaks) : b ∈ M.rays ∧ c.eval b ≤ u b := by
    obtain ⟨i, hi, rfl⟩ := (breaks_iff _).1 hb
    exact ⟨i.property, (canopy_contact h i hi).le.trans (h₁ i)⟩
  obtain ⟨a, ha, amax⟩ := Finset.exists_max_image low id ⟨0, Finset.mem_insert_self ..⟩
  obtain ⟨am, hat, hau⟩ : a ∈ insert 0 M.rays ∧ a ≤ t ∧ c.eval a ≤ u a := by
    rcases Finset.mem_insert.1 ha with rfl | ha
    · exact ⟨Finset.mem_insert_self .., ht, (canopy_start h).le.trans h₀⟩
    · obtain ⟨ha, hat⟩ := Finset.mem_filter.1 ha
      exact ⟨Finset.mem_insert_of_mem (bound ha).1, hat, (bound ha).2⟩
  have split (i : M.Index) (hi : c.curv i ≠ 0) : i.val ≤ a ∨ i.val ∈ high := by
    have hi' := (breaks_iff _).2 ⟨i, hi, rfl⟩
    rcases le_or_gt i.val t with hil | hir
    · exact .inl (amax _ (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hi', hil⟩)))
    · exact .inr (Finset.mem_filter.2 ⟨hi', hir⟩)
  change c.eval _ ≤ _
  by_cases hend : ¬ high.Nonempty
  · have flat : c.eval t = c.eval a := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : c.curv i = 0
      · simp [hi]
      rcases split i hi with hil | hir
      · rw [min_eq_left (hil.trans hat), min_eq_left hil]
      · exact (hend ⟨_, hir⟩).elim
    exact flat.le.trans (hau.trans (hm a am hat))
  obtain ⟨b, hb, bmin⟩ := Finset.exists_min_image high id (not_not.mp hend)
  obtain ⟨hb, htb⟩ := Finset.mem_filter.1 hb
  have hab : 0 < b - a := sub_pos.mpr (hat.trans_lt htb)
  calc
    _ = (b-t)/(b-a) * c.eval a + (t-a)/(b-a) * c.eval b := by
      unfold eval
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : c.curv i = 0
      · simp [hi]
      rcases split i hi with hil | hir
      · rw [min_eq_left (hil.trans hat), min_eq_left hil, min_eq_left ((hil.trans hat).trans htb.le)]
        field_simp
        ring
      · have hbi : b ≤ i.val := bmin _ hir
        rw [min_eq_right (htb.le.trans hbi), min_eq_right (hat.trans (htb.le.trans hbi)), min_eq_right hbi]
        field_simp
        ring
    _ ≤ (b-t)/(b-a) * u a + (t-a)/(b-a) * u b := add_le_add
      (mul_le_mul_of_nonneg_left hau (div_nonneg (sub_nonneg.mpr htb.le) hab.le))
      (mul_le_mul_of_nonneg_left (bound hb).2 (div_nonneg (sub_nonneg.mpr hat) hab.le))
    _ ≤ u t := hc a am b (bound hb).1 hat htb

lemma secant_under {X : Type*} [AddCommMonoid X] [PartialOrder X] [Module ℝ X]
    {u : ℝ → X} (hu : ConcaveOn ℝ (Set.Ici 0) u)
    {a b t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (htb : t < b) :
    ((b-t)/(b-a)) • u a + ((t-a)/(b-a)) • u b ≤ u t := by
  have hab : 0 < b - a := sub_pos.mpr (hat.trans_lt htb)
  calc
    _ ≤ u (((b-t)/(b-a)) • a + ((t-a)/(b-a)) • b) :=
      hu.2 ha ((ha.trans hat).trans htb.le)
        (div_nonneg (sub_nonneg.mpr htb.le) hab.le) (div_nonneg (sub_nonneg.mpr hat) hab.le)
        (by rw [← add_div, div_eq_one_iff_eq hab.ne']; ring)
    _ = u t := congrArg u (by rw [smul_eq_mul, smul_eq_mul]; field_simp; ring)

lemma canopy_le {u : ℝ → ℝ} (h₀ : 0 ≤ u 0) (h₁ : ∀ i : M.Index, h i ≤ u i.val)
    (hm : MonotoneOn u (Set.Ici 0)) (hc : ConcaveOn ℝ (Set.Ici 0) u)
    {t : ℝ} (ht : 0 ≤ t) :
    (canopy h).eval t ≤ u t := by
  have ha' {a} (ha : a ∈ insert 0 M.rays) : 0 ≤ a := by
    rcases Finset.mem_insert.1 ha with rfl | ha
    · exact le_rfl
    · exact (M.pos _ ha).le
  exact canopy_compare h ht u h₀ h₁ (fun _ ha => hm (ha' ha) ht)
    (fun _ ha _ _ => secant_under hc (ha' ha))

end OAI.NumberTheory.Langlands.BlochKato.Curve
