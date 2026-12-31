module

public import OAI.CategoryTheory.Langlands.Slicing.Cut

/-!
# Approximating events in area
-/

@[expose] public noncomputable section
namespace OAI.CategoryTheory.Langlands.Slicing

open MeasureTheory Set Filter Topology
open scoped symmDiff

namespace Grid
variable (g : Grid)

lemma has (B : Set ℝ) :
    ∃ s, ∀ t, g.error s B ≤ g.error t B := by
  exact Finite.exists_min _

def echo (B) := (g.has B).choose

lemma best s B : g.error (g.echo B) B ≤ g.error s B :=
  (g.has B).choose_spec s

lemma area_mono {A B : Set ℝ} (h : ∀ ⦃x⦄, x ∈ Ioc 0 1 → x ∈ A → x ∈ B) :
    area.real A ≤ area.real B := by
  have : area A ≤ area B := by
    simp only [area, Measure.restrict_apply' measurableSet_Ioc]
    exact measure_mono fun _ ⟨ha, hx⟩ => ⟨h hx ha,hx⟩
  exact ENNReal.toReal_mono (by finiteness) this

lemma thin {x y : ℝ} (hx : x ∈ Ioc 0 1) (hy : y ∈ Ioc 0 1) (h : g.digit x = g.digit y) :
    dist x y ≤ g.width := by
  obtain ⟨lx,rx⟩ := g.inside hx
  rw [h] at lx rx
  obtain ⟨ly,ry⟩ := g.inside hy
  rw [Real.dist_eq, abs_sub_le_iff, ← g.gap (g.digit y)]
  exact ⟨sub_le_sub rx ly.le,sub_le_sub ry lx.le⟩

lemma accurate {B : Set ℝ} (h : MeasurableSet B) {ε : ℝ} (e : 0 < ε) :
    ∃ δ > 0, ∀ g : Grid, g.width ≤ δ → g.error (g.echo B) B < ε := by
  have fin : area B ≠ ⊤ := by finiteness
  have nz : ENNReal.ofReal (ε/2) ≠ 0 := by positivity
  obtain ⟨K, kin, cp, err₁⟩ := h.exists_isCompact_sdiff_lt fin nz
  obtain ⟨U, sub, op, _, err₂⟩ := h.exists_isOpen_sdiff_lt fin nz
  obtain ⟨δ,p,fit⟩ := cp.exists_cthickening_subset_open op (kin.trans sub)
  refine ⟨δ,p,fun g small => (g.best (g.digit '' (K ∩ Ioc 0 1)) B).trans_lt ?_⟩
  refine lt_of_le_of_lt ((area_mono ?_).trans (measureReal_union_le (B \ K) (U \ B))) ?_
  · rintro x hx (⟨⟨y,⟨yk,hy⟩,he⟩,xn⟩|⟨xb,xn⟩)
    · exact Or.inr ⟨fit (Metric.mem_cthickening_of_dist_le x y δ K yk
        ((g.thin hx hy he.symm).trans small)),xn⟩
    · exact Or.inl ⟨xb,fun xk => xn ⟨x,⟨xk,hx⟩,rfl⟩⟩
  · exact add_halves ε ▸ add_lt_add (ENNReal.toReal_lt_of_lt_ofReal err₁)
      (ENNReal.toReal_lt_of_lt_ofReal err₂)

def front (z : ℝ) : Set g.Cell := {i | g.left i ≤ z}

lemma err_front (z y : ℝ) :
    g.error (g.front z) (Iic y) ≤ 2 * |z-y| + g.width := by
  let a := y - |z-y|
  let b := y + |z-y| + g.width
  have p : 0 ≤ g.width := by unfold width; positivity
  have e : b - a = 2 * |z-y| + g.width := by unfold b a; ring
  refine (area_mono (B := Ioc a b) ?_).trans ?_
  · intro x hx
    change (g.left (g.digit x) ≤ z ∧ ¬ x ≤ y) ∨ (x ≤ y ∧ ¬ g.left (g.digit x) ≤ z) → _
    obtain ⟨l,r⟩ := g.inside hx
    rintro (⟨h,h'⟩ | ⟨h,h'⟩)
    · exact ⟨(sub_le_self _ (abs_nonneg _)).trans_lt (not_le.mp h'),
        r.trans ((sub_le_iff_le_add'.mp (g.gap _).le).trans (add_le_add
          (h.trans (sub_le_iff_le_add'.mp (le_abs_self _))) le_rfl))⟩
    · exact ⟨(sub_le_comm.mp (abs_sub_comm z y ▸ le_abs_self _)).trans_lt
          ((not_le.mp h').trans l),
        h.trans ((le_add_of_nonneg_right (abs_nonneg _)).trans (le_add_of_nonneg_right p))⟩
  · rw [area_real]
    refine (measureReal_mono inter_subset_left measure_Ioc_lt_top.ne).trans ?_
    rw [Real.volume_real_Ioc,e, max_eq_left (by positivity)]
end Grid

end OAI.CategoryTheory.Langlands.Slicing
