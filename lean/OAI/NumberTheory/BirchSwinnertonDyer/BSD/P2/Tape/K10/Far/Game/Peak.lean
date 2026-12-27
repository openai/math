module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.K10.Far.Lift
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology _root_.CategoryTheory CategoryTheory MonoidalCategory
open scoped NNReal

namespace BSD.P2.Tape.K10.Far
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H SharedCat BSD.H.Bundles

variable {A : Arith} {X : A.C} [Shifts A] [H.Good A]

namespace Game

variable [Bundle X] (d : Arena X)

open intervalIntegral

/-- Integrated error estimate. -/
def Area (g f : Game X) (e S : ℝ) : Prop :=
  ∀ l u : ℝ, l ≤ u →
    (∫ x in l..u, max (f.value d x - g.value d x - e) 0) ≤ mass X * S

@[fun_prop] lemma value_cont (g : Game X) : Continuous (g.value d) := (g.lip d).continuous

lemma area_refl (g : Game X) {e : ℝ} (he : 0 ≤ e) : Area d g g e 0 := by
  intro l u le
  simp [he]

variable {d} {g f : Game X} {e S : ℝ}

lemma Area.trans {k : Game X} {e' S' : ℝ} (h : Area d g f e S) (h' : Area d f k e' S') :
    Area d g k (e+e') (S+S') := by
  intro l u le
  rw [mul_add]
  refine le_trans ?_ (add_le_add (h l u le) (h' l u le))
  rw [← integral_add]
  · refine integral_mono_on le
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) ?_
    intro x _
    exact max_le ((le_of_eq (by ring)).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
      (add_nonneg (le_max_right ..) (le_max_right ..))
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- Recover uniform bound by integrating the triangle under a peak. -/
lemma Area.peak (h : Area d g f e S) (hs : 0 ≤ S) (w : ℝ) :
    f.value d w ≤ g.value d w + e + mass X * √S := by
  let V x := f.value d x - g.value d x - e
  have vc : Continuous V := by unfold V; fun_prop
  suffices V w ≤ mass X * √S by unfold V at this; linarith only [this]
  refine ge_of_tendsto
    ((tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (√S)) tendsto_id).const_mul _) ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : √S < r)
  have pos := (Real.sqrt_nonneg S).trans_lt hr
  have p : (2 * V w - r * mass X) * r ≤ mass X * S := by
    refine le_trans ?_ (h (w-r) (w+r) (by linarith only [pos]))
    calc
      _ = ∫ _x in w-r..w, 2 * V w - r * mass X := by
        rw [integral_const, smul_eq_mul]; ring
      _ ≤ ∫ x in w-r..w, V x + V (x+r) := by
        refine integral_mono_on (sub_le_self _ pos.le) intervalIntegrable_const
          (Continuous.intervalIntegrable (by fun_prop) _ _) ?_
        rintro x ⟨lo,hi⟩
        have a (k : Game X) := k.value_bounds d x (sub_nonneg.mpr hi)
        have b (k : Game X) := k.value_bounds d w (sub_nonneg.mpr (sub_le_iff_le_add.mp lo))
        simp only [add_sub_cancel] at a b
        unfold V
        linarith only [(a g).1, (a f).2, (b g).2, (b f).1]
      _ = ∫ x in w-r..w+r, V x := by
        rw [integral_add, integral_comp_add_right, sub_add_cancel, integral_add_adjacent_intervals]
        all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
      _ ≤ _ := integral_mono_on (by linarith only [pos])
        (vc.intervalIntegrable _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)
        (fun x _ => le_max_left ..)
  change V w ≤ mass X * r
  refine le_of_mul_le_mul_right ?_ pos
  linarith only [p, mul_le_mul_of_nonneg_left
    (show S ≤ r^2 by rw [← Real.sq_sqrt hs]; gcongr) (mass_nonneg X)]

private lemma area_of_diff {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ w, f.value d w - g.value d w - e ≤
      g.value d (w+b) + g.value d (w-b) - 2 * g.value d w) :
    Area d g f e (b^2) := by
  let D x := g.value d x - g.value d (x-b)
  have dc : Continuous D := by unfold D; fun_prop
  have bd x : 0 ≤ D x ∧ D x ≤ b * mass X := by
    simpa [D] using g.value_bounds d (x-b) hb
  intro l u le
  calc
    _ ≤ ∫ x in l..u, D (x+b) - D x := by
      refine integral_mono_on le (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _) fun x _ => ?_
      have k := g.wins_great d x
      have cv := g.dist_le k.toAllows k.toAllows x b
      rw [dist_self, mul_zero, k.eq] at cv
      simp only [D, add_sub_cancel_right]
      exact max_le (by linarith only [h x]) (by linarith only [cv])
    _ = (∫ x in u..u+b, D x) - ∫ x in l..l+b, D x := by
      rw [integral_sub, integral_comp_add_right, sub_eq_sub_iff_add_eq_add,
        add_comm, add_comm (∫ x in u..u+b, D x),
        integral_add_adjacent_intervals, integral_add_adjacent_intervals]
      all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
    _ ≤ (∫ _x in u..u+b, b * mass X) - 0 := by
      exact sub_le_sub
        (integral_mono_on (le_add_of_nonneg_right hb) (dc.intervalIntegrable _ _)
          intervalIntegrable_const fun x _ => (bd x).2)
        (integral_nonneg (le_add_of_nonneg_right hb) fun x _ => (bd x).1)
    _ = _ := by rw [integral_const, smul_eq_mul]; ring

private lemma finite_net (g : Game X) (d : Arena X) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : Set (Cut X), N.Finite ∧ (∀ x ∈ N, Rational x) ∧
      ∀ w, ∃ x ∈ N, dist (g.great d w) x < δ := by
  let r w := size (g.great d w)
  have hc : IsCompact (closure (Set.range r)) := by
    refine isCompact_Icc.of_isClosed_subset isClosed_closure
      (closure_minimal (t := Set.Icc 0 (mass X)) ?_ isClosed_Icc)
    rintro _ ⟨w,rfl⟩
    exact ⟨size_nonneg _, size_cut_le _⟩
  obtain ⟨T, h⟩ := hc.elim_finite_subcover (fun w => Metric.ball (r w) δ)
    (fun _ => Metric.isOpen_ball) fun a ha => by
      obtain ⟨_,⟨w,rfl⟩,lt⟩ := Metric.mem_closure_iff.mp ha δ hδ
      exact Set.mem_iUnion.mpr ⟨w,lt⟩
  refine ⟨_, T.finite_toSet.image (g.great d), ?_, fun w => ?_⟩
  · rintro _ ⟨w,_,rfl⟩; exact (g.wins_great d w).rat
  · obtain ⟨u,mem,lt⟩ := Set.mem_iUnion₂.mp (h (subset_closure (Set.mem_range_self w)))
    refine ⟨_,⟨u,mem,rfl⟩,?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at lt
    rw [LengthLattice.dist_eq]
    rcases le_total w u with h|h
    · rw [sup_eq_right.mpr (g.great_mono d h), inf_eq_left.mpr (g.great_mono d h)]
      exact lt.2
    · rw [sup_eq_left.mpr (g.great_mono d h), inf_eq_right.mpr (g.great_mono d h)]
      exact lt.1

/-- Find a finite net *before* selecting the new fees. Controlling
the change in score there, with Lipschitz error away from the net,
suffices to control the integrated change in maxima. -/
lemma net (g : Game X) (d : Arena X) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : Set (Cut X), N.Finite ∧ (∀ x ∈ N, Rational x) ∧
      ∀ (f : Game X) (b e ε : ℝ), 0 ≤ b → e + b * δ ≤ ε →
        (∀ w x, Rational x → ∀ y ∈ N,
          f.score w x - g.score w x ≤ e + b * dist x y) →
        Area d g f ε (b^2) := by
  obtain ⟨N, fin, rat, approx⟩ := g.finite_net d hδ
  refine ⟨N,fin,rat, fun f b e ε hb le bd => area_of_diff hb fun w => ?_⟩
  obtain ⟨y,my,dy⟩ := approx w
  have a := f.wins_great d w
  have c := g.wins_great d w
  linarith only [a.eq, c.eq, g.dist_le a.toAllows c.toAllows w b, le, bd w _ a.rat y my,
    mul_le_mul_of_nonneg_left ((dist_triangle (f.great d w) _ y).trans
      (add_le_add le_rfl dy.le)) hb]

end Game
end BSD.P2.Tape.K10.Far

end OAI.NumberTheory.BirchSwinnertonDyer
