module

public import OAI.NumberTheory.Langlands.Close
public import OAI.NumberTheory.Langlands.AR.Maps

/-!
# Asymptotic specialization calculus

On the rank closure of finite-degree entries:

* `Approaches.sup`, `.inf`, `.push`, `.pull`, `.unique`, `.le`, `.gap`.
* For push and pull we assume flatness for convenience.

The key point is sublinearity of the specialization defect from the angle
inequality. It gives convergence of normalized directed gaps. We also record
an explicit estimate on the generic gap in terms of **any one** window,
if paying both heights.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AR

open Filter
open scoped Topology

variable {I : Type} {n : I → ℝ} {R : AR n} {X Y : R.C} {v : I} {U V : Sb (R.gen X)}

lemma approximable_iff :
    R.Approximable U ↔ U ∈ closure {V | R.d X V ≠ ⊥} := by
  simp only [Metric.mem_closure_iff, Sb.dist_eq, Set.mem_ofPred_eq, Approximable]

lemma isClosed_approximable (R : AR n) (X : R.C) :
    IsClosed {U : Sb (R.gen X) | R.Approximable U} := by
  simp_rw [approximable_iff]
  exact isClosed_closure

lemma approximable_of_ne_bot (h : R.d X U ≠ ⊥) : R.Approximable U :=
  approximable_iff.mpr (subset_closure h)

lemma approximable_bot (R : AR n) (X : R.C) :
    R.Approximable (⊥ : Sb (R.gen X)) :=
  approximable_of_ne_bot (by simp)

lemma approximable_top (R : AR n) (X : R.C) :
    R.Approximable (⊤ : Sb (R.gen X)) :=
  approximable_of_ne_bot (R.d_top_ne_bot X)

private lemma finite_pair (hU : R.d X U ≠ ⊥) (hV : R.d X V ≠ ⊥) :
    R.d X (U ⊔ V) ≠ ⊥ ∧ R.d X (U ⊓ V) ≠ ⊥ :=
  EReal.add_ne_bot_iff.mp <| ne_bot_of_le_ne_bot (EReal.add_ne_bot_iff.mpr ⟨hU, hV⟩)
    (R.d_super X U V)

namespace Approximable

private lemma pair (hU : R.Approximable U) (hV : R.Approximable V) :
    (U, V) ∈ closure ({Z | R.d X Z ≠ ⊥} ×ˢ {Z | R.d X Z ≠ ⊥}) := by
  rw [closure_prod_eq]
  exact ⟨approximable_iff.mp hU, approximable_iff.mp hV⟩

lemma sup (hU : R.Approximable U) (hV : R.Approximable V) :
    R.Approximable (U ⊔ V) :=
  approximable_iff.mpr (map_mem_closure (x := (U, V)) lipschitz_rk_sup.continuous (hU.pair hV)
    fun _ hp => (finite_pair hp.1 hp.2).1)

lemma inf (hU : R.Approximable U) (hV : R.Approximable V) :
    R.Approximable (U ⊓ V) :=
  approximable_iff.mpr (map_mem_closure (x := (U, V)) lipschitz_rk_inf.continuous (hU.pair hV)
    fun _ hp => (finite_pair hp.1 hp.2).2)

lemma push (hU : R.Approximable U) (h : R.Flat) (f : Mor X Y) :
    R.Approximable ((R.gen.map f).push U) :=
  approximable_iff.mpr (map_mem_closure (Mor.continuous_push _) (approximable_iff.mp hU)
    fun _ hp => ne_bot_of_le_ne_bot hp (h.d_le_push f _))

lemma pull (hU : R.Approximable U) (h : R.Flat) (f : Mor Y X) :
    R.Approximable ((R.gen.map f).pull U) :=
  approximable_iff.mpr (map_mem_closure (Mor.continuous_pull _) (approximable_iff.mp hU)
    fun _ hp => ne_bot_of_le_ne_bot hp (h.d_le_pull f _))

lemma approaches (hU : R.Approximable U) (v : I) :
    R.Approaches v U (R.sp v U) :=
  ⟨hU, .refl _⟩

end Approximable

lemma defect_le_of_bounds {c a b : ℝ} (hc : ∀ W, R.d X W ≤ c)
    (ha : ↑(-a) ≤ R.d X U) (hb : ↑(-b) ≤ R.d X V) (v : I) (s t : ℝ) :
    R.defect v U V s t ≤ (c + c + a + b) / n v := by
  have h := R.angle_defect U V {v} (fun _ => s) (fun _ => t)
  rw [Finset.sum_singleton] at h
  have h' := (add_le_add (add_le_add ha hb) le_rfl).trans (h.trans (add_le_add (hc _) (hc _)))
  simp only [← EReal.coe_add, EReal.coe_le_coe_iff] at h'
  apply (le_div_iff₀ (R.n_pos v)).mpr
  linarith only [h']

lemma Flat.gap_le_of_bounds (hf : R.Flat) {a b : ℝ}
    (ha : ↑(-a) ≤ R.d X U) (hb : ↑(-b) ≤ R.d X V)
    (v : I) {t : ℝ} (ht : 0 < t) :
    gap U V ≤ (gap (R.sp v U 0 t) (R.sp v V 0 t) + (a + b) / n v) / t := by
  have h := defect_le_of_bounds (c := 0) (fun W => by simpa using hf.d_nonpos X W) ha hb v 0 t
  rw [zero_add, zero_add, R.defect_eq_gap, sub_zero, max_eq_left ht.le] at h
  rwa [le_div_iff₀ ht, mul_comm, ← sub_le_iff_le_add']


lemma Approximable.tendsto_defect (hU : R.Approximable U) (hV : R.Approximable V) (v : I) :
    Tendsto (fun t => R.defect v U V 0 t / t) atTop (𝓝 0) := by
  obtain ⟨c, hc⟩ := R.d_bdd X
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨U', hU', hu⟩ := hU (ε / 8) (by positivity)
  obtain ⟨V', hV', hv⟩ := hV (ε / 8) (by positivity)
  rw [← Sb.dist_eq] at hu hv
  let a := -(R.d X U').toReal
  let b := -(R.d X V').toReal
  have ha : ↑(-a) ≤ R.d X U' := by rw [neg_neg, EReal.coe_toReal (R.d_ne_top _ _) hU']
  have hb : ↑(-b) ≤ R.d X V' := by rw [neg_neg, EReal.coe_toReal (R.d_ne_top _ _) hV']
  let C := (c + c + a + b) / n v
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_gt_atTop (C / (ε / 2))]
    with t ht ht'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (R.defect_nonneg ..) ht.le),
    div_lt_iff₀ ht]
  have h : R.defect v U' V' 0 t < t * (ε / 2) :=
    (defect_le_of_bounds hc ha hb ..).trans_lt ((div_lt_iff₀ (by positivity)).mp ht')
  have hsp := (abs_gap_sub_le_dist_add_dist _ _ _ _).trans
    (add_le_add (R.dist_sp v U U' 0 t) (R.dist_sp v V V' 0 t))
  simp only [R.defect_eq_gap, sub_zero, max_eq_left ht.le] at h hsp ⊢
  linarith only [h, (abs_le.mp hsp).1,
    mul_le_mul_of_nonneg_left (abs_le.mp (abs_gap_sub_le_dist_add_dist U V U' V')).2 ht.le,
    mul_lt_mul_of_pos_left (add_lt_add hu hv) ht]

namespace Approaches

variable {x y : Win.Track (R.win v X)}

lemma trans (hu : R.Approaches v U x) (h : Win.Close x y) :
    R.Approaches v U y :=
  ⟨hu.approximable, hu.close.trans h⟩

lemma rk (hu : R.Approaches v U x) :
    Tendsto (fun t => rk (x 0 t) / t) atTop (𝓝 (rk U)) :=
  hu.close.tendsto_rk (R.sp_strict v U).tendsto_rk

lemma rk_eq (hu : R.Approaches v U x) {r} (hx : Win.Strict _ x r) :
    Ranked.rk U = r :=
  tendsto_nhds_unique hu.rk hx.tendsto_rk

lemma gap (hu : R.Approaches v U x) (hv : R.Approaches v V y) :
    Tendsto (fun t => gap (x 0 t) (y 0 t) / t) atTop (𝓝 (gap U V)) := by
  apply hu.close.tendsto_gap hv.close
  have h := tendsto_const_nhds (x := Langlands.gap U V) |>.sub
    (hu.approximable.tendsto_defect hv.approximable v)
  rw [sub_zero] at h
  refine h.congr' ((eventually_gt_atTop 0).mono fun t ht => ?_)
  rw [R.defect_eq_gap, sub_zero, max_eq_left ht.le, sub_div, mul_div_cancel_left₀ _ ht.ne',
    sub_sub_cancel]

lemma dist (hu : R.Approaches v U x) (hv : R.Approaches v V y) :
    Tendsto (fun t => dist (x 0 t) (y 0 t) / t) atTop (𝓝 (dist U V)) := by
  simp only [dist_eq_rdist, rdist, add_div]
  exact (hu.gap hv).add (hv.gap hu)


lemma le (hu : R.Approaches v U x) (hv : R.Approaches v V y) (h : x ≤ y) : U ≤ V := by
  apply gap_eq_zero.mp
  refine tendsto_nhds_unique (hu.gap hv) (tendsto_const_nhds.congr fun _ => ?_)
  rw [gap_eq_zero.mpr (h ..), zero_div]

lemma unique (hu : R.Approaches v U x) (hv : R.Approaches v V x) : U = V :=
  le_antisymm (hu.le hv le_rfl) (hv.le hu le_rfl)

lemma eq_iff (hu : R.Approaches v U x) (hv : R.Approaches v V y) :
    U = V ↔ Win.Close x y :=
  ⟨by rintro rfl; exact hu.close.symm.trans hv.close, fun h => (hu.trans h).unique hv⟩

lemma sup (hu : R.Approaches v U x) (hv : R.Approaches v V y) :
    R.Approaches v (U ⊔ V) (x ⊔ y) where
  approximable := hu.approximable.sup hv.approximable
  close := by
    refine Win.Close.trans ?_ (hu.close.sup hv.close)
    apply Win.Close.symm
    refine Win.close_iff.mpr ((hu.approximable.tendsto_defect hv.approximable v).congr fun t => ?_)
    rw [Pi.sup_apply, Pi.sup_apply, dist_eq_rdist, rdist_of_le (R.le_sp_sup ..), R.defect_eq_sup]


lemma inf (hu : R.Approaches v U x) (hv : R.Approaches v V y) :
    R.Approaches v (U ⊓ V) (x ⊓ y) where
  approximable := hu.approximable.inf hv.approximable
  close := by
    refine Win.Close.trans ?_ (hu.close.inf hv.close)
    refine Win.close_iff.mpr ((hu.approximable.tendsto_defect hv.approximable v).congr fun t => ?_)
    rw [Pi.inf_apply, Pi.inf_apply, dist_eq_rdist, rdist_of_le (R.sp_inf_le ..), R.defect_eq]

lemma push (hu : R.Approaches v U x) (h : R.Flat) (f : Mor X Y) :
    R.Approaches v ((R.gen.map f).push U)
      (fun a b => (((R.win v).map f).seg a b).push (x a b)) where
  approximable := hu.approximable.push h f
  close := by
    have hk : R.Approximable (R.gen.map f).ker := approximable_of_ne_bot (by simp [h.d_ker])
    have hh := (hu.sup (hk.approaches v)).close.push ((R.win v).map f)
    apply Win.close_iff.mpr
    refine hh.tendsto.congr fun _ => ?_
    rw [Pi.sup_apply, Pi.sup_apply, ← R.winAt_map, ← (h.strict f).sp_push le_sup_right,
      (h.strict f).sp_ker, Mor.push_sup, Mor.push_sup]
    simp


lemma pull (hu : R.Approaches v U x) (h : R.Flat) (f : Mor Y X) :
    R.Approaches v ((R.gen.map f).pull U)
      (fun a b => (((R.win v).map f).seg a b).pull (x a b)) where
  approximable := hu.approximable.pull h f
  close := by
    have hk : R.Approximable (R.gen.map f).range := approximable_of_ne_bot (by simp [h.d_range])
    have hh := (hu.inf (hk.approaches v)).close.pull ((R.win v).map f)
    apply Win.close_iff.mpr
    refine hh.tendsto.congr fun _ => ?_
    rw [Pi.inf_apply, Pi.inf_apply, ← R.winAt_map, ← (h.strict f).sp_pull inf_le_right,
      (h.strict f).sp_range, Mor.pull_inf, Mor.pull_inf]
    simp

end Approaches

end OAI.NumberTheory.Langlands.AR
