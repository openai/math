module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExcessAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
public import Mathlib.Analysis.Convex.Slope
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Deg
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window

/-!
# Depth monotonicity in dense arithmetic

* Concavity of reduced degree of any object, as a function of depth.
* Convexity of specialization gap on bundles, using rational excess and density.
-/

public section

noncomputable section

open Set
open scoped OAI.NumberTheory.Langlands.Ac

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

private theorem concave_mid {f : ℝ → ℝ} (h : ∀ r, 0 ≤ r → 0 ≤ f r)
    (hm : ∀ x y, 0 ≤ x → 0 ≤ y → f x + f y ≤ 2 * f ((x+y)/2)) :
    ConcaveOn ℝ (Ici 0) f := by
  refine ⟨convex_Ici _, ?_⟩
  rintro x (hx : 0 ≤ x) y (hy : 0 ≤ y) a b ha hb hab
  obtain rfl : b = 1-a := by linarith
  simp only [smul_eq_mul]
  let g (t : ℝ) := t * f x + (1-t) * f y - f (t*x+(1-t)*y)
  let S := g '' Icc 0 1
  have haS : g a ∈ S := mem_image_of_mem _ ⟨ha, by linarith⟩
  have inn {t : ℝ} (h₁ : 0 ≤ t) (h₂ : t ≤ 1) : 0 ≤ t*x + (1-t)*y :=
    add_nonneg (mul_nonneg h₁ hx) (mul_nonneg (by linarith) hy)
  have bb : BddAbove S := by
    use f x + f y
    rintro _ ⟨t, ⟨ht, ht'⟩, rfl⟩
    unfold g
    nlinarith [h x hx, h y hy, h _ (inn ht ht')]
  have bnd {t} (ht : 0 ≤ t) (ht' : t ≤ 1) : g t ≤ sSup S :=
    le_csSup bb (mem_image_of_mem _ ⟨ht, ht'⟩)
  have : sSup S ≤ sSup S / 2 := by
    apply csSup_le ⟨_, haS⟩
    rintro _ ⟨t, ⟨ht, ht'⟩, rfl⟩
    rcases le_total (2*t) 1 with hl|hr
    · have ht₁ : 0 ≤ 2*t := by linarith
      have mid := hm _ _ hy (inn ht₁ hl)
      rw [show (y + (2*t*x+(1-2*t)*y)) / 2 = t*x + (1-t)*y by ring] at mid
      have bd := bnd ht₁ hl
      unfold g at bd ⊢
      linarith
    · have hu : 0 ≤ 2*t-1 := by linarith
      have hu' : 2*t-1 ≤ 1 := by linarith
      have mid := hm _ _ hx (inn hu hu')
      rw [show (x + ((2*t-1)*x+(1-(2*t-1))*y)) / 2 = t*x + (1-t)*y by ring] at mid
      have bd := bnd hu hu'
      unfold g at bd ⊢
      linarith
  exact sub_nonpos.mp ((le_csSup bb haS).trans (by linarith))

variable {R : Arith}

namespace Place

variable (v : Place R) {a b c d : ℝ} (T : R.C)

private theorem eq_deg_range {X Y Z : R.C} {f : Mor X Y} {g : Mor Y Z}
    (h : ExactA f g) (hg : g.Epic) :
    R.deg Z = R.deg Y - R.deg f.range.obj := by
  have := R.deg_pull_of_epic hg (⊤ : Sb Z)
  rw [Mor.pull_top, R.deg_top, R.deg_top] at this
  rw [h.range, this]; ring


theorem deg_reduce_eq (hab : a ≤ b) :
    R.deg (v.reduce a b T) =
      R.deg (v.shift b T) - R.deg (v.trans a b T).range.obj :=
  eq_deg_range (v.proj_exact hab _) (v.proj_epic _ _ _)

/-- Translation invariance of reduced degree. -/
theorem deg_reduce_translate {t : ℝ} (h : a+t=c) (k : b+t=d) (hab : a ≤ b) :
    R.deg (v.reduce a b T) = R.deg (v.reduce c d T) := by
  have E := v.shift_exact t
  have e := eq_deg_range (E.map_exact (v.proj_exact hab T)) (E.map_epic (v.proj_epic _ _ _))
  rw [← R.deg_push_of_monic (v.shiftMul k T).hom_monic, ← Mor.range_seq,
    v.shift_trans h k hab, (v.shiftMul h T).hom_epic.range_seq, R.deg_iso (v.shiftMul k T),
    v.deg_shift t (v.reduce _ _ _)] at e
  rw [v.deg_reduce_eq T (show c ≤ d by linarith)]
  simpa using e

theorem deg_reduce_monge (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    R.deg (v.reduce a d T) + R.deg (v.reduce b c T) ≤
    R.deg (v.reduce a c T) + R.deg (v.reduce b d T) := by
  have hac := hab.trans hbc
  rw [v.deg_reduce_eq T (hac.trans hcd), v.deg_reduce_eq T hbc,
    v.deg_reduce_eq T hac, v.deg_reduce_eq T (hbc.trans hcd),
    ← v.trans_seq_trans hac hcd, ← v.trans_seq_trans hbc hcd,
    Mor.range_seq, Mor.range_seq, R.deg_push, R.deg_push]
  have hle : (v.trans a c T).range ≤ (v.trans b c T).range := by
    rw [← v.trans_seq_trans hab hbc]
    apply Mor.range_seq_le
  have h := R.deg_nonneg ((v.proj a c T).push
    ((v.trans b c T).range ⊓ (v.trans c d T).ker)).obj
  rw [R.deg_push, ← (v.proj_exact hac T).range,
    inf_comm _ (v.trans a c T).range, ← inf_assoc, inf_eq_left.mpr hle] at h
  linarith

/-- Concavity of reduced degree as a function of depth. -/
theorem concave_deg_reduce :
    ConcaveOn ℝ (Ici 0) (fun r => R.deg (v.reduce 0 r T)) := by
  apply concave_mid (fun _ _ => R.deg_nonneg _)
  intro x y hx hy
  wlog h : y ≤ x generalizing x y
  · rw [add_comm x y, add_comm (R.deg (v.reduce 0 x T))]
    exact this _ _ hy hx (not_le.mp h).le
  let t := (x-y)/2
  let m := (x+y)/2
  have hy' : y+t=m := by unfold t m; ring
  have hm : m+t=x := by unfold t m; ring
  have ht : 0 ≤ t := by unfold t; linarith
  have htm : t ≤ m := by linarith
  have e := v.deg_reduce_monge T ht htm (show m ≤ x by linarith)
  rw [← v.deg_reduce_translate T (zero_add _) hy' hy,
    ← v.deg_reduce_translate T (zero_add _) hm (ht.trans htm)] at e
  simpa only [two_mul] using e

end Place
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization

variable {R : Arith} {v : Place R} (s : Specialization v) [s.Good] {A : R.Bundle}

theorem gap_formula [Excess R] {X Y : A.Cut} (hx : A.Rational X) (hy : A.Rational Y) (a b : ℝ) :
    gap (s.sp a b A X) (s.sp a b A Y) =
      v.weight * width a b * gap X Y - R.deg (v.reduce a b (A.defect A (aid _) X Y)) := by
  have he := congrArg (fun x => v.weight * x)
    (s.excessMap_eq_len a b (aid _) hx hy)
  rw [excessMap_aid, excess, mul_sub, Place.len, mul_div_cancel₀ _ v.weight_pos.ne',
    Place.len, mul_div_cancel₀ _ v.weight_pos.ne'] at he
  rw [gap, gap, rk_sp, ← he, rk_sb]
  change _ = _ - (_ - _ * (_ * Ranked.rk (X ⊓ Y)))
  ring

variable [Excess R] [IsDense R]

theorem convexOn_gap (X Y : A.Cut) :
    ConvexOn ℝ (Ici 0) (fun r => gap (s.sp 0 r A X) (s.sp 0 r A Y)) := by
  have hcont (r) : Continuous (fun z : A.Cut × A.Cut =>
      gap (s.sp 0 r A z.1) (s.sp 0 r A z.2)) :=
    continuous_gap.comp (((s.continuous_sp 0 r A).comp continuous_fst).prodMk
      ((s.continuous_sp 0 r A).comp continuous_snd))
  refine ⟨convex_Ici _, ?_⟩
  intro r hr r' hr' a b ha hb hab
  refine closure_minimal ?_ (isClosed_le (hcont _) (((hcont r).const_smul a).add
    ((hcont r').const_smul b))) ((A.dense.prod A.dense) (X,Y))
  · rintro ⟨X,Y⟩ ⟨hx,hy⟩
    simp only [mem_ofPred_eq, Pi.add_apply, Pi.smul_apply]
    change A.Rational X at hx
    change A.Rational Y at hy
    have hr'' := (convex_Ici (𝕜 := ℝ) (0 : ℝ)) hr hr' ha hb hab
    rw [s.gap_formula hx hy, s.gap_formula hx hy, s.gap_formula hx hy]
    simp only [width, sub_zero, max_eq_left (mem_Ici.mp hr), max_eq_left (mem_Ici.mp hr'),
      max_eq_left (mem_Ici.mp hr'')]
    have h := (v.concave_deg_reduce (A.defect A (aid _) X Y)).2 hr hr' ha hb hab
    simp only [smul_eq_mul] at h ⊢
    linarith

theorem monotoneOn_gap (X Y : A.Cut) :
    MonotoneOn (fun r => gap (s.sp 0 r A X) (s.sp 0 r A Y) / r) (Ioi 0) := by
  have h0 : gap (s.sp 0 0 A X) (s.sp 0 0 A Y) = 0 :=
    le_antisymm (by simpa [width] using s.gap_sp_le 0 0 A X Y) (gap_nonneg ..)
  intro x hx y hy hxy
  rw [mem_Ioi] at hx hy
  simpa only [h0, sub_zero] using
    (s.convexOn_gap X Y).secant_mono (mem_Ici.mpr le_rfl) hx.le hy.le hx.ne' hy.ne' hxy

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization

