module

public import OAI.NumberTheory.Langlands.Arrows.Atlas
import OAI.NumberTheory.Langlands.BTIntervalCompleteness
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Atlas: usc and rebate

Apply the manuscript choice of references (overlaps of specializations)
so augmented supermodularity gives exactly the rebate bound by the loss
formula.
-/

public section
namespace OAI.NumberTheory.Langlands.Arrows

open Scene

variable {C : Ac.{0}} {I : Type} {n : I → ℝ}


private theorem rebateAlgebra {x y z w : EReal} {a b c d e : ℝ}
    (h : x + ↑a + (y + ↑b) ≤ z + ↑c + (w + ↑d))
    (k : e + (c + d) ≤ a + b) :
    x + y + ↑e ≤ z + w := by
  rw [add_add_add_comm x, add_add_add_comm z, ← EReal.coe_add, ← EReal.coe_add] at h
  rw [← (EReal.addLECancellable_coe (c + d)).add_le_add_iff_right, add_assoc, ← EReal.coe_add]
  exact le_trans (by gcongr) h

private theorem read_dist {S : Scene C} (g : S.Indicators) {X : C} (u v : Sb (g.gen X)) :
    dist (g.lens.read u) (g.lens.read v) ^ 2 ≤ 2 * (len g.D).sbDist u v := by
  rw [dist_eq_d₂, d₂_sq, Length.sbDist, ← g.rk_read, ← g.rk_read, Lens.read_sup,
    Lens.read_inf, ← rdist_eq, rdist, mul_add]
  have f (u v : Sb (g.gen X)) :
      sqGap (g.lens.read u) (g.lens.read v) ≤ 2 * gap (g.lens.read u) (g.lens.read v) := by
    refine le_trans (sqGap_le_shift _ _ zero_le_one) ?_
    rw [sqGap_of_le, mul_one, zero_add]
    exact (g.lens.read_le_anchor _).trans (shift_mono_left _
      (by simpa using g.lens.anchor_le_read v))
  exact add_le_add (f u v) (f v u)

variable [SolarTheorem]

private theorem rebateLocal {S T : Scene C} [S.IsCone] (R : S.Solar T)
    (g : S.Indicators) (w : T.Windows)
    {X : C} (x y : Sb (g.gen X)) (a b : ℝ) :
    let f := fun u => R.sp g w (X := X) u a b
    let m := f x ⊓ f y
    let h := fun u => R.J (g.lens.read u) ((w.lens a b).read (X := X) m)
    (len w.D).sb m - (len w.D).sb (f (x ⊓ y)) + (h (x ⊔ y) + h (x ⊓ y)) ≤ h x + h y := by
  intro f m h
  have e (u) : h u = (len w.D).sb (f u ⊓ m) + a * (len g.D).sb u :=
    (R.laws g w).loss _ _
  rw [e, e, e, e, inf_eq_right.mpr (show m ≤ f x from inf_le_left),
    inf_eq_right.mpr (show m ≤ f y from inf_le_right)]
  linarith only [
    (len w.D).sb_mono (show f (x ⊓ y) ⊓ m ≤ f (x ⊓ y) from inf_le_left),
    (len w.D).sb_mono (show f (x ⊔ y) ⊓ m ≤ m from inf_le_right),
    congrArg (a * ·) ((len g.D).modular x y)]

theorem atlasProof [WindowTheorem] [IndicatorTheorem] : AtlasTheorem where
  usc A g X u r h := by
    obtain ⟨e, he, k⟩ := A.d_usc X _ (g.isLamp u) r h
    exact ⟨e ^ 2 / 2, by positivity, fun v huv =>
      k _ (g.isLamp v) (by nlinarith [read_dist g u v])⟩
  angle A g w X x y s a b := by
    intro d δ
    let f (v : _) := fun u => A.sp g w v (X := X) u (a v) (b v)
    let z v := ((w v).lens (a v) (b v)).read (X := X) (f v x ⊓ f v y)
    have h := A.augmented (g.isLamp x) (g.isLamp y) s z (fun v =>
      ⟨_, _, Lens.anchor_le_read .., Lens.read_le_anchor ..⟩)
    dsimp only at h
    rw [← g.lens.read_sup, ← g.lens.read_inf] at h
    refine rebateAlgebra h ?_
    simp only [← Finset.sum_add_distrib, ← mul_add]
    exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
      (rebateLocal (A.sun v) g (w v) x y (a v) (b v)) (A.n_pos v).le

end OAI.NumberTheory.Langlands.Arrows
