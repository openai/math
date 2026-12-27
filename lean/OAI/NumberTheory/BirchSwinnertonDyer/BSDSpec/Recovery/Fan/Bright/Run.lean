module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Fan.Fast
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Fan.Strip

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Fan

open MeasureTheory Complex Filter Set FP
open scoped Real Topology

theorem Bright.fan {α : Type} [Code α] {g : α → ℂ → ℂ} {r t : α → ℝ}
    (hg : Bright g) (hr : AR r) (ht : AR t)
    (hb : ∃ b : α → ℕ, F b ∧ ∀ x, |r x| + |t x| ≤ b x) :
    Bright (fun x => Fan.fan (r x) (t x) (g x)) := by
  obtain ⟨b,hb,h⟩ := hb
  obtain ⟨n,hn,hn'⟩ := hg.bound
  refine ⟨fun x => (enhance ..).diff (hg.diff x), ⟨n,hn,fun x z hz => ?_⟩, ?_⟩
  · simpa using (enhance (r x) (t x)).norm_le (hg.diff x).continuous z
      (fun _ _ => hn' x _ (by simpa using hz))
  intro γ _ a v ha hv
  unfold Fan.fan
  simp_rw [show ∀ r u : ℝ, r*(2*u-1)=2*r*u + -r by intros; ring]
  refine quad_strip
    (g := fun y z => exp (-I*z*t (a y)) * g (a y) (I*v y + I*z))
    (c := fun y => -r (a y)) (d := fun y => 2*r (a y))
    ?_ (b := fun y => b (a y) + n (a y))
    (by with_reducible_and_instances fun_prop) ?_ ((hr.comp ha).neg)
    (by with_reducible_and_instances fun_prop) ?_
  · intro β _ a' u ha' hu
    refine AF.mul (AF.expC (by with_reducible_and_instances fun_prop)
      (F.const 0) (fun _ => by simp)) ?_
    simp_rw [← mul_add, ← ofReal_add]
    exact hg.eval (ha.comp ha') ((hv.comp ha').add hu)
  · intro y z hz
    have hd := hg.diff (a y)
    refine ⟨by fun_prop, ?_⟩
    rw [norm_mul, norm_exp, Nat.cast_add, Real.exp_add]
    refine mul_le_mul (Real.exp_le_exp.mpr ?_) (hn' _ _ (by simpa using hz))
      (norm_nonneg _) (Real.exp_pos _).le
    have ht' : |t (a y)| ≤ b (a y) := (le_add_of_nonneg_left (abs_nonneg _)).trans (h _)
    suffices z.im * t (a y) ≤ b (a y) by simpa
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hz.trans (by norm_num))).trans ht'
  · refine ⟨fun y => 2 * b (a y), by with_reducible_and_instances fun_prop, fun y => ?_⟩
    simpa [abs_mul] using (le_add_of_nonneg_right (abs_nonneg _)).trans (h (a y))

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Fan
