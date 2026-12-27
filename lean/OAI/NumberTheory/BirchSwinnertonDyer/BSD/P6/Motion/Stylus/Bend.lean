module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Curve
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Ibis.Nib

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion
open CategoryTheory P3.Vol

namespace Stylus

variable {C : Type*} [Category C] [Preadditive C] [Linear ℝ C] [CostCat C]
variable {J : Type}

abbrev loss (O : Stylus J) (fee : ℝ) (j : J) := fee * ((O.order j : ℝ) + 1)

structure Roll (W : C) (O : Stylus J) where
  fee : ℝ
  nonneg : 0 ≤ fee
  mix (j : J) (s t a b : O.Ix j) : ℝ
  bound (j s t a b) : |mix j s t a b| ≤ 1
  works (j s t) {f : Series W W} (hf : IsEntire f) :
    Real.exp (-O.loss fee j) • O.block j f s t =
      ∑ a, ∑ b, mix j s t a b • O.flat.block j f a b

open Ibis in
theorem roll [CostLinear ℝ C] (O : Stylus J) (W : C) : Nonempty (Roll W O) := by
  let g (w : ℂ) := if O.bend then Chart.g 1 w else w
  have hg : Hol g := by
    cases he : O.bend
    · simpa [g,he] using (show Hol (fun w => w) from fun _ _ => analyticAt_id)
    · simpa [g,he] using (show Hol (Chart.g 1) from fun _ hw => Chart.analyticAt_g _ hw)
  have hg0 : g 0 = 0 := by simp [g, Chart.g_zero]
  obtain ⟨c,hc,hb⟩ := feed_half hg
  refine ⟨⟨c,hc,fun j s t a b => Real.exp (-O.loss c j) * feed g s t a b,?_,?_⟩⟩
  · intro j s t a b
    rw [abs_mul, abs_of_pos (Real.exp_pos _), Real.exp_neg,
      inv_mul_le_iff₀ (Real.exp_pos _), mul_one]
    exact (hb ..).trans (Real.exp_le_exp.mpr (by unfold loss; gcongr; simp))
  · intro j s t f hf
    change _ • quill (traj (O.x j) false ∘ g) _ f s t = _
    rw [quill_replot (hol_traj (O.x j) false) hf hg.zero hg0 (hol_traj (O.x j) O.bend)]
    simp only [Finset.smul_sum, mul_smul]
    rfl

end Stylus

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion
