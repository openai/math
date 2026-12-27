module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.ChartData
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.ChartProof.Proof

/-!
# Charts on rectangles

Main result: `Chart.R.size_eq`, `Chart.R.comp`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory Set Filter
open scoped Classical

namespace BSD.P2.Primary

open SharedCat

variable {ι : Type}

variable [Fintype ι] {I : Ink ι}
variable {X : Type*} [CompleteLattice X] [MetricSpace X] [LengthLattice X] [CompleteSpace X]
variable {g : Layout I X} {W : ℝ}

namespace Chart.R

variable {tint : Finset I.Color} {B : FreqBox} {C : Chart g W tint B}
variable {x y : X} {s t : Set (Ω ι)}

theorem size_eq (h : C.R x s) :
    size x = size (g.pad tint B) * μ.real s := by
  exact (ChartProof.fact h).1

theorem comp (h : C.R x s) : IsComplemented x := by
  exact (ChartProof.fact h).2

lemma le (h : C.R x s) (k : C.R y t) (e : s ≤ᵐ[μ] t) : x ≤ y := by
  rw [← inf_eq_left]
  apply eq_of_le_of_size_eq inf_le_left
  have hr : C.R (x ⊓ y) s := by
    apply (h.inf k).ae
    filter_upwards [e] with p hp
    exact ⟨fun h ↦ h.1,fun h ↦ ⟨h,hp h⟩⟩
  rw [hr.size_eq, h.size_eq]

lemma eq (h : C.R x s) (k : C.R y t) (e : s =ᵐ[μ] t) : x = y :=
  le_antisymm (h.le k e.le) (k.le h e.ge)

end Chart.R

namespace Layout.Good

variable (hg : g.Good W) {a : Blob I}

include hg

open Chart

lemma simplex_strict_size (ha : a.OK W) {t : ℝ} (ht : 0 ≤ t) :
    size ((g.simplex a).strict t) = size (g.pad a.tint a.B) * simplexVol a.k t := by
  let C := Chart.plain hg ha.usable a.tint a.paint
  rw [(C.R_here_strict ha.nn rfl rfl rfl ht).size_eq]
  congr 1
  let s := {y | t < simplexValue a.k y}
  have e : {p : Ω ι | t < simplexValue a.k p.2} = univ ×ˢ s := by ext; simp [s]
  rw [e, Measure.real, μ, Measure.prod_prod,
      Measure.restrict_apply_univ, Measure.restrict_apply' measurableSet_Icc,
      inter_comm, Real.volume_Ico, sub_zero, ENNReal.ofReal_one, one_mul]
  rfl

lemma simplex_strict_comp (ha : a.OK W) (t : ℝ) :
    IsComplemented ((g.simplex a).strict t) := by
  obtain ht|ht := le_or_gt 0 t
  · exact ((Chart.plain hg ha.usable a.tint a.paint).R_here_strict ha.nn rfl rfl rfl ht).comp
  · have : (g.simplex a).strict t = ⊤ := top_unique <| le_trans
      (le_trans (by simp) (g.simplex_nonneg a 0)) ((g.simplex a).level_le_strict ht)
    rw [this]; exact ⟨⊥,isCompl_top_bot⟩

lemma simplex_level_comp (ha : a.OK W) (t : ℝ) :
    IsComplemented ((g.simplex a).level t) := by
  obtain ht|ht := lt_or_ge 0 t
  · exact ((Chart.plain hg ha.usable a.tint a.paint).R_level ha.nn le_rfl rfl
      (fun _ ↦ false) rfl ht).comp
  · have : (g.simplex a).level t = ⊤ :=
      top_unique (le_trans (by simp [ht]) (g.simplex_nonneg a t))
    rw [this]; exact ⟨⊥,isCompl_top_bot⟩

end Layout.Good
end BSD.P2.Primary

end OAI.NumberTheory.BirchSwinnertonDyer
