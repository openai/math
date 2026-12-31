module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Arc.ArcBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ReadSeam

/-!
# Obtaining a subgrade simulation by using a window prefix
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open MeasureTheory
open scoped Ac

variable {C : Ac.{0}} [Tensor C] {S : WireSys C}

namespace Arc

variable {T : NNReal → C} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {j : Arc S T Ω} {w : NNReal} {a b : Ω → ℝ} {p q : Ω → WinRead S}

/-- Given a simulation of a window, obtain one on an initial segment. -/
theorem Walk.onPrefix (W : j.Walk μ w 0 b p)
    (h : j.Ready μ w b) (ha : Earlier a b)
    (seam : ∀ z, Nonempty (WinRead.Seam (p z) (q z) (a z))) :
    Nonempty (j.Walk μ w a b q) := by
  let S' (z) := Classical.choice (seam z)
  have den (X) {c} (hc : Earlier c b) :
      W.rel (j.den w c X) (fun z => (p z).mark (c z) X) := by
    simpa only [Pi.zero_apply, sub_zero] using W.mark X hc.nonneg hc
  have cut {X} (x : S.pred X) :
      W.rel (j.wCut w b x) (fun z => (p z).sp x) := by
    rw [← h.gCut_zero]; exact W.cut x
  refine ⟨{
    rel := fun {X} x y => W.rel x (fun z => (S' z).up (y z)) ∧ x ≤ j.den w a X
    lower := fun h => W.lower h.1
    upper := fun h => h.2
    integrable := by
      intro X x y h
      simpa only [WinRead.Seam.rank] using W.integrable h.1
    rank := by
      intro X x y h
      simpa only [WinRead.Seam.rank] using W.rank h.1
    cut := by
      intro X x
      simp only [WinRead.Seam.sp]
      exact ⟨W.inf (cut x) (den X ha), inf_le_right⟩
    mark := by
      intro X c hac hc
      have u := (h.earlier hc).den_le (a := a) { ha with le := hac } X
      have r := W.inf (den X hc) (den X ha)
      rw [inf_eq_left.mpr u] at r
      simp only [WinRead.Seam.mark, add_sub_cancel]
      exact ⟨r,u⟩
    bot := by
      intro X
      simp only [WinRead.Seam.bot]
      exact ⟨W.bot _,h.den_le ha X⟩
    top := by
      intro X
      simp only [WinRead.Seam.top]
      exact ⟨den X ha, le_rfl⟩
    sup := by
      intro _ _ _ _ _ r s
      simp only [WinRead.Seam.sup]
      exact ⟨W.sup r.1 s.1, sup_le r.2 s.2⟩
    inf := by
      intro _ _ _ _ _ r s
      simp only [WinRead.Seam.inf]
      exact ⟨W.inf r.1 s.1, inf_le_of_left_le r.2⟩
    map := by
      intro X Y f x y r
      simp only [WinRead.Seam.map]
      exact ⟨W.map f r.1,
        sup_le ((S.map_mono _ r.2).trans (j.map_den w a f)) (h.den_le ha Y)⟩
    pre := by
      intro X Y f x y r
      simp only [WinRead.Seam.pre]
      have u := W.pre f r.1
      rw [h.den_zero, inf_top_eq] at u
      exact ⟨W.inf u (den X ha), inf_le_right⟩ }⟩

end Arc
end OAI.NumberTheory.Langlands.FundamentalCurve
