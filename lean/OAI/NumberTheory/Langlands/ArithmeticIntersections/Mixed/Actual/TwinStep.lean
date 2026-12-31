module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Actual
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Twin

/-!
# Stage choice with common spectator

Keep the scalar powering witness from `DuoMatches`.
Use also the active tapes built **from this scalar powered tape**:
atlas at width one to initiate an atlas over all widths.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Arith Suite

variable [HaveSun] [PanoramaAPI] {D P : Base} [D.Regular] [Full D.R] {T : PlaceTower}

theorem Actual.twins (hd : Wide D) {r : Reversal D.R P.R} {s : Raw D T} {m : Marking D}
    (hs : Coupled (P := P) r s) (h : Twin s s m)
    {I : Ribbon D.R.B} (hi : I.Valid)
    {K : GField} {a : Hub D.R} {w : ℝ}
    (hw : 0 < w) (ha : a.Works D.pal (.Iic K) 1 w) :
    ∃ x y : Raw D T, x.archive = s.archive ∧ x.physical = s.physical ∧
      Coupled (P := P) r x ∧ Coupled (P := P) r y ∧ Twin x y m ∧
      DuoMatches a K w I x.spindle ∧
      y.spindle.hub 1 = (x.spindle.hub w).atlas I (-Real.log w) := by
  obtain ⟨x,hx,ha,hb,hc,hxp⟩ := Actual.duo hd hs hi hw ha
  let c := -Real.log w
  let y := x.zoom c (I.bun (-c))
  have hy : s.View y := .zoom hx c (hi.neutral _) (by simp [hi.rank])
  have hp := hs.raw.panorama
  refine ⟨x,y,ha,hb,hc,{hs with raw := hp.valid hy},h.both_views hp hx hy,hxp,?_⟩
  have ew : Real.exp c * w = 1 := by simp [c, Real.exp_neg, Real.exp_log hw, hw.ne']
  rw [← ew]
  exact Hub.atlas_eq I x.spindle w c

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
