module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.CellsMemo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.ReflectDecay

/-!
# Temporal frequency thresholds

Tools for detecting the seams in leakage.

* Elementary linear properties of ceilings and floors. No regularity
  is built into `Dim`, `Loud`; they're most useful on L² fields of
  at most polynomial size. The subpower slack simplifies closure and
  coefficient estimates.
* The eclipsing tool is the elliptic half of slicing. It has good
  temporal cutting properties and preserves our conormal regularity.
  For instance it is essentially the identity on lower bandwidths
  (even the broad boot widths).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak

set_option autoImplicit false

@[expose] public section
noncomputable section

open Years RM Ultra Micro

variable [Request] [Design] [Scene]

/-- Properties of the elliptic cutter. -/
class PitchAPI [Pace] : Prop where
  deep [Span] [GoodSpan] (u : Slide) : Deep (eclipse u)
  bound [Span] [GoodSpan] (u : Slide) :
    OMB faint 1 1 (eclipse u) 1
  temp_bound [Span] [GoodSpan] (u : Slide) (s : ℝ) :
    OMB faint (temp s) (temp s) (eclipse u) 1
  motif [Span] [GoodSpan] (u : Slide) {x : Hy EllField} (hx : Motif 8 x) :
    Motif 8 (eclipse u x)

  adj [Span] [GoodSpan] (u : Slide) :
    Ev ((eclipse u)† = eclipse u)

  dim [Span] [GoodSpan] (u : Slide) {i : HPane} {x : Hy EllField}
      (hx : OBall coarse 1 x 1) (ha : Around x i) :
    Dim (seam u (mark i)) (eclipse u x)
  loud [Span] [GoodSpan] (u : Slide) {i : HPane} {x : Hy EllField}
      (hx : OBall coarse 1 x 1) (ha : Around x i) :
    Loud (seam u (mark i)) (x - eclipse u x)
  low [Span] [GoodSpan] {u : Slide} {i : HPane} {l p : Hy ℝ} {x : Hy EllField}
      (hb : Bw l p x) (hp : p ≺[faint] seam u (mark i)) (ha : Around x i) :
    Moot (x - eclipse u x)

  weight {x : Hy EllField} (hx : Motif 8 x) :
    Motif 8 (MatOp.weight (temp (-1)) x)

namespace Dim

variable {I : Type} {r s : Hy ℝ} {x y : Hy (CField I)}

theorem congr (hx : Dim r x) (h : Ev (x = y)) : Dim r y :=
  fun q hq => (hx q hq).congr (h.mono fun e => congrArg _ e)

theorem mono (hx : Dim r x) (h : r ≲[faint] s) : Dim s x :=
  fun q hq => hx q (fun c => hq (c.trans h))

theorem zero : Dim r (0 : Hy (CField I)) := by
  intro q _
  simp only [map_zero]
  exact .zero

theorem add (hx : Dim r x) (hy : Dim r y) : Dim r (x + y) := by
  intro q hq
  simp only [map_add]
  exact (hx q hq).add (hy q hq)

theorem sub (hx : Dim r x) (hy : Dim r y) : Dim r (x - y) := by
  intro q hq
  simp only [map_sub]
  exact (hx q hq).sub (hy q hq)

theorem smul (hx : Dim r x) {c : Hy ℂ} (hc : ‖c‖ ≲[coarse] 1) : Dim r (c • x) := by
  intro q hq
  simpa only [map_smul, one_mul] using (hx q hq).smul hc

theorem of_moot (hx : Moot x) : Dim r x := by
  intro q hq
  refine hx.dom fun i => ?_
  simp only [Wt.one_apply, one_mul]
  refine .of_le (.of_forall (norm_nonneg _)) (.of_forall ?_)
  intro
  rw [projOp_apply]
  split <;> simp

end Dim

namespace Loud

variable {I : Type} {r s : Hy ℝ} {x y : Hy (CField I)}

theorem congr (hx : Loud r x) (h : Ev (x = y)) : Loud r y :=
  fun q hq => (hx q hq).congr (h.mono fun e => congrArg _ e)

theorem mono (hx : Loud r x) (h : s ≲[faint] r) : Loud s x :=
  fun q hq => hx q (fun c => hq (h.trans c))

theorem zero : Loud r (0 : Hy (CField I)) := by
  intro q _
  simp only [map_zero]
  exact .zero

theorem add (hx : Loud r x) (hy : Loud r y) : Loud r (x + y) := by
  intro q hq
  simp only [map_add]
  exact (hx q hq).add (hy q hq)

theorem sub (hx : Loud r x) (hy : Loud r y) : Loud r (x - y) := by
  intro q hq
  simp only [map_sub]
  exact (hx q hq).sub (hy q hq)

theorem smul (hx : Loud r x) {c : Hy ℂ} (hc : ‖c‖ ≲[coarse] 1) : Loud r (c • x) := by
  intro q hq
  simpa only [map_smul, one_mul] using (hx q hq).smul hc

theorem of_moot (hx : Moot x) : Loud r x := by
  intro q hq
  refine hx.dom fun i => ?_
  simp only [Wt.one_apply, one_mul]
  refine .of_le (.of_forall (norm_nonneg _)) (.of_forall ?_)
  intro
  rw [projOp_apply]
  split <;> simp

end Loud

class DimAPI : Prop where
  /-- Separation. -/
  gap {I : Type} [Fintype I] {p r : Hy ℝ} {x y : Hy (CField I)}
      (hx : Dim p x) (hy : Loud r y) (h : p ≺[faint] r)
      (ax : OBall coarse 1 x 1) (ay : OBall coarse 1 y 1) :
    ‖pair x y‖ ≺[coarse] 1

  of_bw {I : Type} [Fintype I] {l p : Hy ℝ} {x : Hy (CField I)}
      (hx : Bw l p x) : Dim p x

  /-- Transfer temporal powers on fields with a ceiling.
  Give any polynomial bound with a little extra regularity.
  The floor on A allows for the negligible exceptions. -/
  dim_temp {I : Type} [Fintype I] {p A : Hy ℝ} {x : Hy (CField I)} {s t u : ℝ}
      (hx : Dim p x) (hp : 1 ≲[faint] p) (hp' : p ≲[coarse] 1)
      (ax : OBall faint (temp s) x A) (ha : 1 ≲[coarse] A)
      (hs : s ≤ t) (hu : t < u) (hu' : OBall coarse (temp u) x 1) :
    OBall faint (temp t) x (|p| ^ (t - s) * A)

  /-- On loud fields, no extra regularity is needed. -/
  loud_temp {I : Type} [Fintype I] {p A : Hy ℝ} {x : Hy (CField I)} {s t : ℝ}
      (hx : Loud p x) (hp : 1 ≲[faint] p) (hp' : p ≲[coarse] 1)
      (ax : OBall faint (temp s) x A) (ha : 1 ≲[coarse] A) (hs : t ≤ s) :
    OBall faint (temp t) x (|p| ^ (t - s) * A)

  dim_cbar {I : Type} [Fintype I] [Swap I] {p : Hy ℝ} {x : Hy (CField I)}
      (hx : Dim p x) : Dim p (cbar x)
  loud_cbar {I : Type} [Fintype I] [Swap I] {p : Hy ℝ} {x : Hy (CField I)}
      (hx : Loud p x) : Loud p (cbar x)

  dim_op {I J : Type} [Fintype I] [Fintype J]
      {p : Hy ℝ} {x : Hy (CField I)} (hx : Dim p x) (ax : OBall coarse 1 x 1)
      {T : Hy (COp I J)} (hb : OMB coarse 1 1 T 1)
      (ht : Ev (∀ j i, T.get j i ≠ 0 → |tau j.1.1| = |tau i.1.1|)) :
    Dim p (T x)

  loud_op {I J : Type} [Fintype I] [Fintype J]
      {p : Hy ℝ} {x : Hy (CField I)} (hx : Loud p x) (ax : OBall coarse 1 x 1)
      {T : Hy (COp I J)} (hb : OMB coarse 1 1 T 1)
      (ht : Ev (∀ j i, T.get j i ≠ 0 → |tau j.1.1| = |tau i.1.1|)) :
    Loud p (T x)

namespace Dim
export DimAPI (of_bw gap dim_temp dim_cbar dim_op)
end Dim

namespace Loud
export DimAPI (loud_temp loud_cbar loud_op)
end Loud

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak
