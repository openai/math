module
public import OAI.NumberTheory.EllipticRank.Bisq.Fife.Spot
public import OAI.NumberTheory.EllipticRank.Oscillator.Clay.Horn
public import OAI.NumberTheory.RankCircuits.NSA.Extrema

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Bisque
open Square Igneous NSA Growth ScaleSeq HX HX.Obj Archive Tally
set_option synthInstance.maxSize 4096

variable {z : Archive}
open Igneous.Radio Ramp
open scoped Rack

variable {I : NSA.Obj.{0}} [HFinite I] [Nonempty I] [Testable I]

open Classical in
theorem touch_fee (p : HPerm I) :
    (ravg fun i => if p i = i then 0 else (1 : topS.R)) = topS.res (touched p) := by
  let v : I ⟶ᵢ ℝˢ := ★(fun i => if p i ≠ i then 1 else 0)
  have e : heval (HDist.measure (HDist.unif I)) v = touched p := by
    standardize
    let := Fintype.ofFinite I
    rw [FProb.eval_uniform, ← Finset.sum_filter]
    simp [Nat.card_eq_fintype_card,Fintype.card_subtype]
  have w := reval_approx (g:=v) (f:=fun i => if p i = i then 0 else (1 : topS.R))
    (HDist.measure (HDist.unif I)) (by legal) (fun i => by
      rw [show v i = if p i = i then 0 else 1 by standardize; simp]
      split <;> rtrop)
  rw [e] at w
  unfold ravg rexpect
  rtrop

theorem sparse (f : I → topS.R) (p : HPerm I) (t : topS.Tiny (touched p))
    (off : ∀ i, p i = i → f i ≤ 0) (l : Legal f := by legal) :
    ravg f ≤ 0 := by
  obtain ⟨j,w⟩ := l.exists_max
  rw [← mul_zero (f j), ← show topS.res (touched p) = 0 by rtrop, ← touch_fee]
  focus_sum
  intro i
  split
  · rw [mul_zero]; exact off i ‹_›
  · rw [mul_one]; exact w i

theorem Spot.click [z.Paver] [z.Ukulele] [z.PaverOK] (x : Spot z)
    {p} (t : topS.Tiny (touched p)) :
    action z p x.play = x.play := by
  have e : (x.shift p).play = x.play := by
    rw [← Arena.Pt.d_eq_zero, ← sq_eq_zero_iff]
    apply le_antisymm _ (sq_nonneg _)
    rw [Spot.d]
    refine sparse _ p t ?_
    intro i h
    change (x.grain (p i)).valPt.d _ ^2 ≤ _
    rw [h,Arena.Pt.d_self]
    norm_num
  exact (congrArg _ e.symm).trans (x.act_shift p)
