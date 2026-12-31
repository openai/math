module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.RealizationScreenBands
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Plate
import OAI.NumberTheory.Langlands.InkBand
import OAI.NumberTheory.Langlands.FinPlace.PrimeWeight

/-! # A shot is a candidate -/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First

open ArithmeticGeometry.Langlands
open OrdFrame

lemma Case.gauge_precision {o : OrdFrame} (c : Case o) (p : Nat.Primes) (H : ℝ) :
    Band.Precision c.b p H (c.gauge p H) :=
  ⟨ppow_pure p _, (lt_add_one _).trans_le (le_max_left ..)⟩

lemma sector_two (F : GField) : Nonempty (AbovePrime F two) := by
  by_contra! e
  have := FinPlace.sum_weight_abovePrime F two
  simp at this

variable [Fire] [BoxBranchAPI]
  {o : OrdFrame} {B : Base} {T : PlaceTower} {C : GField → ℝ}
  {N : Sky o.kit B.R} [B.Regular] [N.Good] [N.Grouped] [B.R.Grouping] [B.R.GroupingEval]
  (P : Plate N T C)
  {n : ℕ} (b : Bin (T.K n)) (m : o.Axes) (w : o.Width)

lemma Plate.candidate (hw : b.h * Real.log 2 < w.w) :
    Band.Candidate (views T n) (cameras P.screen n) b m w
      (P.screen.shot ⟨⟨_,b,m,w⟩,hw⟩) := by
  let c : Case o := ⟨_,b,m,w⟩
  let i : Label P.dial.P := ⟨c,hw⟩
  obtain ⟨z,e⟩ := P.on.image i trivial (c.narrow_iff.mp hw).le
  obtain ⟨v⟩ := sector_two (T.K n)
  refine ⟨?_,(P.on.shot_lon Set.univ_nonempty i).trans (one_mul _),
    P.on.shot_finite i, two,v,?_⟩
  · change IsCut c.tape (P.dial.M.shot i)
    rw [e]
    exact P.console.ink_cut z
  · intro t
    obtain ⟨H,hH⟩ := exists_gt (max t 0)
    obtain ⟨lt,ht⟩ := max_lt_iff.mp hH
    exact ⟨H,lt,_,c.gauge_precision ..,P.on.aim trivial v i ht le_rfl⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
