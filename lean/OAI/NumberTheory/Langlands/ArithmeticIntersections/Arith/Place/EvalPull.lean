module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Pull
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.ReadsPull.PullGood
import OAI.NumberTheory.Langlands.LMS.AggregateRestrictSlot

/-!
# Pullback along saturated subbundles in evaluations

No boundedness. Compatible with disintegration.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac

variable {R : Arith} [LMS.CompletionTheory.{0}] [R.Complete]
  (v : R.Place) {A B : Row R.B}
  {i : Mor A.bdl.obj B.bdl.obj} (hi : i.SatMono)

lemma readsPull : v.ReadsPull i (v.pull hi) :=
  ⟨v.continuous_pull hi, v.pull_grow hi⟩

lemma pull_slot (y : v.system B) :
    LMS.RestrictSlot (A.bdl_same B) (.symm (.shear _ i)) y (v.pull hi y) :=
  (v.readsPull hi).slot y

variable [LMS.RevalueAPI.{0}]

namespace Eval

variable {v} (e : v.Eval)

/-- Evaluated pullback. Takes arbitrary points on B to points on A. -/
def pull (e : v.Eval) (hi : i.SatMono) (y : e.system B) : e.system A :=
  ((v.readsPull hi).exists_slot_hom e.hom e.denseRange_hom y).choose

lemma pull_slot (y : e.system B) :
    LMS.RestrictSlot (A.bdl_same B) (.symm (.shear _ i)) y (e.pull hi y) :=
  ((v.readsPull hi).exists_slot_hom e.hom e.denseRange_hom y).choose_spec

lemma pull_grow (a b : ℝ) (Y : Sb (v.reduce a b B.bdl.obj)) :
    e.pull hi (e.pt (v.grow a b B.bdl Y)) =
      e.pt (v.grow a b A.bdl (((v.reduce a b).map i).pull Y)) :=
  (e.pull_slot hi _).unique
    ((v.readsPull hi).slot_hom e.hom e.denseRange_hom _ _ (v.pull_grow hi a b Y))

lemma pull_zero : e.pull hi 0 = 0 := by
  have h := e.pull_grow hi 0 0 ⊤
  simpa only [Mor.pull_top, grow_top, pt_scalarLat, BT.shift_zero] using h

lemma pull_gap_le (x y : e.system B) :
    A.dim * gap (e.pull hi x) (e.pull hi y) ≤ B.dim * gap x y :=
  (e.pull_slot hi x).gap_le (e.pull_slot hi y)

lemma pull_dist_sq_le (x y : e.system B) :
    A.dim * dist (e.pull hi x) (e.pull hi y) ^ 2 ≤ B.dim * dist x y ^ 2 :=
  (e.pull_slot hi x).dist_sq_le (e.pull_slot hi y)

lemma pull_mono : Monotone (e.pull hi) :=
  fun x y => (e.pull_slot hi x).mono (e.pull_slot hi y)

lemma pull_shift (y : e.system B) (t : ℝ) :
    e.pull hi (BT.shift y t) = BT.shift (e.pull hi y) t :=
  (e.pull_slot hi _).unique ((e.pull_slot hi y).shift_pair t)

lemma lipschitz_pull :
    LipschitzWith ⟨_, Real.sqrt_nonneg (B.dim / A.dim)⟩ (e.pull hi) :=
  LMS.RestrictSlot.lipschitz (e.pull_slot hi)

lemma continuous_pull : Continuous (e.pull hi) :=
  (e.lipschitz_pull hi).continuous

end Eval

variable [LMS.HaveSections.{0,0}]

lemma pull_good {y : v.system B} (hy : v.sections.Good y) :
    v.sections.Good (v.pull hi y) :=
  (v.readsPull hi).good hy

lemma pull_rep {y : v.system B} (hy : v.sections.Good y) (e : v.Eval) :
    v.sections.rep (v.pull hi y) e = e.pull hi (v.sections.rep y e) :=
  v.sections.rep_slot_exact hy (v.pull_good hi hy) e (v.pull_slot hi y) (e.pull_slot hi _)

lemma pull_rep_ae (y : v.system B) :
    ∀ᵐ e ∂v.law, v.sections.rep (v.pull hi y) e = e.pull hi (v.sections.rep y e) :=
  v.sections.rep_slot (v.pull_slot hi y) (fun e => e.pull_slot hi _)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
