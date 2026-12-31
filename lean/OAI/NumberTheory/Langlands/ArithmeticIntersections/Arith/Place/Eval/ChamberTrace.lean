module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.Chamber
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalProfileAPI

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Slide

/-!
# Reading quotient traces in a chamber

For a subobject `U` of a bundle, reduce to any window and then pass
to the chamber at `e`. The colength here after imposing a marker of
age `t` is exactly `e.trace U.quot t` (capping at window length).
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval

variable [RankQuotients.{0}] {R : Arith} {v : R.Place} (e : v.Eval)
variable (a b : ℝ) {A : R.B}

@[expose] public noncomputable def face (U : Sb A.obj) : (e.chamber a b).pred A :=
  e.Q a b ((v.reduce a b).sub U)

variable [TraceKit R]

private theorem aux {X : R.C} {c : ℝ} {p : Sb (v.reduce a b A.obj)}
    {g : Mor (v.reduce a b A.obj) (v.reduce c b X)}
    (hg : g.Epic) (hp : p = g.ker) :
    (e.chamber a b).len ((e.Q a b).toHom.app (X := A) p) =
      A.rank * width a b - e.trace X (b - c) := by
  have h : ShortExactA p.incl g :=
    ⟨p.short.monic, ExactA.iff_range.mpr (p.range_incl.trans hp), hg⟩
  rw [RankQuot.len_app]
  change e.len p.obj = _
  rw [eq_sub_iff_add_eq, ← e.len_reduce, ← e.len_exact (v.isLocal_reduce ..) h]
  erw [e.len_reduce, e.trace_bundle]
  rfl

public theorem len_face (U : Sb A.obj) :
    (e.chamber a b).len (e.face a b U) =
      A.rank * width a b - e.trace U.quot (b - a) := by
  obtain ⟨h, ep⟩ := v.reduce_rightExact a b U.short.exact U.short.epic
  exact aux e a b ep h.range

omit [RankQuotients.{0}] [TraceKit R] in
public theorem redMark_eq_ker (t : ℝ) (A : R.B) :
    v.redMark a b t A = (v.slide a b (max a (b - max t 0)) b A.obj).ker := by
  change (v.slide a (b - max t 0) a b A.obj).range = _
  have hd : b - max t 0 ≤ b := sub_le_self _ (le_max_right ..)
  rcases le_total a (b - max t 0) with h|h
  · rw [max_eq_right h]
    exact (v.slide_exact h hd A.obj).range
  · rw [max_eq_left h, v.slide_zero le_rfl hd h, v.slide_self]
    simp

omit [RankQuotients.{0}] in
private theorem clip (t : ℝ) (X : R.C) :
    e.trace X (min t (b - a)) =
      e.trace X (b - max a (b - max t 0)) := by
  rcases le_total t 0 with h|h
  · rw [max_eq_right h, sub_zero,
      e.trace_of_nonpos _ ((min_le_left ..).trans h),
      e.trace_of_nonpos _ (sub_nonpos.mpr (le_max_right ..))]
  · rw [max_eq_left h]
    rcases le_total a (b-t) with k|k
    · rw [max_eq_right k, min_eq_left (by linarith), sub_sub_cancel]
    · rw [max_eq_left k, min_eq_right (by linarith)]

public theorem len_face_sup_mark (U : Sb A.obj) (t : ℝ) :
    (e.chamber a b).len (e.face a b U ⊔ e.mark a b t A) =
      A.rank * width a b - e.trace U.quot (min t (b - a)) := by
  rw [clip, face, ← e.Q_redMark, ← RawPP.Hom.app_sup]
  let c := max a (b - max t 0)
  have he (Y) := v.slide_suffix_epic (show a ≤ c from le_max_left ..) b Y
  obtain ⟨h, ep⟩ := v.reduce_rightExact c b U.short.exact U.short.epic
  apply aux e a b ((he _).seq ep)
  rw [Mor.ker_seq, ← h.range,
    ← (he _).range_seq, ← v.slide_nat, Mor.range_seq, Mor.pull_push]
  exact congrArg (_ ⊔ ·) (redMark_eq_ker ..)

public theorem len_marker (t : ℝ) (A : R.B) :
    (e.chamber a b).len (e.mark a b t A) =
      A.rank * width a b - A.rank * max (min t (b - a)) 0 := by
  rw [← e.trace_bundle A, clip, ← e.Q_redMark]
  exact aux e a b (v.slide_suffix_epic (le_max_left ..) b _) (redMark_eq_ker ..)

public theorem face_eq_mark {U : Sb A.obj} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ t, e.trace U.quot t = A.rank * min (max t 0) r) :
    e.face a b U = e.mark a b r A := by
  have h₁ : max (min r (b-a)) 0 ≤ r := max_le (min_le_left ..) hr
  have h₂ : min (max (b-a) 0) r = max (min r (b-a)) 0 := by
    rw [min_comm, min_max_distrib_left, min_eq_right hr]
  have inj {x y : (e.chamber a b).pred A} (hx : x ≤ y)
      (he : (e.chamber a b).len x = (e.chamber a b).len y) : x = y :=
    by_contradiction fun hn => ((e.chamber a b).strict (hx.lt_of_ne hn)).ne he
  calc
    _ = e.face a b U ⊔ e.mark a b r A := by
      apply inj le_sup_left
      rw [len_face, len_face_sup_mark, h, h, h₂, min_eq_left h₁]
    _ = _ := by
      symm
      apply inj le_sup_right
      rw [len_marker, len_face_sup_mark, h, min_eq_left h₁]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval
