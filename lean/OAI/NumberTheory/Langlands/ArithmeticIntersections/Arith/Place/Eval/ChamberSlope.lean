module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChamberGradeAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.ChamberObs
import OAI.NumberTheory.Langlands.CutsGap
import OAI.NumberTheory.Langlands.RankPP.Ranked
import Mathlib.Tactic.LinearCombination

/-!
# Monotonicity of gap per unit duration

For specializations, ranks of joins have increasing increments:
adding an initial segment increases rank by the length on the
added segment of the join; these lengths only increase when the
ending point moves further out.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval

private theorem bisect {D : ℝ} (hD : 0 ≤ D) (g : ℝ → ℝ)
    (hb : BddAbove (g '' Set.Icc 0 D)) (h0 : g 0 = 0) (h1 : g D = 0)
    (h : ∀ ⦃x y z : ℝ⦄, 0 ≤ x → x ≤ y → y ≤ z → z ≤ D →
      2*y = x+z → 2*g y ≤ g x + g z)
    {x : ℝ} (hx : x ∈ Set.Icc 0 D) : g x ≤ 0 := by
  let m := sSup (g '' Set.Icc 0 D)
  have hi {y} (hy : 0 ≤ y) (hy' : y ≤ D) : g y ≤ m := le_csSup hb ⟨y,⟨hy,hy'⟩,rfl⟩
  have hm : m ≤ m / 2 := by
    refine csSup_le ⟨g 0,0,⟨le_rfl,hD⟩,rfl⟩ ?_
    rintro _ ⟨y,⟨hy,hy'⟩,rfl⟩
    rcases le_total (2*y) D with lo|hiD
    · have e := h le_rfl hy (show y ≤ 2*y by linarith) lo (zero_add _).symm
      linarith [hi (by linarith) lo]
    · have hp : 0 ≤ 2*y - D := sub_nonneg.mpr hiD
      have e := h hp (show 2*y - D ≤ y by linarith) hy' le_rfl (sub_add_cancel _ _).symm
      linarith [hi hp (by linarith)]
  linarith [hi hx.1 hx.2]

private theorem slope {F : ℝ → ℝ} {D R : ℝ} (hR : 0 ≤ R)
    (hn : ∀ d, 0 ≤ F d) (hb : ∀ d, 0 ≤ d → F d ≤ d * R)
    (h : ∀ ⦃x y z : ℝ⦄, 0 ≤ x → x ≤ y → y ≤ z →
      z - y = y - x → F y - F x ≤ F z - F y)
    {d} (hd : 0 < d) (hle : d ≤ D) : F d / d ≤ F D / D := by
  have hD := hd.trans_le hle
  let g (x : ℝ) := F x * D - F D * x
  rw [div_le_div_iff₀ hd hD, ← sub_nonpos]
  refine bisect hD.le g ?_ ?_ (sub_self _) ?_ ⟨hd.le, hle⟩
  · refine ⟨D * R * D, ?_⟩
    rintro _ ⟨x, ⟨hx, hx'⟩,rfl⟩
    exact sub_le_self _ (mul_nonneg (hn D) hx) |>.trans (mul_le_mul_of_nonneg_right
      ((hb x hx).trans (mul_le_mul_of_nonneg_right hx' hR)) hD.le)
  · have : F 0 = 0 := le_antisymm ((hb _ le_rfl).trans_eq (zero_mul _)) (hn _)
    simp [g, this]
  · intro x y z hx hxy hyz _ e
    have k := mul_le_mul_of_nonneg_right (h hx hxy hyz (by linarith)) hD.le
    dsimp [g]
    linear_combination k - F D * e

noncomputable section

variable [RankQuotients.{0}]
variable {R : Arith} {v : Place R} (e : v.Eval)
variable (s : Specialization v) {A : R.B} (p q : R.gen.pp.pred A)

omit [RankQuotients] in
private theorem wid {d : ℝ} (hd : 0 ≤ d) : width (-d) 0 = d := by simp [width, hd]

private def joined (d : ℝ) : (e.chamber (-d) 0).pred A :=
  e.atSp s (-d) 0 p ⊔ e.atSp s (-d) 0 q

private def f (d : ℝ) : ℝ :=
  (e.chamber (-d) 0).len (joined e s p q d)

variable [s.Good] [ChamberGrade]

private theorem initial {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    (e.chamber (-y) 0).len (joined e s p q y ⊓ e.mark (-y) 0 x A) =
      f e s p q y - f e s p q x := by
  obtain ⟨T,i,g⟩ := e.exists_grade le_rfl
    (show 0 + width (-x) 0 ≤ width (-y) 0 by
      rwa [zero_add, wid hx, wid (hx.trans hxy)])
  have lo : T.lo = e.mark (-y) 0 x := by rw [g.lo, wid hx, zero_add]
  have hi : T.hi = ⊤ := g.hi.trans (e.mark_zero ..)
  have lift : (i (joined e s p q x)).val = joined e s p q y ⊔ T.lo A := by
    rw [joined, joined, i.app_sup, g.atSp, g.atSp, PP.Track.val_sup,
      PP.Track.val_grade, PP.Track.val_grade, hi, PP.Mark.top_apply, inf_top_eq, inf_top_eq,
      sup_sup_sup_comm, sup_idem]
  rw [f, f, ← i.len_app, PP.Track.rankPP_len, PP.Track.length_val, lift, lo]
  linear_combination (e.chamber (-y) 0).len.sup_add_inf
    (joined e s p q y) (e.mark (-y) 0 x A)

private theorem incr {x y z : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z)
    (he : z-y = y-x) :
    f e s p q y - f e s p q x ≤ f e s p q z - f e s p q y := by
  have hy := hx.trans hxy
  have ed : z-y + width (-y) 0 = width (-z) 0 := by
    rw [wid hy, wid (hy.trans hyz), sub_add_cancel]
  obtain ⟨T,i,g⟩ := e.exists_grade (sub_nonneg.mpr hyz) ed.le
  have lo : T.lo = ⊥ := g.lo.trans (e.mark_eq_bot _ _ ed.ge)
  have mono (r : (e.chamber (-z) 0).pred A) : (T.grade r).val ≤ r := by
    rw [PP.Track.val_grade, lo, PP.Mark.bot_apply, sup_bot_eq]; exact inf_le_left
  rw [← initial e s p q hx hxy, ← initial e s p q hy hyz, ← i.len_app,
    PP.Track.rankPP_len, PP.Track.length_val, lo, PP.Mark.bot_apply, RawPP.Length.bot, sub_zero]
  apply (e.chamber (-z) 0).strict.mono
  rw [joined, joined, i.app_inf, i.app_sup, g.atSp, g.atSp, g.mark,
    show z - y + x = y by rw [he, sub_add_cancel], PP.Track.val_inf, PP.Track.val_sup]
  exact inf_le_inf (sup_le_sup (mono _) (mono _)) (mono _)

private theorem per_unit {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    f e s p q x / x ≤ f e s p q y / y := by
  refine slope (R.rank_nonneg (R.gen A)) ?_ ?_ (fun _ _ _ => incr e s p q) hx hxy
  · intro d
    exact (e.chamber (-d) 0).rk_nonneg _
  · intro d hd
    exact ((e.chamber (-d) 0).strict.mono le_top).trans_eq (by rw [e.chamber_top, wid hd])

private theorem shift {a b x : ℝ} (hab : width a b = x) (hx : 0 ≤ x) :
    (e.chamber a b).len (e.atSp s a b p ⊔ e.atSp s a b q) = f e s p q x := by
  have ed : 0 + width (-x) 0 = width a b := by rw [zero_add, wid hx, hab]
  obtain ⟨T,i,g⟩ := e.exists_grade le_rfl ed.le
  have lo := g.lo.trans (e.mark_eq_bot _ _ ed.ge)
  rw [f, ← i.len_app, PP.Track.rankPP_len, PP.Track.length_val, joined,
    i.app_sup, g.atSp, g.atSp, PP.Track.val_sup, PP.Track.val_grade, PP.Track.val_grade,
    lo, g.hi, e.mark_zero]
  simp

variable [EvalRank]

private theorem gap_ratio {a b x : ℝ} (hab : width a b = x) (hx : 0 < x) :
    (e.redLen a b).gap (s.ppSp a b p) (s.ppSp a b q) / x =
      f e s p q x / x - R.gen.rankPP.len q := by
  rw [← (e.Q a b).gap_app, Q_ppSp, Q_ppSp, RawPP.Length.gap_eq, len_atSp,
    shift e s p q hab hx.le, sub_div, hab, mul_div_cancel_left₀ _ hx.ne']

public theorem gap_ppSp_per_unit {a b c d x y : ℝ}
    (hab : width a b = x) (hcd : width c d = y) (hx : 0 < x) (hxy : x ≤ y) :
    (e.redLen a b).gap (s.ppSp a b p) (s.ppSp a b q) / x ≤
      (e.redLen c d).gap (s.ppSp c d p) (s.ppSp c d q) / y := by
  rw [gap_ratio e s p q hab hx, gap_ratio e s p q hcd (hx.trans_le hxy)]
  exact sub_le_sub (per_unit e s p q hx hxy) le_rfl

public theorem dist_ppSp_per_unit {a b c d x y : ℝ}
    (hab : width a b = x) (hcd : width c d = y) (hx : 0 < x) (hxy : x ≤ y) :
    (e.redLen a b).dist (s.ppSp a b p) (s.ppSp a b q) / x ≤
      (e.redLen c d).dist (s.ppSp c d p) (s.ppSp c d q) / y := by
  rw [RawPP.Length.dist_eq, RawPP.Length.dist_eq, add_div, add_div]
  exact add_le_add (e.gap_ppSp_per_unit s p q hab hcd hx hxy)
    (e.gap_ppSp_per_unit s q p hab hcd hx hxy)

end

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval
