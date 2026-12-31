module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChamberGradeAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalProfileAPI

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.ChamberFace
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WindowShadow
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Slide
import OAI.NumberTheory.Langlands.PP.TrackBasic

/-!
# Proof of chamber grades

To identify a track inside a window with a shorter window, use the
presentation of both from bundle subobjects (shift the first
by the grade offset). It suffices to check these are surjective,
compatible with joins and images, and that they have the same
lengths; the last check uses the trace formula.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac

variable {R : Arith}

private theorem redAnti (v : R.Place) (a b : ℝ) : Antitone (v.redMark a b) := by
  intro s t h A
  change (v.slide a (b - max t 0) a b (R.obj A)).range ≤
    (v.slide a (b - max s 0) a b (R.obj A)).range
  rw [← v.slide_seq_slide le_rfl
    (sub_le_sub_left (max_le_max h (le_refl 0)) b)
    le_rfl (sub_le_self b (le_max_right ..)), Mor.range_seq]
  exact Mor.push_le_range ..

namespace Eval

variable [RankQuotients.{0}] {v : R.Place} (e : v.Eval)

private theorem anti (a b : ℝ) : Antitone (e.mark a b) :=
  fun _ _ h A => (e.Q a b).toHom.mono (redAnti v a b h A)

private def track (a b r c d : ℝ) : (e.chamber a b).toPP.Track where
  hi := e.mark a b r
  lo := e.mark a b (r + width c d)
  le := anti e _ _ (le_add_of_nonneg_right (le_max_right ..))

private structure Fit (a b r c d : ℝ) : Prop where
  hr : 0 ≤ r
  ok : r + width c d ≤ width a b

variable {a b r c d : ℝ} {A B : R.B}

private def elong (S : (v.redPP a (b-r)).pred A) : (e.chamber a b).pred A :=
  e.Q a b ((v.slide a (b-r) a b (R.obj A)).push S)

private theorem elong_sup (S T : (v.redPP a (b-r)).pred A) :
    elong e (S ⊔ T) = elong e S ⊔ elong e T := by
  unfold elong
  erw [Mor.push_sup]
  exact (e.Q a b).app_sup ..

private theorem elong_map (f : Mor A B) (S : (v.redPP a (b-r)).pred A) :
    elong e ((v.redPP a (b-r)).map f S) = (e.chamber a b).map f (elong e S) := by
  unfold elong
  rw [← RawPP.Hom.app_map]
  congr 1
  change (v.slide a (b-r) a b (R.obj B)).push
    (((v.reduce _ _).map (R.obj.map f)).push S) =
      ((v.reduce _ _).map (R.obj.map f)).push ((v.slide ..).push S)
  rw [← Mor.seq_push, v.slide_nat, Mor.seq_push]

variable (F : Fit a b r c d)
include F

omit [RankQuotients] in
private theorem rangeM : v.redMark a b r A = (v.slide a (b-r) a b (R.obj A)).range := by
  change (v.slide a (b-max r 0) a b (R.obj A)).range = _
  rw [max_eq_left F.hr]

private theorem elong_le (S : (v.redPP a (b-r)).pred A) :
    elong e S ≤ e.mark a b r A :=
  (e.Q a b).toHom.mono (by rw [rangeM F]; exact Mor.push_le_range ..)

private theorem elong_surj (x : (e.chamber a b).pred A) (hx : x ≤ e.mark a b r A) :
    ∃ S : (v.redPP a (b-r)).pred A, elong e S = x := by
  obtain ⟨T,rfl⟩ := (e.Q a b).surj x
  refine ⟨(v.slide ..).pull T, ?_⟩
  rw [elong, Mor.push_pull, ← rangeM F]
  exact ((e.Q ..).app_inf ..).trans (inf_eq_left.mpr hx)

private theorem elong_mark {t} (ht : 0 ≤ t) :
    elong e (v.redMark a (b-r) t A) = e.mark a b (r+t) A := by
  rw [← Q_redMark, elong]
  refine congrArg _ ?_
  change (v.slide a (b-r) a b (R.obj A)).push
    (v.slide a (b-r-max t 0) a (b-r) (R.obj A)).range =
      (v.slide a (b-max (r+t) 0) a b (R.obj A)).range
  rw [max_eq_left ht, max_eq_left (add_nonneg F.hr ht), ← Mor.range_seq,
    v.slide_seq_slide le_rfl (sub_le_self _ ht) le_rfl (sub_le_self _ F.hr), sub_sub]

omit [RankQuotients] in
private theorem Fit.prefix : a ≤ b-r ∨ r = 0 := by
  have hk := F.ok
  have hw : 0 ≤ width c d := le_max_right ..
  rcases le_total a b with h|h
  · left
    rw [show width a b = b-a from max_eq_left (sub_nonneg.mpr h)] at hk
    linarith
  · right
    rw [show width a b = 0 from max_eq_right (sub_nonpos.mpr h)] at hk
    linarith [F.hr]

private theorem elong_sp (s : Specialization v) [s.Good] (p : R.gen.pp.pred A) :
    elong e (s.ppSp a (b-r) p) = e.atSp s a b p ⊓ e.mark a b r A := by
  rw [← Q_ppSp, ← Q_redMark, ← RawPP.Hom.app_inf, elong, rangeM F]
  refine congrArg _ ?_
  change (v.slide a (b-r) a b (R.obj A)).push
    (s.sp a (b-r) A p) = s.sp a b A p ⊓ _
  rcases F.prefix with h | rfl
  · exact s.slide_prefix_push_sp h (sub_le_self _ F.hr) A _
  · rw [sub_zero, v.slide_self]
    simp

set_option backward.isDefEq.respectTransparency.types false in
private theorem elong_len (S : (v.redPP a (b-r)).pred A) :
    (e.chamber a b).len (elong e S) =
      (e.chamber a (b-r)).len (e.Q a (b-r) S) := by
  have h : (v.slide a (b-r) a b (R.obj A)).Monic := by
    rcases F.prefix with h | rfl
    · exact v.slide_prefix_monic h (sub_le_self _ F.hr) A.obj
    · rw [sub_zero, v.slide_self]
      exact (IsoA.refl _).hom_monic
  rw [elong, RankQuot.len_app, RankQuot.len_app]
  have h' := e.len_range_aux (v.isLocal_red_obj S) ((Sb.incl_monic S).seq h)
  rw [Mor.range_seq, Sb.range_incl] at h'
  exact h'

private def crop (F : Fit a b r c d) (S : (v.redPP a (b-r)).pred A) :
    (track e a b r c d).pp.pred A :=
  ⟨elong e S ⊔ (track e a b r c d).lo A, le_sup_right,
    sup_le (elong_le e F _) ((track e a b r c d).le A)⟩

private theorem crop_sup (S T : (v.redPP a (b-r)).pred A) :
    crop e F (S ⊔ T) = crop e F S ⊔ crop e F T := by
  apply PP.Track.ext
  change elong e _ ⊔ _ = (_ ⊔ _) ⊔ (_ ⊔ _)
  rw [elong_sup]
  symm
  rw [sup_sup_sup_comm, sup_idem]

private theorem crop_map (f : Mor A B) (S : (v.redPP a (b-r)).pred A) :
    crop e F ((v.redPP a (b-r)).map f S) =
      (track e a b r c d).pp.map f (crop e F S) := by
  apply PP.Track.ext
  change elong e _ ⊔ _ = (e.chamber a b).map f (_ ⊔ _) ⊔ _
  rw [elong_map, PP.map_sup, sup_assoc, sup_eq_right.mpr ((track e a b r c d).lo.stable f)]

private theorem crop_sp (s : Specialization v) [s.Good] (p : R.gen.pp.pred A) :
    crop e F (s.ppSp a (b-r) p) =
      (track e a b r c d).grade (e.atSp s a b p) := by
  apply PP.Track.ext
  change elong e _ ⊔ _ = _
  rw [elong_sp e F]
  rfl

private theorem crop_mark (t : ℝ) :
    crop e F (v.redMark a (b-r) t A) =
      (track e a b r c d).grade (e.mark a b (r+t) A) := by
  apply PP.Track.ext
  change elong e _ ⊔ _ =
    e.mark a b (r+t) A ⊓ e.mark a b r A ⊔ _
  rcases le_total 0 t with h|h
  · rw [elong_mark e F h,
      inf_eq_left.mpr (anti e a b (le_add_of_nonneg_right h) A)]
  · have h₀ : v.redMark a (b-r) t A = v.redMark a (b-r) 0 A := by
      change (v.slide a (b-r-max t 0) a (b-r) (R.obj A)).range =
        (v.slide a (b-r-max 0 0) a (b-r) (R.obj A)).range
      rw [max_eq_right h, max_self]
    rw [h₀, elong_mark e F le_rfl, add_zero,
      inf_eq_right.mpr (anti e a b (add_le_of_nonpos_right h) A)]

private def cropScene (F : Fit a b r c d) :
    R.obj.pp.toRawPP.JoinScene (track e a b r c d).pp.toRawPP where
  val U := crop e F ((v.reduce a (b-r)).sub U)
  surj {A} y := by
    obtain ⟨T,hT⟩ := elong_surj e F y.val y.upper
    obtain ⟨U,rfl⟩ := v.surjective_reduce_sub _ _ (R.obj A) T
    refine ⟨U, PP.Track.ext ?_⟩
    change elong e _ ⊔ _ = _
    rw [hT, sup_eq_left.mpr y.lower]
  sup U V := by
    rw [← crop_sup]
    exact congrArg _ ((v.reduce_rightExact ..).sub_sup U V)
  map f U := by
    rw [← crop_map]
    exact congrArg _ ((v.reduce_rightExact ..).sub_push (R.obj.map f) U)

omit [RankQuotients] in
private theorem Fit.small : width c d ≤ width a (b-r) := by
  have hk := F.ok
  unfold width at *
  rcases le_total a b with h|h
  · rw [max_eq_left (sub_nonneg.mpr h)] at hk
    exact le_max_of_le_left (by linarith)
  · rw [max_eq_right (sub_nonpos.mpr h)] at hk
    exact le_max_of_le_right (by linarith [F.hr])

variable [TraceKit R]

private theorem crop_len (U : Sb A.obj) :
    (track e a b r c d).rankPP.len ((cropScene e F).val (X := A) U) =
      (e.chamber c d).len (e.face c d U) := by
  have hw : 0 ≤ width c d := le_max_right ..
  have hclip : max (min (width c d) (b-r-a)) 0 = width c d := by
    rw [max_min_distrib_right, max_eq_left hw]
    exact min_eq_left F.small
  have htrace (t : ℝ) : e.trace U.quot t = e.trace U.quot (max t 0) := by
    rcases le_total 0 t with h|h
    · rw [max_eq_left h]
    · rw [max_eq_right h, e.trace_of_nonpos _ h, e.trace_of_nonpos _ le_rfl]
  let T : (v.redPP a (b-r)).pred A := (v.reduce a (b-r)).sub U
  change (e.chamber a b).len (elong e T ⊔ e.mark a b (r+width c d) A) -
      (e.chamber a b).len (e.mark a b (r+width c d) A) = _
  rw [← elong_mark e F hw, ← elong_sup, elong_len e F, elong_len e F,
    RawPP.Hom.app_sup, Q_redMark]
  change (e.chamber a (b-r)).len (e.face a (b-r) U ⊔ _) - _ = _
  rw [len_face_sup_mark, len_marker, len_face, htrace (min ..), hclip, htrace (d-c)]
  change _ - _ = _ * width c d - e.trace U.quot (width c d)
  abel

omit F in
public theorem hasGradeLaws : e.GradeLaws where
  anti := anti e
  len a b t A := by
    rw [len_marker, ← mul_sub, mul_comm]
    refine congrArg (· * A.rank) ?_
    rw [max_min_distrib_right, min_comm]
    change width a b - min (width a b) (max t 0) = _
    rcases le_total (width a b) (max t 0) with h|h
    · rw [min_eq_left h, sub_self, max_eq_right (sub_nonpos.mpr h)]
    · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]
  grade {a b c d r} hr h := by
    have F : Fit a b r c d := ⟨hr,h⟩
    obtain ⟨i, hi, hi'⟩ := RawPP.JoinScene.compare (T := e.chamber c d)
      (U := (track e a b r c d).rankPP) (e.faceScene c d) (cropScene e F)
      (fun U => crop_len e F U)
    have K {A : R.B} (U : Sb A.obj) :
        i (e.Q c d ((v.reduce c d).sub U)) = crop e F ((v.reduce a (b-r)).sub U) :=
      hi' (X := A) U
    refine ⟨_, i, hi, rfl, rfl, ?_, ?_⟩
    · intro s hs A p
      have k := K (A := A)
        (A.shadow (s.strip (-(width a (b-r))) 0 A p).form)
      erw [s.reduce_shadow_strip F.small, s.reduce_shadow_strip le_rfl] at k
      exact k.trans (crop_sp e F s p)
    · intro t A
      obtain ⟨U,hU⟩ := v.exists_redMark t A
      have k := K (A := A) U
      rw [hU, hU] at k
      exact k.trans (crop_mark e F t)

end Eval
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
