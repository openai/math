module
public import OAI.NumberTheory.BSD.RADCOM.C11.Build.Stage.Drift
public import OAI.NumberTheory.BSD.RADCOM.C11.Build.Stage.Energy
import OAI.NumberTheory.BSD.RADCOM.C11.Graded.DegreeBasic
import OAI.NumberTheory.BSD.RADCOM.C11.Graded.Length
import OAI.NumberTheory.BSD.RADCOM.C11.Graded.ColAmp
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Calls
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawConv
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Side

/-!
# Convex order domination by scaled centered law and drift law
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11
open Energy Sheet OAI.NumberTheory.HeckeWeil.AR

variable {β : Beta} {C : Sheet} [C.Tensor] [C.Length] [C.Rectangle]
    [C.Complete] [C.Linear KB] [C.ProductLength]
    {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

namespace Plane

variable {W : C.Ob} {w : Plane β W}

abbrev spectrumLaw (w : Plane β W) (p : I → PProbe) (A : (W.word I).Col) : SLaw :=
  ((w.words.chart p).lat A).slope

omit [C.Length] [C.Complete] [C.Rectangle] [C.Linear KB] [C.ProductLength] in
theorem test_arr (w : Plane β W) (q : I → UQuat) (x : I × Fin 2 → ℝ)
    (A : (W.word I).Col) :
    ((w.phase q).lat A).test (β.sq x) = (w.words.chart (PProbe.arr q x)).lat A :=
  congrArg ((w.phase q).lat A).map (funext (β.sq_dot x))

namespace WithEI
variable {e} (h : w.WithEI e) (p : I → PProbe) (A : (W.word I).Col)
include h

omit [C.ProductLength] in
theorem words_fin : ((w.words.chart p).lat A).EFin :=
  w.test_arr (PProbe.qs p) (PProbe.xs p) A ▸ (h.ei _ A).test (β.sq_nonneg (PProbe.xs p))

omit [C.ProductLength] in
theorem spectrum_call (t) :
    (w.spectrumLaw p A).call t = ((w.words.chart p).lat A).H t :=
  (h.words_fin p A).slope_call t

omit [C.ProductLength] in
theorem spectrum_moment : (w.spectrumLaw p A).moment = 0 :=
  (h.words_fin p A).slope_moment.trans (h.total p A)

theorem spectrum_mass : (w.spectrumLaw p A).mass = Nat.card A.I := by
  refine (h.words_fin p A).slope_mass.trans ?_
  exact A.rk_total.trans (by rw [Ob.word_rk_one h.rk, mul_one])

end WithEI
end Plane

private theorem put_of_call {a b : SLaw} (h : a.CallLE b)
    (hm : a.mass = b.mass) (he : a.moment = b.moment) :
    a.CallLE b ∧ a.PutLE b :=
  ⟨h,fun t => by rw [a.put_eq, b.put_eq, hm, he]; exact sub_le_sub (h t) le_rfl⟩

@[expose] def mixLaw (n : ℕ) (a b : SLaw) : SLaw :=
  (((a + b.scale n).dilate 2).scale (1/2))

namespace Sample.Valid

variable [C.Ab] [C.Biexact] [C.PureRects] [C.Compatible KB]
    [PowerService] [PowerGradeService] [GradedEI.{1}]
    {s : Sample C β} (h : s.Valid)
    (p : I → PProbe) (A : (s.gr.word I).Col)

omit [PowerService] [PowerGradeService] [GradedEI] in
private theorem tail_term (z d g t b m : ℝ) (hz : 0 ≤ z) (hle : z ≤ b * m) :
    d - 2 * t * z ≤ d + z * -g - t * z + b * (m * max (g - t) 0) := by
  have : z * (g-t) ≤ b * m * max (g-t) 0 :=
    (mul_le_mul_of_nonneg_left (le_max_left ..) hz).trans
      (mul_le_mul_of_nonneg_right hle (le_max_right ..))
  linarith

include h

theorem call_shifts (t : ℝ) :
    (s.unc.spectrumLaw p A).call (2*t) ≤
      (s.cen.spectrumLaw p A).call t + Nat.card A.I * (s.drift (PProbe.xs p)).call t := by
  rw [h.unc.spectrum_call, h.cen.spectrum_call]
  refine (h.unc.words_fin p A).feasible.H_le_iff.mpr ?_
  intro X hX
  have a := h.slices_col A
  have u := (h.grades_unc.link p).same a
  rw [show wordShift (0 : PProbe → s.chain.ι → ℝ) p = 0 by funext x; simp [wordShift]] at u
  have c := (h.grades_cen.link p).same a
  have du := (u.iff X.val).mp hX
  have dc := (c.iff X.val).mpr du
  refine le_trans ?_ (add_le_add ((h.cen.words_fin p A).feasible.score_le_H (x := X) _ dc) le_rfl)
  change ((s.unc.words.chart p).D A).deg X.val - 2*t * len X.val ≤
    ((s.cen.words.chart p).D A).deg X.val - t * len X.val + _
  rw [u.eq hX, c.eq dc, Deg.gradeFil_deg_zero, Deg.gradeFil_deg,
      a.valid.len_split du.1, drift_call]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
    smul_eq_mul, shift_word]
  refine Finset.sum_le_sum fun α _ => tail_term _ _ _ _ _ _
    (sub_nonneg.mpr (len_mono ((s.slices A).lo_le_pull ..))) ?_
  rw [← h.slices_mass]
  exact sub_le_sub (len_mono ((s.slices A).pull_le_hi α X.val)) le_rfl

theorem unc_dom :
    let b := mixLaw (Nat.card A.I) (s.cen.spectrumLaw p A) (s.drift (PProbe.xs p))
    (s.unc.spectrumLaw p A).CallLE b ∧ (s.unc.spectrumLaw p A).PutLE b := by
  dsimp only [mixLaw]
  apply put_of_call
  · intro t
    rw [← show 2*(t/2) = t by ring, SLaw.call_scale _ (by norm_num),
      SLaw.call_dilate _ (by norm_num), SLaw.call_add, SLaw.call_scale _ (by positivity)]
    refine (h.call_shifts ..).trans_eq ?_
    ring
  · rw [SLaw.mass_scale _ (by norm_num), SLaw.mass_dilate, SLaw.mass_add,
      SLaw.mass_scale _ (by positivity), h.unc.spectrum_mass, h.cen.spectrum_mass, h.drift_mass]
    ring
  · rw [SLaw.moment_scale _ (by norm_num), SLaw.moment_dilate, SLaw.moment_add,
      SLaw.moment_scale _ (by positivity), h.unc.spectrum_moment, h.cen.spectrum_moment,
      h.drift_moment]
    ring

theorem plane_dom (B : (s.W.word I).Col) (e : Nat.card B.I = Nat.card A.I) :
    (s.plane.spectrumLaw p B).CallLE (s.unc.spectrumLaw p A) ∧
      (s.plane.spectrumLaw p B).PutLE (s.unc.spectrumLaw p A) := by
  apply put_of_call
  · intro t
    rw [h.plane.spectrum_call, h.unc.spectrum_call]
    exact h.H_le p B A e t
  · rw [h.plane.spectrum_mass, h.unc.spectrum_mass, e]
  · rw [h.plane.spectrum_moment, h.unc.spectrum_moment]

end Sample.Valid
end OAI.NumberTheory.BSD.RADCOM.C11
