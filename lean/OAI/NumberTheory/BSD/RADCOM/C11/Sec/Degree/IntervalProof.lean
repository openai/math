module

public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Service.Interval
public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Service.Compare
public import OAI.NumberTheory.BSD.RADCOM.EC.C11.CodeFacts
import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Degree.Compare
import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Random.Loss
import OAI.NumberTheory.BSD.RADCOM.C05.EI.Probe
import Mathlib.Basic.Real.Pointwise

/-! Interval estimate for d via call comparison with delta. -/

namespace OAI.NumberTheory.BSD.RADCOM.C11
open C11EC Sheet SectCode OAI.NumberTheory.HeckeWeil.AR Energy

open scoped Pointwise in
private lemma scale_interval
    {C : Sheet} [C.Length] {I : Type} [DecidableEq I] [Fintype I]
    (d : Deg C.Cut ((1 : Beta).Form I))
    (X Y : C.Cut) (p : (1 : Beta).Form I) (t : ℝ)
    {r : ℝ} (hr : 0 ≤ r) :
    ((d.test (r • p)).interval X Y).H (r*t) =
      r * ((d.test p).interval X Y).H t := by
  unfold Deg.H
  rw [← smul_eq_mul r (sSup _), ← Real.sSup_smul_of_nonneg hr]
  congr 1
  refine Eq.trans ?_ (Set.image_image (r • ·) _ _).symm
  suffices ((d.test (r • p)).interval X Y).score (r*t) =
      fun Z ↦ r • ((d.test p).interval X Y).score t Z by rw [this]; rfl
  funext Z
  change (r • p).dot (d.deg Z) - (r • p).dot (d.deg X) - _ =
    r • (p.dot (d.deg Z) - p.dot (d.deg X) - t * len Z)
  rw [map_smul]
  simp only [LinearMap.smul_apply, smul_eq_mul]
  ring

public theorem sectionInterval [Clamp] [CodeFacts] [DeltaQuad] [DeltaCalls] :
    SectionInterval where
  call_bound {C} _ _ _ _ {V I Λ} _ _ _ g A {X Y} le hx hy x a {H h} hH J m _ y ex t ht := by
    intro s
    have : Fact (X ≤ Y) := ⟨le⟩
    rw [← scale_interval _ _ _ _ _ (sq_nonneg _)]
    have ep : (1 : Beta).sq (fun i ↦ (x i : ℝ)) = m^2 • (1 : Beta).sq y := by
      rw [show (fun i ↦ (x i : ℝ)) = m • y from funext ex]
      exact Form.sq_smul (v := Beta.dims 1 I) m () y
    rw [← ep, g.interval_eq_delta A x le hx hy]
    change len (s.pass J X Y) - _ ≤ _
    rw [← loss_eq _ _ le]
    let T : Twist := ⟨H,h,hH⟩
    refine (g.curve_loss_le A x a T J X Y).trans
      ((g.loss_le_interval A x le (hx x) (hy x) J T).trans ?_)
    let d := (g.delta A x).interval X Y
    have good : d.Full := (g.delta_fullOn A x).full_interval (hx x) (hy x)
    refine good.H_le_iff.mpr fun Z hz ↦ le_trans ?_
      (add_le_add (good.score_le_H (m^2*t) hz) le_rfl)
    have lo : 0 ≤ len Z := sub_nonneg.mpr (len_mono Z.property.1)
    have hi : len Z ≤ len Y - len X := sub_le_sub (len_mono Z.property.2) le_rfl
    rw [Deg.score, Deg.score, show T.deg = h from rfl]
    linarith only [mul_le_mul_of_nonneg_right ht lo, hi]

end OAI.NumberTheory.BSD.RADCOM.C11
