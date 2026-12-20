module

public import OAI.NumberTheory.BSD.C12.Gram.Spec
public import OAI.NumberTheory.BSD.AG.Pos.Setup
public import OAI.NumberTheory.BSD.AG.Pos.Diag
public import OAI.NumberTheory.BSD.AG.Grade.API
public import OAI.NumberTheory.BSD.C06.Poly.EulerAPI
import OAI.NumberTheory.BSD.C06.Lex.WidthGrid
import OAI.NumberTheory.BSD.C06.Poly.Calc
import OAI.NumberTheory.BSD.C12.Amp.BLex
import OAI.NumberTheory.BSD.C12.Amp.Site
import OAI.NumberTheory.BSD.AG.Widths.ProjectPull
import OAI.NumberTheory.BSD.AG.Widths.ProjectPos

/-!
# The score API via amplification and Euler interpolation

Increments of degree, computed at valid widths, are additive
by amplification (Amp). Thus for each grid step, the increment
is the same as at zero and so is given by the profile gradient
there. The degree formula on all widths follows by induction
on the grid coordinates, using separate affinity. Positivity
uses polynomial cone interpolation directly.
-/

namespace OAI.NumberTheory.BSD.BLex

open RankCircuits.EC (Geo)
open EP AG stage
open scoped ComplexOrder

section
variable {E : Geo} {s : Scope} {A : AC} {F : BLex (widthChart E s) A}

private theorem step_affine (P : Poly) (d : Dir s) (U : Width) (t : ℝ) :
    P (U + t • d.step) = P U + t * (P (U + d.step) - P U) := by
  have e : d.step = (2 : ℝ) • FMat.outer d.row := by
    rw [Dir.step, two_smul, two_smul]
  rw [e, smul_smul, P.affine d.sqRow, P.affine d.sqRow]
  ring

private theorem step_grad (P : Poly) (d : Dir s) :
    P.grad 0 d.step = P d.step - P 0 := by
  apply (P.hasDerivAt_zero 0 d.step).unique
  simp_rw [step_affine, zero_add]
  simpa only [one_mul] using ((hasDerivAt_id' (0 : ℝ)).mul_const (P d.step - P 0)).const_add (P 0)

/-- Interpolation step. -/
private theorem step_ext (P : Poly) (L : Width →ₗ[ℝ] ℝ)
    (h : ∀ U, GoodWidthIn s U → ∀ d : Dir s, P (U + d.step) - P U = L d.step)
    {W} (hw : RealWidthIn s W) :
    P W = P 0 + L W := by
  have step (W) (T : ∀ U, GoodWidthIn s U → P (U + W) = P U + L W)
      (d : Dir s) (x : ℝ) (U) (hu : GoodWidthIn s U) :
      P (U + (x • d.step + W)) = P U + L (x • d.step + W) := by
    rw [add_comm _ W, ← add_assoc, step_affine, add_right_comm U W,
      T _ (hu.add (dir_good d)), T U hu,
      add_sub_add_right_eq_sub, h U hu, _root_.map_add, map_smul, smul_eq_mul]
    ring

  obtain ⟨ι, _, d, hd⟩ := exists_grid s
  have build (t : Finset ι) :
      let V := ∑ i ∈ t, (d i).coeff W • (d i).step
      ∀ U, GoodWidthIn s U → P (U + V) = P U + L V := by
    classical
    dsimp only
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      rw [Finset.sum_insert hi]
      exact step _ ih _ _
  simpa only [hd hw, zero_add] using build Finset.univ 0 .zero

variable [SetupAPI]

private theorem lines : (widthChart E s).X.HasLines :=
  Line.Setup.Good.hasLines (setup_good E Kalg true s)

variable (h : F.Exact)
include h

private theorem rank_tag (W) : (F.eval W).rank = F.base.rank :=
  (F.evalIsoOfEq rfl).rank_eq.trans (h.rank_sec lines _)

variable [EulerAPI]

private theorem rank_poly (W) : F.rankEuler W = F.base.rank := by
  have valid {W} (hw : GoodWidthIn s W) : F.rankEuler W = F.base.rank :=
    (F.gen.volEuler_eval (h.good hw).gen).trans (rank_tag h W)
  rw [← F.rankEuler_on W, ← F.rankEuler.project]
  rw [step_ext _ 0 _ (show RealWidthIn s (projectWidth (W.restrict s s)) from
        ⟨realWidth_projectWidth _, FMat.In.projectWidth .restrict⟩),
    valid .zero, LinearMap.zero_apply, add_zero]
  intro U hu d
  rw [valid hu, valid (hu.add (dir_good d)), sub_self, LinearMap.zero_apply]

omit [SetupAPI] in
private theorem deg_tag {W} (hw : GoodWidthIn s W) :
    F.degreeEuler W = (F.eval W).mass :=
  F.over.euler_eval .degree (h.good hw)

omit [SetupAPI] in
private theorem deg_valid {W} (hw : GoodWidthIn s W) :
    F.degreeEuler W = F.base.mass + F.delta (widthLine E s W) := by
  rw [deg_tag h hw, (F.evalIso hw).mass_eq, delta, add_sub_cancel]

variable [GradeAPI]

private theorem deg_zero : F.degreeEuler 0 = F.base.mass := by
  have e : widthLine E s 0 = 0 := line_zero ..
  rw [deg_valid h .zero, e, (h.isDegree lines).zero, add_zero]

private theorem deg_step (d : Dir s) :
    F.base.rank * F.score d.step = F.delta (widthLine E s d.step) := by
  by_cases h0 : F.base.rank = 0
  · have z {X : A.Bundle} (hx : X.rank = 0) : X.mass = 0 :=
      A.degree_zero (AC.Bundle.rank_eq_zero.mp hx)
    rw [h0, zero_mul, delta, z h0, z ((h.rank_sec lines _).trans h0), sub_zero]
  rw [F.score_def, LinearMap.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ h0]
  rw [show interpolate s (fun W => (F.eval W).mass) = F.degreeEuler from rfl,
      step_grad, deg_zero h, deg_valid h (dir_good d), add_sub_cancel_left]

private theorem degree_poly (W) : F.degreeEuler W = F.base.mass + F.base.rank * F.score W := by
  rw [← F.degreeEuler_on W, ← F.degreeEuler.project]
  rw [step_ext _ (F.base.rank • F.score) _ (show RealWidthIn s (projectWidth (W.restrict s s)) from
        ⟨realWidth_projectWidth _, FMat.In.projectWidth .restrict⟩),
      LinearMap.smul_apply, smul_eq_mul, score_project, score_restrict, deg_zero h]
  intro U hu d
  have dw := dir_good d
  have rel : stage.Rel (widthLine E s (U + d.step))
      (widthLine E s U + widthLine E s d.step) :=
    rel_line_add _ _ _ hu.1.toRawWidth dw.1.toRawWidth
  rw [LinearMap.smul_apply, smul_eq_mul, deg_step h,
    deg_valid h hu, deg_valid h (hu.add dw),
    (h.isDegree lines).iso rel.iso, (h.isDegree lines).add]
  ring

private theorem positive [PDDAPI] {W} (hw : 0 ≤ W) : 0 ≤ F.score W := by
  let P := F.degreeEuler - F.base.mass • (1 : Poly)
  have val V : P V = F.degreeEuler V - F.base.mass := by simp [P]
  have nn : P.Nonneg 0 := by
    apply (h.good .zero).over.poly_nonneg
    · intro V
      rw [val, val, F.degreeEuler_on V]
    intro V hv hg
    rw [val, deg_valid h hg.valid, add_sub_cancel_left]
    exact (h.isDegree lines).nonneg (generated_widthLine E hg.valid hv)
  have hmul := nn (realWidth_projectWidth W) (projectWidth_nonneg hw)
  rw [zero_add, val, Poly.project, degree_poly h, add_sub_cancel_left] at hmul
  rcases F.base.rank_nonneg.eq_or_lt with h0 | hp
  · rw [F.score_zero_of_rank_zero h0.symm]
    exact le_rfl
  exact nonneg_of_mul_nonneg_right hmul hp

end

public theorem scoreAPI [SetupAPI] [EulerAPI] [GradeAPI] [PDDAPI] :
    ScoreAPI where
  rankEuler h W := rank_poly h W
  degreeEuler h W := degree_poly h W
  score_nonneg h _ hw := positive h hw
  rank_eval := rank_tag
  mass_eval h _ hw := (deg_tag h hw).symm.trans (degree_poly h _)

end OAI.NumberTheory.BSD.BLex
