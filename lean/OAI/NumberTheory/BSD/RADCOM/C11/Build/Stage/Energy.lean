module
public import OAI.NumberTheory.BSD.RADCOM.C11.Build.Stage.Unary
public import OAI.NumberTheory.BSD.RADCOM.C05.EI.Services
import OAI.NumberTheory.BSD.RADCOM.C05.EI.IntProbe
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.PDBound
import OAI.NumberTheory.BSD.RADCOM.C11.Graded.GradeEI

import OAI.NumberTheory.BSD.RADCOM.C11.Graded.Length
import OAI.NumberTheory.BSD.RADCOM.C11.Graded.DegreeBasic
import OAI.NumberTheory.BSD.RADCOM.C11.Graded.ColAmp
import OAI.NumberTheory.BSD.RADCOM.Pressure.Basic
/-!
# EI for both graded systems

Use isolated-probe energies to certify growth for the uncentered
grading first. The trace test has an energy bound since it is
the sum of the coordinate-square tests.
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11
open Energy Sheet

namespace Plane

variable {β : Beta} {C : Sheet} [C.Tensor] [C.Length] [C.Complete]
    {W : C.Ob} {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {w : Plane β W}
    {f : (Fin 2 → ℝ) → ℝ}

/-- Unary cost bound for all isolated probes. -/
@[expose] def Isolated (w : Plane β W) (f : (Fin 2 → ℝ) → ℝ) : Prop :=
  ∀ ⦃J : Type⦄ [Fintype J] [DecidableEq J] [Nonempty J]
    (q : J → UQuat) (A) (x : J × Fin 2 → ℝ) (i : J),
    (∀ a, x a ≠ 0 → a.1 = i) →
      ((w.probe q x).lat A).energy ≤
        ((Nat.card A.I * f (fun j => x (i,j)) : ℝ) : EReal)

@[expose] def traceCost (I : Type) [Fintype I] (n : ℕ) (f : (Fin 2 → ℝ) → ℝ) : ℝ :=
  (∑ k : I × Fin 2, √(2 * (n * f (Pi.single k.2 1)))) ^ 2 / 2

variable (h : w.Isolated f) {q : I → UQuat} {A : (W.word I).Col}
include h

theorem Isolated.trace (hd : ((w.phase q).lat A).EBase) :
    (((w.phase q).lat A).test 1).energy ≤ traceCost I (Nat.card A.I) f := by
  let d := (w.phase q).lat A
  apply Deg.energy_le_of_growth
  intro x hx
  have u : d.Adm x := hd.adm hx
  rw [u.fd_test, ← β.sum_sq_single, map_sum, LinearMap.sum_apply, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro k _
  let y : I × Fin 2 → ℝ := Pi.single k 1
  have e := h q A y k.1 (fun a ha => by
    by_cases g : a = k
    · rw [g]
    · simp [y,g] at ha)
  have eq : d.test (β.sq y) = (w.probe q y).lat A := by
    exact congrArg d.map (funext (β.sq_dot y))
  have str : (fun j => y (k.1,j)) = Pi.single k.2 1 := by
    funext j; rcases k with ⟨i,l⟩
    simp [y, Pi.single_apply]
  rw [← eq, str] at e
  rw [← u.fd_test]
  simpa only [smul_eq_mul, mul_one] using
    ((hd.test (β.sq_nonneg y)).eBound_of_energy e).bound x hx

end Plane

namespace Sample.Valid

variable {β : Beta} {C : Sheet} [C.Tensor] [C.Length] [C.Rectangle]
  [C.Complete] [C.Linear KB] [C.Ab] [C.Biexact] [C.PureRects] [C.ProductLength]
  [C.Compatible KB] [PowerService] [PowerGradeService]
  {s : Sample C β} (h : s.Valid)
include h

theorem unc_iso : s.unc.Isolated s.ue :=
  fun {_ _ _ _} q B x i hx => (h.isolated_ue q B x i hx).le

theorem cen_iso : s.cen.Isolated s.ce :=
  fun {_ _ _ _} q B x i hx => (h.isolated_ce q B x i hx).le

variable [GradedEI.{1}]

theorem unc : s.unc.WithEI s.e where
  toLaw := h.law_unc
  ei q B := by
    obtain ⟨ord,hc⟩ := h.slices_chain B
    have g := h.plane.ei q (s.baseCol B)
    have base : ((s.unc.phase q).lat B).EBase :=
      Deg.eBase_gradeFil_zero hc g.toLaw (h.filters_phase B q)
        (Deg.Same.of_eq (s.unc_phase B q))
    exact Deg.ei_gradeFil hc g (h.filters_phase B q) (Deg.Same.of_eq (s.unc_phase B q))
      Form.pd_one (Deg.small_of_le (h.unc_iso.trace base))

theorem cen : s.cen.WithEI s.centeredE where
  toLaw := h.law_cen
  ei q B := by
    obtain ⟨ord,hc⟩ := h.slices_chain B
    have g := h.plane.ei q (s.baseCol B)
    rw [Euler.amp, h.centeredE_word, smul_sub]
    have t := Deg.ei_gradeFil_center hc g.toLaw (h.filters_phase B q)
      (Deg.Same.of_eq (s.unc_phase B q)) (h.unc.ei q B)
      (Deg.Same.of_eq (s.cen_phase B q)) (fun x => h.slices_phase B x q)
    simp only [h.slices_mass, mul_smul, ← Finset.smul_sum] at t
    exact t

end Sample.Valid

namespace Sample.Valid

variable {β : Beta} {C : Sheet} [C.Tensor] [C.Length] [C.Rectangle]
  [C.Complete] [C.Linear KB] [C.Ab] [C.Biexact] [C.PureRects] [C.ProductLength]
  [PowerService] [PowerGradeService]
  {s : Sample C β} (h : s.Valid)
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
include h

theorem H_le (p : I → PProbe) (A : (s.W.word I).Col) (B : (s.gr.word I).Col)
    (e : Nat.card A.I = Nat.card B.I) :
    ((s.plane.words.chart p).lat A).H ≤ ((s.unc.words.chart p).lat B).H := by
  intro t
  have l := h.plane.law.law p
  have l' := h.facts_unc.law.law p
  have f : (s.plane.words.chart p).row.Feasible := (h.weak_plane p trivial).feasible
  have g : (s.unc.words.chart p).row.Feasible := (h.weak_unc p trivial).feasible
  rw [l.H_lat, l'.H_lat,
      (h.plane.law.columns p).H l f, (h.facts_unc.law.columns p).H l' g, e]
  refine mul_le_mul_of_nonneg_left (f.H_le_iff.mpr ?_) (by positivity)
  have z := h.grades_unc.link p
  rw [show wordShift (0 : PProbe → s.chain.ι → ℝ) p = 0 by funext x; simp [wordShift]] at z
  obtain ⟨ord,hc⟩ := h.power_chain (I := I)
  have ld : (s.plane.words.chart p).row.Law := l.law trivial
  intro x hx
  have he := l.le hx
  have hy := (z.row.iff _).mpr (ld.gradeFil_reg_cut z.filters 0 hx)
  refine le_trans ?_ (g.score_le_H _ hy)
  rw [Deg.score, Deg.score, hc.len_cut he, z.row.eq hy]
  exact sub_le_sub_right (ld.le_gradeFil z.filters hc hx he) _

end Sample.Valid
end OAI.NumberTheory.BSD.RADCOM.C11
