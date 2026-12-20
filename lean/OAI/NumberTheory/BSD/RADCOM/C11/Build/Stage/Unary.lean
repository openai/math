module
public import OAI.NumberTheory.BSD.RADCOM.C11.Build.Stage.Law
public import OAI.NumberTheory.BSD.RADCOM.C11.Build.Stage.Isolate
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Variance
import OAI.NumberTheory.BSD.RADCOM.C11.Graded.GradeEnergy
import OAI.NumberTheory.BSD.RADCOM.C11.Graded.ColAmp
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Product

/-!
# Exact energies on isolated coordinates
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Sample
open Energy Sheet

variable {β : Beta} {C : Sheet} [C.Tensor] [C.Length] [C.Complete] (s : Sample C β)

/-- Centered unary energy. -/
@[expose] def ce (x : Fin 2 → ℝ) : ℝ := (s.withinV x).toReal / 2

/-- Uncentered unary energy. -/
@[expose] def ue (x : Fin 2 → ℝ) : ℝ :=
  s.ce x + (∑ i, s.chain.mass i * (s.g i).quad x ^ 2) / 2

theorem within_probe (p : PProbe) :
    (s.plane.words.letter p).single.withinV s.chain = s.withinV p.x := by
  rw [letter_probe]; rfl

namespace Valid
variable [C.Rectangle] [C.Linear KB] {s} (h : s.Valid)
include h

theorem letter_reg (p) : (s.plane.words.letter p).single.ChainReg s.chain :=
  ⟨h.regular.lo, h.regular.hi⟩

theorem letter_base (p) : (s.plane.words.letter p).single.EBase :=
  (h.plane.law.law_letter p).eBase_lat trivial

theorem within_nonneg (x) : 0 ≤ s.withinV x := by
  exact ((h.letter_base _).withinV_nonneg (h.letter_reg _)).trans_eq (s.within_probe ⟨1,x⟩)

theorem within_coe (x) : ((2 * s.ce x : ℝ) : EReal) = s.withinV x := by
  rw [ce, mul_div_cancel₀ _ (by norm_num)]
  exact EReal.coe_toReal (h.finite x) (ne_bot_of_le_ne_bot (by simp) (h.within_nonneg x))

variable [C.Ab] [C.Biexact] [C.PureRects] [C.ProductLength]
    [PowerGradeService]

omit h [PowerGradeService] in
private theorem half {x : EReal} {y : ℝ} (e : 2 * x = ((2 * y : ℝ) : EReal)) :
    x = y := by
  have t := congrArg (((1/2 : ℝ) : EReal) * ·) e
  rw [← mul_assoc, ← EReal.coe_mul, ← show ((2 : ℝ) : EReal) = 2 from @EReal.coe_natCast 2,
    ← EReal.coe_mul, ← mul_assoc] at t
  norm_num at t
  exact t

theorem letter_ce (p) :
    (s.cen.words.letter p).single.energy = s.ce p.x := by
  apply half
  rw [h.within_coe, ← s.within_probe p, (h.letter_base p).withinV_eq_energy (h.letter_reg p)]
  simp only [letter_mean]
  exact congrArg (2 * ·) (Deg.energy_toFil (h.letter_base p)
    (h.filters.filters p) (h.graded.letter_cen p).row)

theorem letter_ue (p) :
    (s.unc.words.letter p).single.energy = s.ue p.x := by
  apply half
  rw [ue, mul_add, mul_div_cancel₀ _ (by norm_num), EReal.coe_add, h.within_coe,
    ← s.within_probe p]
  simp only [← s.letter_mean p]
  rw [← Deg.betweenV, Deg.withinV_add, (h.letter_base p).energy_grade (h.letter_reg p)]
  exact congrArg (2 * ·) (Deg.energy_toFil_zero (h.letter_base p)
    (h.filters.filters p) (h.graded.letter_unc p).row)

variable [PowerService] [C.Compatible KB] {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

theorem isolated_ce (q : I → UQuat) (A) (x : I × Fin 2 → ℝ) (i : I)
    (hx : ∀ a, x a ≠ 0 → a.1 = i) :
    ((s.cen.probe q x).lat A).energy =
      ((Nat.card A.I * s.ce (fun j => x (i,j)) : ℝ) : EReal) := by
  rw [h.law_cen.isolated x i hx h.weak_cen, h.letter_ce, EReal.coe_mul,
    EReal.coe_natCast]

theorem isolated_ue (q : I → UQuat) (A) (x : I × Fin 2 → ℝ) (i : I)
    (hx : ∀ a, x a ≠ 0 → a.1 = i) :
    ((s.unc.probe q x).lat A).energy =
      ((Nat.card A.I * s.ue (fun j => x (i,j)) : ℝ) : EReal) := by
  rw [h.law_unc.isolated x i hx h.weak_unc, h.letter_ue, EReal.coe_mul,
    EReal.coe_natCast]

end Valid
end OAI.NumberTheory.BSD.RADCOM.C11.Sample
