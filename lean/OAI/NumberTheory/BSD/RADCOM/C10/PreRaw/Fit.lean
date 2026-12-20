module
public import OAI.NumberTheory.BSD.RADCOM.C10.PreRaw.Unary
import OAI.NumberTheory.BSD.RADCOM.C03.Stack.Slope
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawConv
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.GoodSplit
import OAI.NumberTheory.BSD.RADCOM.QMat.Analysis
import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Length

/-!
# Centering and support of word slopes
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Engine
open Sheet Diag OAI.NumberTheory.HeckeWeil.AR C11 Word Cfg
open scoped Quaternion

set_option linter.unusedSectionVars false

variable [UPTheory] [Pack.Theory.{1}] [Coh.ChartTheory]
namespace Letter
variable {E : Engine} (L : Letter E)
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable [Nonempty I] [Nonempty J] [Nonempty K]
variable [DecidableEq I] [DecidableEq J] [DecidableEq K]

private structure Bound (s : SLaw) (m b : ℝ) : Prop where
  mass : s.mass = m
  lower : s.Lower (-b)
  upper : s.Upper b
  moment : s.moment = 0

private theorem Bound.start {s : SLaw} {b g : ℝ} (m : s.mass = 1)
    (l : s.Lower 0) (u : s.Upper b) (e : s.moment = g) :
    Bound (s.shift (-g)) 1 b := by
  have h₁ : 0 ≤ g := by simpa [e] using l.moment
  have h₂ : g ≤ b := by simpa [m, e] using u.moment
  constructor
  · simpa
  · rw [SLaw.lower_iff,SLaw.put_shift, ← SLaw.lower_iff]
    exact l.mono (by linarith)
  · rw [SLaw.upper_iff,SLaw.call_shift, ← SLaw.upper_iff]
    exact u.mono (by linarith)
  · simp [m,e]

private theorem Bound.mul {s t b c} (h : Bound s 1 b) (k : Bound t 1 c) :
    Bound (s*t) 1 (b+c) :=
  ⟨by simp [h.mass,k.mass], by rw [neg_add]; exact h.lower.mul k.lower, h.upper.mul k.upper,
   by simp [h.moment,k.moment]⟩

private theorem Bound.amp {s b} (h : Bound s 1 b) (n : ℕ) :
    Bound (n • s) n b := by
  induction n with
  | zero => constructor <;> simp
  | succ n ih =>
    rw [succ_nsmul]
    exact ⟨by rw [SLaw.mass_add,ih.mass,h.mass,Nat.cast_succ],
      (SLaw.lower_add_iff ..).mpr ⟨ih.lower,h.lower⟩,
      (SLaw.upper_add_iff ..).mpr ⟨ih.upper,h.upper⟩, by rw [SLaw.moment_add,ih.moment,h.moment,add_zero]⟩

private theorem bound_letter (x) :
    Bound (E.D.slope (L.realize.obj (.H x))) 1 (L.β.val⁻¹ * ‖x‖^2) := by
  have g := E.law.read L.a L.s.y
  have s := (g.full x).segment (L.h.lo.reg x) (L.h.hi.reg x) L.s.s.lo_le_hi
  rw [L.obj]
  change Bound (E.D.slope (E.obj L.s (allH (pad L.a x)) (-L.g.quad x))) _ _
  rw [L.live.slope]
  refine Bound.start ?_ (L.h.lower x) (L.h.upper x) ?_
  · rw [s.mass, ← L.on.slice.rk_obj,L.h.obj,L.h.rk]
  · rw [s.moment, ← g.quadratic L.h.lo, ← g.quadratic L.h.hi,
      ← HMat.sub_quad, L.h.mean]

private theorem bound_word :
    ∀ (I : Type) [Fintype I] [Nonempty I] (p : I → QCol L.σ),
      Bound (E.D.slope (L.realize.wordObj fun i => .H (p i))) 1
        (∑ i, L.β.val⁻¹ * ‖p i‖^2) := by
  apply GoodSplit.induction
  · intro I _ _ p
    rw [L.realize.wordObj_unary _ default, Fintype.sum_unique]
    exact L.bound_letter _
  · intro I J K _ _ _ _ _ _ h k e s p
    rw [Realize.wordObj, s.ten, ← Equiv.sum_comp e, Fintype.sum_sum_type]
    have l := (L.valid.form_word fun j => .H (p (e (.inl j)))).bundle
    have r := (L.valid.form_word fun k => .H (p (e (.inr k)))).bundle
    unfold Realize.wordObj at l r
    rw [E.D.slope_mul l r]
    exact (h _).mul (k _)

variable (A : (L.W I).Col)

private theorem bound (x) :
    Bound (L.hor A x).slope (Nat.card A.I) (L.β.val⁻¹ * ‖x‖^2) := by
  have n : ‖x‖^2 = ∑ i, ‖separate x i‖^2 := by
    rw [QMat.norm_sq_eq_sum (QMat.rows_univ x) (QMat.cols_univ x),
      Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ =>
      (QMat.norm_sq_eq_sum (QMat.rows_univ (separate x i)) (QMat.cols_univ _)).symm
  change Bound (E.D.slope (E.D.amp A (L.realize.wordObj (L.hm x)))) _ _
  rw [n, Finset.mul_sum, (L.valid.form_word _).slope_amp]
  exact (L.bound_word I (separate x)).amp _

theorem rk : A.total.rk = Nat.card A.I :=
  ((L.full_hor A 0).mass).symm.trans (L.bound A 0).mass

theorem deg_full : (L.vd A).deg A.total.full = 0 := by
  refine HMat.eq_of_quad fun x => ?_
  rw [HMat.zero_quad, ← L.deg (L.full A), ← (L.full_hor A x).moment,
    (L.bound A x).moment]

theorem zero_total : L.quat.words.ZeroTotal :=
  fun p B => show ((L.vd B).deg _).quad (combine p) = 0 from by rw [L.deg_full,HMat.zero_quad]

theorem fit : L.display.Fit L.β where
  mass := L.rk
  fit A := by
    have t (x) : Bound ((L.display.cell A).h x).slope (Nat.card A.I) (L.β.val⁻¹ * ‖x‖^2) :=
      (L.slope_display A x).symm ▸ L.bound A x
    exact ⟨L.deg_full A, fun x => (t x).lower, fun x => (t x).upper⟩

end Letter
end OAI.NumberTheory.BSD.RADCOM.C10.Engine
