module

public import OAI.NumberTheory.Langlands.VelocityLaws
public import OAI.NumberTheory.Langlands.CForm.Chip
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.ScoreAlgebra

/-!
# Exact threshold formula
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.CForm
open scoped Ac
open EBT

universe u
variable [GenericKit.{u}] [VelocityKit.{u}]
variable {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable {P Q : FG C}
variable {x y : CForm P} {F : Score2 (Sb P)} {a b t : ℝ}


omit [VelocityKit] in
theorem ge_mul (F : Score2 (Sb P)) (ht : 0 < t) (s : ℝ) :
    (F.scale t).ge s = F.ge (s/t) :=
  Score.ge_scale F.toScore ht s

omit [VelocityKit] in
theorem scale_zero (F : Score2 (Sb P)) : F.scale 0 = 0 :=
  Score2.ext (congrArg Score.ge (Score.scale_zero F.toScore))

theorem ray_restrict (ht : 0 ≤ t) (s : ℝ) :
    restrict (F.ge s).incl_monic (eshift x (t*s)) ≤
      restrict (F.ge s).incl_monic (advance x (F.scale t)) := by
  rcases ht.eq_or_lt with rfl|ht
  · simp [scale_zero]
  have h := advance_le.mp (show advance x (F.scale t) ≤ _ from le_rfl) (t*s)
  have e : (F.scale t).ge (t*s) = F.ge s := by
    rw [ge_mul _ ht,mul_div_cancel_left₀ s ht.ne']
  rwa [e] at h

/-- P1 calculus:ray in direct-image form, taking the floor to be
the base shifted by the lower score bound. -/
theorem ray_formula (x : CForm P) (ab : a ≤ b) (h : F.InRange a b) (ht : 0 ≤ t) :
    IsLUB ((fun s => chip (eshift x (t*a)) (F.ge s) (t*s - t*a)) '' Set.Icc a b)
      (advance x (F.scale t)) := by
  constructor
  · rintro _ ⟨s,-,rfl⟩
    rw [chip_le, eshift_add, add_sub_cancel]
    exact ⟨(advance_inRange x (F := F.scale t) (h.scale ht)).1, ray_restrict ht _⟩
  intro y u
  have floor : eshift x (t*a) ≤ y :=
    (le_chip ..).trans (u ⟨a, ⟨le_rfl,ab⟩, rfl⟩)
  rcases ht.eq_or_lt with rfl|ht
  · simpa [scale_zero] using floor
  rw [advance_le]
  intro z
  let s := z/t
  have e : t*s = z := mul_div_cancel₀ _ ht.ne'
  rw [ge_mul _ ht]
  rcases le_or_gt s a with l|l
  · exact mono_restrict _ ((eshift_mono le_rfl
      (e.ge.trans (mul_le_mul_of_nonneg_left l ht.le))).trans floor)
  rcases le_or_gt s b with r|r
  · have c := ((chip_le _ _).mp (u ⟨s,⟨l.le,r⟩,rfl⟩)).2
    rwa [eshift_add, add_sub_cancel,e] at c
  rw [h.ge_eq_bot r, le_restrict]
  have e : (⊥ : Sb P).incl = 0 := by
    apply Mor.ext; intro v
    simpa [-Sb.incl_mem] using (⊥ : Sb P).incl_mem v
  exact (congrArg (Integral _ y) e).mpr (integral_zero ..)

end OAI.NumberTheory.Langlands.CForm
