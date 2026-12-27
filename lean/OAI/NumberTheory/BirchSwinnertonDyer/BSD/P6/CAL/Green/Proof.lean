module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.L.Air
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.L.Form
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Height
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.X.Proof
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Proof
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Green.Diagonal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Green.Touch

/-!
Paired traces with the arithmetic normalization.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Green

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star Lift Filter
open scoped Real

private def stepper : Riser where
  Holds a b h := ∃ (P : (E 7).pts ℚ) (m n : ℕ),
    Good P m n ∧ a = m ∧ b = n ∧ h = H P
  pos := by
    rintro _ _ _ ⟨P,m,n,g,rfl,rfl,rfl⟩
    exact_mod_cast And.intro g.pos g.lt
  bound := by
    refine ⟨Real.log 4/3,?_⟩
    rintro _ _ _ ⟨P,m,n,g,rfl,rfl,rfl⟩
    exact abs_le.mpr (by have := g.bounds; constructor <;> linarith)
  raise := by
    rintro _ _ _ ⟨P,m,n,g,rfl,rfl,rfl⟩
    have hn : n^2 ≤ m^2 := Nat.pow_le_pow_left g.lt.le _
    exact ⟨_,_,_,g.dup,by simp,by simp [Nat.cast_sub hn], (H_dup _).symm⟩

private lemma stepper_hits : AtHeight (H G) :=
  ⟨stepper, _,_,_,G_good,by norm_num,by norm_num,
    (H_add_root _ ((dup_zero_E _).mpr (y_Dplus ..))).symm⟩

private def keyScore : Score where
  a := L.nu
  ne := L.nu_ne
  Reg u := L.air u ≠ 0
  X u := x (L.air u)
  Y u := y (L.air u)
  reg_iff u := not_congr (L.air_kernel u)
  periodic_X h u := by dsimp only; rw [map_add, not_ne_iff.mp h, add_zero]
  periodic_Y h u := by dsimp only; rw [map_add, not_ne_iff.mp h, add_zero]
  deriv_X h := by rw [neg_mul]; exact (L.air_x h).2
  deriv_Y h := (L.air_y h).2
  pole_X := L.air_poles.1
  pole_Y := L.air_poles.2
  curve _ := eqnE4 _
  double _ := by rw [two_mul, map_add]; exact not_congr (dup_zero_E4 _)
  double_X _ _ := by rw [two_mul, map_add]; exact x_dup_E4 _
  barrier := Lift.constant
  F := L.F
  f := L.f
  tune := (E 1).primitive_spool
  f_ne := X.f_ne
  regular := X.visit_ne
  nowhere z := mul_ne_zero (X.visit_y_ne z) (sub_ne_zero.mpr (X.visit_x_ne z))
  lands_iff z w := by
    rw [map_sub, not_ne_iff, sub_eq_zero, eq_comm]
    exact X.visit_eq_iff.symm
  label := X.visit_cm.1
  noFix := Lift.no_fixed
  hecke hm z := by
    rw [L.F_hecke hm.prime (by rcases hm with rfl | rfl <;> decide)]
    rcases hm with rfl | rfl
    · rw [L.an_five]
      norm_num
    · rw [L.an_thirteen]
      norm_num
  head := by
    obtain ⟨g,a,h,b,d⟩ := L.F_cap_inf
    exact ⟨g,a,b,d,Eventually.of_forall h⟩
  cap γ hγ := by
    obtain ⟨g,a,h⟩ := L.F_cap γ
    refine ⟨g,a,X.cap_ne hγ ?_,Eventually.of_forall h⟩
    rw [funext h]
    exact a.continuousAt.tendsto.comp (Note.q (show (0:ℝ)<32 by norm_num)).van

public theorem exists_duet :
    ∃ h g, Shadow (4 * (π:ℂ)^2 * (-32) / L.area) L.f h ∧ Peals g ∧ g cm = 4 * H G := by
  have e : 4 * (π:ℂ)^2 * (-32) / L.area = 4 * π * freq L.nu * (-32:ℂ) := by
    rw [L.area_eq, freq, Complex.sq_norm]
    push_cast
    ring
  rw [e]
  exact ⟨_,_,keyScore.hands_shadow,keyScore.chime_peals,keyScore.chime_cm stepper_hits⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Green
