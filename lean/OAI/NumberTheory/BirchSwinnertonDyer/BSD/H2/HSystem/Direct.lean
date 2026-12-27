module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Grade
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Prox
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Raw.Separation

/-!
# Optimization and array structures

Upon further taxing by finitely many generic references (negative
pairings), the grade inequality still holds for split data. Consequently
the proximal operator commutes with direct sums.

We also record symmetry equivariance, and the tensor expense and objective
formulas. The objective at a tensor point with tensor references is the
sum plus corrections involving the volumes of the references and of
the points. In particular, plugging in the individual optimizers gives
a bound on the optimum on the product.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory MonoidalCategory

namespace BSD.H2.HSystem
open Raw CAT
open scoped NNReal

variable {P : Places} {G : Rig} (S : HSystem P G) (T : Finset P) {A B C : G}
variable {ι : Type*} [Fintype ι]

local notation:max "E" A:max => expenses P.weight (S.solar A) S.h T

section Act
variable (e : A ≅ B) (u : ∀ v, (S.loc v).pt A) (f : ι → S.gen.pt A)

theorem expenses_act (x : S.gen.pt A) :
    E B (fun v => e ◃ u v) (fun i => e ◃ f i) (e ◃ x) = E A u f x := by
  simp [expenses,S.aug_act]

theorem objective_act (x : S.gen.pt A) :
    objective (E B (fun v => e ◃ u v) (fun i => e ◃ f i)) (e ◃ x) =
      objective (E A u f) x := by
  rw [objective,objective,expenses_act, ← S.gen.act_zero e,Device.dist_act]

theorem prox_expenses_act :
    prox (E B (fun v => e ◃ u v) (fun i => e ◃ f i)) = e ◃ prox (E A u f) := by
  symm
  apply ((S.isAR B).isExpense_expenses ..).cone.eq_prox_of_le
  intro y
  rw [objective_act, ← Device.act_symm_act e y,objective_act]
  exact ((S.isAR A).isExpense_expenses ..).cone.prox_le _

end Act

section Block
variable (s : SumFrame A B C)
    (u : ∀ v, (S.loc v).pt A) (w : ∀ v, (S.loc v).pt B)
    (f : ι → S.gen.pt A) (g : ι → S.gen.pt B)

local notation "EC" => E C (fun v => s⟬u v,w v⟭) (fun i => s⟬f i,g i⟭)

theorem expenses_blk (x : S.gen.pt A) (y : S.gen.pt B) :
    EC s⟬x,y⟭ = shareN A B • E A u f x + shareN B A • E B w g y := by
  dsimp only [expenses]
  rw [aug_blk,smul_add,smul_add]
  symm
  rw [add_add_add_comm,Cost.smul_coe,Cost.smul_coe,← WithTop.coe_add,coe_shareN,coe_shareN]
  simp only [pair_blk,Finset.sum_add_distrib,← Finset.mul_sum,mul_neg,neg_add]

theorem expenses_grade (z : S.gen.pt C) :
    shareN A B • E A u f (prj s z) + shareN B A • E B w g (rst s z) ≤ EC z := by
  dsimp only [expenses]
  rw [smul_add,smul_add,add_add_add_comm,Cost.smul_coe,Cost.smul_coe,← WithTop.coe_add,
    coe_shareN,coe_shareN]
  apply add_le_add (S.aug_grade ..)
  rw [WithTop.coe_le_coe,mul_neg,mul_neg,← neg_add,neg_le_neg_iff,
    Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have h := pair_le_render s z (f i) (g i)
  rwa [render,pair_blk] at h

theorem objective_blk (x : S.gen.pt A) (y : S.gen.pt B) :
    objective EC s⟬x,y⟭ =
      shareN A B • objective (E A u f) x + shareN B A • objective (E B w g) y := by
  rw [objective,objective,objective,expenses_blk,← S.gen.blk_zero s,
    S.gen.dist_blk_sq,smul_add,smul_add]
  symm
  rw [add_add_add_comm,Cost.smul_coe,Cost.smul_coe,← WithTop.coe_add,coe_shareN,coe_shareN,
    add_div,mul_div_assoc,mul_div_assoc]

theorem objective_grade (z : S.gen.pt C) :
    shareN A B • objective (E A u f) (prj s z) +
      shareN B A • objective (E B w g) (rst s z) ≤ objective EC z := by
  rw [objective,objective,objective,smul_add,smul_add,add_add_add_comm,
    Cost.smul_coe,Cost.smul_coe,← WithTop.coe_add,coe_shareN,coe_shareN]
  apply add_le_add (S.expenses_grade ..)
  have h := dist_grade_sq s 0 z
  rw [proj_zero,restr_zero] at h
  rw [WithTop.coe_le_coe]
  linarith only [h]

theorem prox_expenses_blk :
    prox EC = s⟬prox (E A u f), prox (E B w g)⟭ := by
  symm
  apply ((S.isAR C).isExpense_expenses ..).cone.eq_prox_of_le
  intro z
  rw [objective_blk]
  apply le_trans _ (S.objective_grade ..)
  exact add_le_add
    (Cost.smul_le (((S.isAR A).isExpense_expenses ..).cone.prox_le _) _)
    (Cost.smul_le (((S.isAR B).isExpense_expenses ..).cone.prox_le _) _)

theorem valMin_expenses_blk :
    valMin EC = share A B * valMin (E A u f) + share B A * valMin (E B w g) := by
  rw [valMin,valMin,valMin,prox_expenses_blk, ← S.gen.blk_zero s,S.gen.dist_blk_sq]
  ring

end Block

/-! ## Tensor formulas -/

/-- Predicted optimizer volume (sum of volumes of all references, with
local weights). -/
@[expose] def expectedVol (u : ∀ v, (S.loc v).pt A) (f : ι → S.gen.pt A) :=
  (∑ v ∈ T, P.weight v * vol (u v)) + ∑ i, vol (f i)

theorem vol_prox_expenses (u : ∀ v, (S.loc v).pt A) (f : ι → S.gen.pt A) :
    vol (prox (E A u f)) = S.expectedVol T u f := by
  have h := ((S.isAR A).isExpense_expenses T u f).vol_prox
  unfold expectedVol
  linarith only [h]

section Tensor
variable (u : ∀ v, (S.loc v).pt A) (w : ∀ v, (S.loc v).pt B)
    (f : ι → S.gen.pt A) (g : ι → S.gen.pt B)

local notation "ET" => E (A ⊗ B) (fun v => u v ⊗ₛ w v) (fun i => f i ⊗ₛ g i)
local notation "a" => S.expectedVol T u f
local notation "b" => S.expectedVol T w g

private theorem reshape {h k : WithTop ℝ} {s t r c d : ℝ}
    (he : s+t = r+c+d) :
    h + k + ↑s + ↑t = (h + ↑r) + (k + ↑c) + ↑d := by
  rw [add_assoc _ (↑s : WithTop ℝ),← WithTop.coe_add,he,WithTop.coe_add,WithTop.coe_add]
  ac_rfl

theorem expenses_ten (x : S.gen.pt A) (y : S.gen.pt B) :
    ET (x ⊗ₛ y) = E A u f x + E B w g y + ↑(-(vol x * b + vol y * a)) := by
  rw [expenses,expenses,expenses,aug,aug,aug,System.Jsum_ten,h_ten,
    add_assoc (S.h x) (↑(-Jsum ..) : WithTop ℝ),
    add_assoc (S.h y),
    ← WithTop.coe_add, ← WithTop.coe_add]
  apply reshape
  simp only [pair_ten,Finset.sum_add_distrib,← Finset.mul_sum,expectedVol]
  ring

theorem objective_ten (x : S.gen.pt A) (y : S.gen.pt B) :
    objective ET (x ⊗ₛ y) = objective (E A u f) x + objective (E B w g) y +
      ↑((vol x - a)*(vol y - b) - a*b) := by
  rw [objective,objective,objective,expenses_ten]
  apply reshape
  rw [norm_ten_sq,Raw.Factor.eq,vol_zero,vol_zero]
  ring

theorem objective_ten_prox :
    objective ET (prox (E A u f) ⊗ₛ prox (E B w g)) =
      ↑(valMin (E A u f) + valMin (E B w g) - a*b) := by
  rw [objective_ten,vol_prox_expenses,sub_self,zero_mul,zero_sub,
    ((S.isAR A).isExpense_expenses ..).cone.prox_value,
    ((S.isAR B).isExpense_expenses ..).cone.prox_value,
    ← WithTop.coe_add,← WithTop.coe_add,sub_eq_add_neg]

theorem valMin_le_ten :
    valMin ET ≤ valMin (E A u f) + valMin (E B w g) - a*b := by
  rw [← WithTop.coe_le_coe,← objective_ten_prox]
  exact ((S.isAR _).isExpense_expenses ..).cone.min_le _

theorem valMin_strong_ten :
    valMin ET + dist (prox ET) (prox (E A u f) ⊗ₛ prox (E B w g)) ^ 2 / 2 ≤
      valMin (E A u f) + valMin (E B w g) - a*b := by
  rw [← WithTop.coe_le_coe,← objective_ten_prox]
  exact ((S.isAR _).isExpense_expenses ..).cone.strong_min _

theorem prox_ten_iff :
    prox ET = prox (E A u f) ⊗ₛ prox (E B w g) ↔
      valMin (E A u f) + valMin (E B w g) - a*b ≤ valMin ET := by
  rw [← WithTop.coe_le_coe,← objective_ten_prox,
    ((S.isAR _).isExpense_expenses ..).cone.objective_le_min_iff]
  exact eq_comm

end Tensor

theorem h_prox_expenses_ne_top (u : ∀ v, (S.loc v).pt A) (f : ι → S.gen.pt A) :
    S.h (prox (E A u f)) ≠ ⊤ := by
  have h : E A u f (prox (E A u f)) ≠ ⊤ := by
    rw [((S.isAR _).isExpense_expenses ..).cone.prox_cost]
    simp
  simpa only [expenses,aug,Ne,WithTop.add_eq_top,WithTop.coe_ne_top,or_false] using h

theorem Q_le_h {m : S.gen.pt A} (hm : S.h m = 0) (x : S.gen.pt A) :
    ↑(S.Q T x m) ≤ S.h x :=
  (S.isAR _).defect_le_height T hm x

section Single
local notation:max "E₁" A:max => expense P.weight (S.solar A) S.h T

theorem prox_expense_act (e : A ≅ B) (u : ∀ v, (S.loc v).pt A) (f : S.gen.pt A) :
    prox (E₁ B (fun v => e ◃ u v) (e ◃ f)) = e ◃ prox (E₁ A u f) := by
  simpa only [expenses_single] using S.prox_expenses_act T e u (fun _ : Unit => f)

theorem h_prox_expense_ne_top (u : ∀ v, (S.loc v).pt A) (f : S.gen.pt A) :
    S.h (prox (E₁ A u f)) ≠ ⊤ := by
  simpa only [expenses_single] using S.h_prox_expenses_ne_top T u (fun _ : Unit => f)

variable (u : ∀ v, (S.loc v).pt A) (w : ∀ v, (S.loc v).pt B)
    (f : S.gen.pt A) (g : S.gen.pt B)

theorem prox_expense_blk (s : SumFrame A B C) :
    prox (E₁ C (fun v => s⟬u v,w v⟭) s⟬f,g⟭) =
      s⟬prox (E₁ A u f), prox (E₁ B w g)⟭ := by
  simpa only [expenses_single] using
    S.prox_expenses_blk T s u w (fun _ : Unit => f) (fun _ => g)

local notation "E₁T" => E₁ (A ⊗ B) (fun v => u v ⊗ₛ w v) (f ⊗ₛ g)

theorem valMin_strong_ten_single :
    valMin E₁T + dist (prox E₁T) (prox (E₁ A u f) ⊗ₛ prox (E₁ B w g)) ^ 2 / 2 ≤
      valMin (E₁ A u f) + valMin (E₁ B w g) -
      ((∑ v ∈ T, P.weight v * vol (u v)) + vol f) *
      ((∑ v ∈ T, P.weight v * vol (w v)) + vol g) := by
  simpa [expenses_single,expectedVol] using
    S.valMin_strong_ten T u w (fun _ : Unit => f) (fun _ => g)

theorem prox_ten_single_iff :
    prox E₁T = prox (E₁ A u f) ⊗ₛ prox (E₁ B w g) ↔
      valMin (E₁ A u f) + valMin (E₁ B w g) -
      ((∑ v ∈ T, P.weight v * vol (u v)) + vol f) *
      ((∑ v ∈ T, P.weight v * vol (w v)) + vol g) ≤ valMin E₁T := by
  simpa [expenses_single,expectedVol] using
    S.prox_ten_iff T u w (fun _ : Unit => f) (fun _ => g)

end Single
end BSD.H2.HSystem

end OAI.NumberTheory.BirchSwinnertonDyer
