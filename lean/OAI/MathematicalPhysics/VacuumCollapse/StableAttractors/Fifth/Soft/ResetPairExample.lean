module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Soft.ResetSoft
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthFarTemplates
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Far.Factory

-- internal

/-!
# Two-quartet detector

A rational center-of-momentum example with two independent soft responses.
Each quartet consists of two opposite pairs; all momenta lie in the xy plane.
Apertures, wire designs and placement constraints are not imposed here. The
example is in an open rank locus, for use with generic designs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Soft

set_option autoImplicit false

noncomputable section

open Far Far.StarGate

-- begin internal

private def lab (x y : ℝ) : Label where
  dir := ![x, y, 0]
  freq := 1
  e₁ := ![-y, x, 0]
  e₂ := ![0, 0, 1]

private lemma ok_lab (x y : ℝ) (h : x^2 + y^2 = 1) : (lab x y).Ok := by
  refine ⟨zero_lt_one, ?_, ?_⟩
  · funext i j
    fin_cases i <;> fin_cases j <;>
      simp [Label.rows, lab, Mat.mm, Mat.tp, Mat.one, Fin.sum_univ_three] <;>
      linarith only [h]
  · rw [Mat.det, Matrix.det_fin_three]
    simp [Label.rows, lab, Mat.toMatrix]
    linear_combination h

-- Numerators with common denominator 65.

private def px : Bool → Fin 4 → ℤ
  | false => ![39, -39, -52, 52]
  | true => ![25, -25, -60, 60]

private def py : Bool → Fin 4 → ℤ
  | false => ![52, -52, 39, -39]
  | true => ![60, -60, 25, -25]

private def table (b : Bool) (i : Fin 4) : Label :=
  lab (px b i / 65) (py b i / 65)

private lemma table_ok (b : Bool) (i : Fin 4) : (table b i).Ok := by
  apply ok_lab
  have : ∀ b i, px b i ^ 2 + py b i ^ 2 = 65 ^ 2 := by decide
  rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (by norm_num)]
  exact_mod_cast this b i

private lemma table_inj : Function.Injective (fun p : Bool × Fin 4 => (table p.1 p.2).dir) := by
  have h : ∀ (a b : Bool × Fin 4), px a.1 a.2 = px b.1 b.2 → a = b := by decide
  intro x y e
  apply h
  have he : (px x.1 x.2 : ℝ) / 65 = (px y.1 y.2 : ℝ) / 65 := congrFun e 0
  exact Int.cast_injective ((div_left_inj' (by norm_num : (65 : ℝ) ≠ 0)).mp he)

private lemma table_res (b : Bool) :
    (table b 0).cov + (table b 1).cov - (table b 2).cov = (table b 3).cov := by
  funext i
  simp only [Label.cov, table, lab, one_smul, X.cons, Pi.sub_apply, Pi.add_apply]
  cases b <;> fin_cases i <;> norm_num [px, py, Matrix.cons_val_two, Matrix.cons_val_three]

private lemma table_good : Good (fun b i => Label.ray (table b i)) := by
  have hd (b : Bool) (i : Fin 4) : dotProduct pole (Label.ray (table b i)) = -1 := by
    simp [dotProduct, Fin.sum_univ_four, pole, Label.ray, table, lab, X.cons]
  refine ⟨fun b i => by rw [hd]; norm_num, ?_⟩
  unfold det row leg
  simp only [hd, stress_basis]
  norm_num [Label.ray, table, lab, X.cons, px, py, Matrix.cons_val_two, Matrix.cons_val_three]

private def model (b : Bool) : Collision 3 :=
  ⟨fun i => table b i.castSucc, table b 3⟩

private lemma model_ok (b : Bool) : (model b).Ok where
  arity := .inl rfl
  leaf i := table_ok ..
  out := table_ok ..
  inj := fun i j e => Fin.castSucc_injective _
    (congrArg Prod.snd (@table_inj (b, i.castSucc) (b, j.castSucc) e))
  sep i e := (Fin.castSucc_lt_last i).ne
    (congrArg Prod.snd (@table_inj (b, i.castSucc) (b, 3) e))
  resonance := by
    rw [Fin.sum_univ_three]
    change (1 : ℤ) • _ + (1 : ℤ) • _ + (-1 : ℤ) • _ = _
    rw [one_smul, one_smul, neg_smul, one_smul, ← sub_eq_add_neg]
    exact table_res b

private lemma model_leg (b : Bool) (i : RayId 3) :
    ∃ j, (model b).atLeg i = table b j := by
  cases i
  · exact ⟨3, rfl⟩
  · rename_i i; exact ⟨i.castSucc, rfl⟩

private lemma model_sep (i j : RayId 3) :
    ((model false).atLeg i).dir ≠ ((model true).atLeg j).dir := by
  obtain ⟨a, ha⟩ := model_leg false i
  obtain ⟨b, hb⟩ := model_leg true j
  rw [ha, hb]
  intro e
  cases @table_inj (false, a) (true, b) e

-- end internal

public lemma continuous_rays : Continuous rays := /-impl-/ by
  have hr := Label.continuous_ray
  apply continuous_pi
  intro i
  fin_cases i
  · exact hr.comp (show Continuous (fun c : Collision 3 => c.leaf 0) by fun_prop)
  · exact hr.comp (show Continuous (fun c : Collision 3 => c.leaf 1) by fun_prop)
  · exact hr.comp (show Continuous (fun c : Collision 3 => c.leaf 2) by fun_prop)
  · exact hr.comp Collision.continuous_out

/-- Detector gate kinematics. -/
public theorem exists_pair : ∃ L : Addr → Label,
    Good (fun b => rays (pair.collision L (key b))) ∧
    ∀ K : Scale, Clear K pair.recipe pair.ins pair.outs L := /-impl-/ by
  have hopen : IsOpen {c : Bool → Collision 3 | Good (fun b => rays (c b))} :=
    Good.isOpen.preimage (continuous_pi fun b => continuous_rays.comp (continuous_apply b))
  have hmod : Good (fun b => rays (model b)) := by
    convert table_good using 1
    funext b i
    fin_cases i <;> rfl
  obtain ⟨ε, hε, H⟩ := Metric.isOpen_iff.mp hopen model hmod
  obtain ⟨L, hL, hL', hclear⟩ := StarGate.dense_pair (model_ok false) (model_ok true) model_sep hε
  refine ⟨L, H (show (fun b => pair.collision L (key b)) ∈ _ from ?_), hclear⟩
  apply (dist_pi_lt_iff hε).mpr
  intro b; cases b
  · exact hL
  · exact hL'

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Soft
