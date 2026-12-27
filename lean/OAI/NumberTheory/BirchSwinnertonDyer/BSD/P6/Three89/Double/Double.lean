module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Curves
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Differential
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Swing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Charge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.ChargeAccess

/-! # The negative volume shifts for E,F₀ → F₁,F₁, doubled -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Double

open Common WeierstrassCurve _root_.CategoryTheory CategoryTheory Module
open P4 Lambda Pool

local notation "Ω" => AlgebraicClosure ℚ

def basis (d : ℤ) : Basis (Fin 1) ℚ (C d).toGS.Lie :=
  (Basis.singleton _ _).map (Star.dt (W d)).symm

structure Leg (d : ℤ) where
  c : VariableChange Ω
  eqn : c • (W (-4)).map (algebraMap ℚ Ω) = (W d).map (algebraMap ℚ Ω)

namespace Leg
variable {d : ℤ} (L : Leg d)

def iso : (C d).toGS.bc (algebraMap ℚ Ω) ≅ F1.toGS.bc (algebraMap ℚ Ω) :=
  Star.changeIso _ L.eqn

def map : (C d).toGS.HomOver F1.toGS Ω := L.iso.hom

lemma isogeny : L.map.IsIsogeny :=
  ⟨1,one_pos,L.iso.inv,by rw [map, Iso.hom_inv_id, one_smul],
    by rw [map, Iso.inv_hom_id, one_smul]⟩

lemma one (d : ℤ) :
    Star.dtOver (W d) Ω ((C d).toGS.lieBasisOver Ω (basis d) 0) = 1 := by
  rw [GS.lieBasisOver_apply]
  refine (Star.dtOver_extend _ _).trans ?_
  simp [basis]
  exact congrArg (algebraMap ℚ Ω) ((Star.dt (W d)).apply_symm_apply 1) |>.trans (map_one _)

lemma determinant :
    (differential (basis d) (basis (-4)) L.map).det = (L.c.u:Ω)⁻¹ := by
  let v := (C d).toGS.lieBasisOver Ω (basis d) 0
  have e : L.map.lie v = (L.c.u:Ω)⁻¹ • (C (-4)).toGS.lieBasisOver Ω (basis (-4)) 0 := by
    apply (Star.dtOver (W (-4)) Ω).injective
    rw [map_smul,one]
    refine (Star.dt_change _ L.eqn _).trans ?_
    rw [Units.val_inv_eq_inv_val]
    exact congrArg ((L.c.u:Ω)⁻¹ * ·) (one d)
  rw [Matrix.det_fin_one,differential,LinearMap.toMatrix_apply,e,map_smul,Basis.repr_self]
  simp

variable {ct : Context} (P : Pool ct)

def shift : Place ℚ → ℝ :=
  (P.swing (basis d) (basis (-4)) (Frame.base _ _) L.isogeny).shift

lemma log : L.shift P = P.alphaShift (L.c.u:Ω)⁻¹ := by
  rw [shift,swing_shift,determinant]

lemma entry : Key.entry (L.shift P) = P.stamp (C d).toGS - P.stamp F1.toGS :=
  P.entry_swing ..

end Leg

def first (u : Ω) (hu : u^2 = -4) : Leg 1 where
  c := ⟨Units.mk0 u (by rintro rfl; norm_num at hu), 0, 0, u^3/2⟩
  eqn := by
    rw [map_model,map_model]
    have h : u ≠ 0 := by rintro rfl; norm_num at hu
    have h4 : u^4 = 16 := by linear_combination (u^2-4)*hu
    have h6 : (u^3/2)^2 = -16 := by linear_combination (u^4-4*u^2+16)*hu/4
    ext <;> norm_num [model,variableChange_def,hu,h4,h6]
    field_simp

def second (v : Ω) (hv : v^2 = 2) : Leg (-2) where
  c := ⟨Units.mk0 v (by rintro rfl; norm_num at hv), 0, 0, 0⟩
  eqn := by
    rw [map_model,map_model]
    have h4 : v^4 = 4 := by linear_combination (v^2+2)*hv
    have h6 : v^6 = 8 := by linear_combination (v^4+2*v^2+4)*hv
    ext <;> norm_num [model,variableChange_def,hv,h4,h6]

variable {ct : Context} (P : Pool ct)
variable (u : Ω) (hu : u^2 = -4) (v : Ω) (hv : v^2 = 2)

def shift : Place ℚ → ℝ :=
  (first u hu).shift P + (second v hv).shift P

include hu hv

lemma shift_double :
    2 • shift P u hu v hv = logVector (-1/8) := by
  rw [shift,Leg.log,Leg.log,
    ← P.alphaShift_mul (inv_ne_zero (Units.ne_zero _)) (inv_ne_zero (Units.ne_zero _)),
    ← P.alphaShift_pow (mul_ne_zero (inv_ne_zero (Units.ne_zero _)) (inv_ne_zero (Units.ne_zero _)))]
  rw [← P.alphaShift_rat (by norm_num)]
  congr 1
  change (u⁻¹ * v⁻¹)^2 = _
  rw [mul_pow,inv_pow,inv_pow,hu,hv]
  norm_num

lemma table :
    let s := shift P u hu v hv
    s (.finite ⟨3,by decide⟩) = 0 ∧
    s (.finite ⟨2,by decide⟩) = 3/2 * Real.log 2 ∧
    s (.infinite ratInf) = -3/2 * Real.log 2 := by
  let s := shift P u hu v hv
  have rule (w : Place ℚ) : 2 * s w = -(3 * Real.log ‖(2:w.Completion)‖) := by
    have := congrFun (shift_double P u hu v hv) w
    rw [logVector,show -(1:ℚ)/8 = -((2:ℚ)^3)⁻¹ by norm_num,
      map_neg,map_inv₀,map_pow,map_ofNat,norm_neg,norm_inv,norm_pow,Real.log_inv,Real.log_pow] at this
    simpa [s] using this
  refine ⟨?_,?_,?_⟩
  · have m := rule (.finite ⟨3,by decide⟩)
    change _ = -(3 * Real.log ‖(2:ℚ_[3])‖) at m
    have h : ‖(2:ℚ_[3])‖ = 1 := by
      simpa using (Padic.norm_natCast_eq_one_iff (p:=3) (n:=2)).mpr (by decide)
    simpa [h] using m
  · have m := rule (.finite ⟨2,by decide⟩)
    change _ = -(3 * Real.log ‖(2:ℚ_[2])‖) at m
    have h : ‖(2:ℚ_[2])‖ = (2:ℝ)⁻¹ := by simpa using Padic.norm_p (p:=2)
    rw [h,Real.log_inv] at m
    linarith
  · have m := rule (.infinite ratInf)
    change _ = -(3 * Real.log ‖(2:ℝ)‖) at m
    norm_num at m
    linarith

omit hu hv

lemma cancelled :
    2 • (P.stamp E.toGS - P.stamp F1.toGS + (P.stamp F0.toGS - P.stamp F1.toGS)) = 0 := by
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (-4:Ω) (by decide : 0 < 2)
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (2:Ω) (by decide : 0 < 2)
  have k := entry_logVector ct (by norm_num : -(1:ℚ)/8 ≠ 0)
  rw [← shift_double P x hx y hy, shift, map_nsmul,map_add,Leg.entry,Leg.entry] at k
  exact k

lemma degree (B : Basin) :
    B.degree E.toGS - B.degree F1.toGS + (B.degree F0.toGS - B.degree F1.toGS) = 0 := by
  simp only [Basin.degree,Basin.lambda_eq,charge_eq_reduce]
  have k := congrArg reduce (cancelled B.pool)
  rw [map_nsmul,map_add,map_sub,map_sub,map_zero] at k
  have := congrArg Lambda.real (class_cancel (by decide) k)
  rwa [map_add,map_sub,map_sub,map_zero] at this

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Double
