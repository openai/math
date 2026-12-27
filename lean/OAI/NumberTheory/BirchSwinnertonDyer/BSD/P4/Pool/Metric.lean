module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.ChargeAccess
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Swing


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
open Common _root_.CategoryTheory CategoryTheory Log Lambda
open Graph Module SharedCat Real P3.Vol
variable {C : Context} (P : Pool C) (Y : GS ℚ) [Y.IsSplitSemiAV]

abbrev Index (Y : GS ℚ) := Fin (finrank ℚ Y.Lie)

abbrev Hodge (Y : GS ℚ) := Y.Lie [⋀^(Index Y)]→ₗ[ℚ] ℚ

structure Model (C : Context) (X : QForm C.R.sat) where
  obj : QForm C.R.sat
  via : obj ≅ X

instance (C : Context) (X : QForm C.R.sat) : Inhabited (Model C X) :=
  ⟨⟨X,Iso.refl X⟩⟩

/-- Any integral model of J, also any integral model of the
target power in local Lie coordinates. -/
structure Origins where
  source : Model C (Lambda.model (P.J Y.primary)).toQ
  power : QForm C.R.sat
  coords : Fixture (Index Y) C.R.W.toQ power

namespace Origins

open CategoryTheory.Limits in
/-- For example, take as target model simply the sum of models on W. -/
def standard (s : Model C (Lambda.model (P.J Y.primary)).toQ) (m : Model C C.R.W.toQ) :
    Origins P Y where
  source := s
  power := (⨁ fun _ : Index Y => m.obj.model).toQ
  coords := ((Fixture.standard _ _).image (Form.rat _)).pre m.via.symm

instance : Inhabited (Origins P Y) := ⟨standard P Y default default⟩

variable {P Y} (o : Origins P Y)

def path (b : Basis (Index Y) ℚ Y.Lie) : Lambda.Path o.power o.source.obj :=
  ((P.lieFrame Y b).path o.coords).trans (.ofIso o.source.via.symm)

/-- Local λ. -/
def shift (b : Basis (Index Y) ℚ Y.Lie) : Place ℚ → ℝ :=
  (o.path b).shift


lemma path_key (b) : (o.path b).key = P.stamp Y := by
  rw [path,Path.key_trans,Frame.path_key,lieFrame_key,Path.key_ofIso,add_zero]

lemma cl_shift (b) : cl (o.shift b) = P.charge Y := by
  rw [charge_eq_reduce, ← path_key o b, shift, ← Path.val_eq]; rfl

def gauge (v : Place ℚ) (η : Hodge Y) : ℝ :=
  let b := Module.finBasis ℚ Y.Lie
  exp (-o.shift b v) * ‖algebraMap ℚ v.Completion (η b)‖

variable (v : Place ℚ)

lemma shift_change (b b' : Basis (Index Y) ℚ Y.Lie) :
    o.shift b' v = o.shift b v - log ‖algebraMap ℚ v.Completion (b'.det b)‖ := by
  have hf := GS.NatHom.IsIsogeny.of_isIso
    (𝟙 _ : Y.HomOver Y (AlgebraicClosure ℚ))
  have h := det_differential_baseChange b b' (𝟙 Y)
  rw [GS.id_lie, LinearMap.toMatrix_id_eq_basis_toMatrix] at h
  change (differential b b' (𝟙 _)).det = algebraMap _ _ (b'.det b) at h
  have he := congrFun (P.swing_rational b b'
    (o.coords.pre ((Lat.toQFunctor _).mapIso (tileIso C.R))) hf h) v
  rw [swing, Path.shift_trans, Path.shift_trans, Path.shift_symm,
    Pi.add_apply, Pi.add_apply, Pi.neg_apply, Path.shift_ofIso,
    asIso_hom, lieArrow_id, projectQ_id, (QForm.haar _ v).iso_id trivial, logVector] at he
  simp only [shift,path,Path.shift_trans,Pi.add_apply,Frame.path]
  linarith

lemma gauge_eq (η : Hodge Y) (b' : Basis (Index Y) ℚ Y.Lie) :
    o.gauge v η = exp (-o.shift b' v) * ‖algebraMap ℚ v.Completion (η b')‖ := by
  let b := Module.finBasis ℚ Y.Lie
  have e : η b = η b' * b'.det b := by
    conv_lhs => rw [AlternatingMap.eq_smul_basis_det b' η]
    simp
  change exp _ * ‖algebraMap ℚ v.Completion (η b)‖ = _
  rw [e,map_mul,norm_mul,o.shift_change v b b',neg_sub,exp_sub,exp_log,exp_neg]
  · ring
  exact norm_pos_iff.mpr ((map_ne_zero _).mpr (b'.isUnit_det b).ne_zero)

lemma det (b : Basis (Index Y) ℚ Y.Lie) :
    o.gauge v b.det = exp (-o.shift b v) := by
  rw [gauge_eq _ _ _ b, b.det_self,map_one,norm_one,mul_one]

lemma smul (η : Hodge Y) (a : ℚ) :
    o.gauge v (a • η) = ‖algebraMap ℚ v.Completion a‖ * o.gauge v η := by
  simp only [gauge, AlternatingMap.smul_apply, smul_eq_mul, map_mul, norm_mul]
  ring

omit [Y.IsSplitSemiAV] in
private lemma coeff_ne (η : Hodge Y) (h : η ≠ 0) (b : Basis (Index Y) ℚ Y.Lie) :
    η b ≠ 0 := by
  intro e
  exact h ((AlternatingMap.eq_smul_basis_det b η).trans (by rw [e,zero_smul]))

lemma pos (η : Hodge Y) (h : η ≠ 0) :
    0 < o.gauge v η :=
  mul_pos (exp_pos _) (norm_pos_iff.mpr ((map_ne_zero _).mpr (coeff_ne η h _)))

private lemma product_formula (C : Context) (a : ℚ) (ha : a ≠ 0) :
    HasSum (fun v : Place ℚ => log ‖algebraMap ℚ v.Completion a‖) 0 := by
  change HasSum (logVector a) 0
  rw [← cl_zero_iff, ← reduce_entry (P := C.R.sat), entry_logVector C ha, map_zero]

lemma cl_gauge (η : Hodge Y) (h : η ≠ 0) :
    cl (fun v => -log (o.gauge v η)) = P.charge Y := by
  let b := Module.finBasis ℚ Y.Lie
  rw [← o.cl_shift b, cl_eq_iff, ← neg_zero]
  refine (product_formula C _ (coeff_ne η h b)).neg.congr_fun (fun v => ?_)
  simp only [Pi.sub_apply]
  rw [o.gauge_eq v η b, log_mul (exp_pos _).ne', log_exp]
  · ring
  exact norm_ne_zero_iff.mpr ((map_ne_zero _).mpr (coeff_ne η h b))

end Origins

namespace Origins

variable (B : Basin) {P : Pool B.toContext} {Y : GS ℚ} [Y.IsSplitSemiAV]
  (o : Origins P Y)

lemma basin_cl_shift (b) : cl (o.shift b) = B.lambda Y := by
  rw [cl_shift,B.lambda_eq_charge P]

lemma basin_cl_gauge (η : Hodge Y) (h : η ≠ 0) :
    cl (fun v => -log (o.gauge v η)) = B.lambda Y := by
  rw [cl_gauge _ η h,B.lambda_eq_charge P]

lemma hasSum_shift_iff (b c) :
    HasSum (o.shift b) c ↔ B.lambda Y = inc c := by
  rw [← cl_inc_iff,basin_cl_shift]

lemma hasSum_iff (η : Hodge Y) (h : η ≠ 0) (c) :
    HasSum (fun v => -log (o.gauge v η)) c ↔ B.lambda Y = inc c := by
  rw [← cl_inc_iff,basin_cl_gauge B o η h]

end Origins

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
