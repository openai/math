module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Toolkit
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Output
public import OAI.MathematicalPhysics.NewtonianGravity.Polynomial
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Calculus
public import OAI.MathematicalPhysics.NewtonianGravity.Chart
public import OAI.MathematicalPhysics.NewtonianGravity.Symp.Hamilton
public import OAI.MathematicalPhysics.NewtonianGravity.Bound
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Linear

/-!
# Reading vector fields through nominal placements

All placements used here are global analytic charts conformal for the
symplectic form, with constant ratio (`Ratio`). Thus the reading is
given by a transpose formula with this ratio. Also, readings preserve
the **scale rate** `χ` for a conformal vector field
(one varying the symplectic form at constant rate).
-/

namespace OAI.MathematicalPhysics.NewtonianGravity

public section
noncomputable section

open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.Two.Fast
set_option maxSynthPendingDepth 3

namespace Two.Renewal

open Symp ContinuousLinearMap
open scoped ContDiff

variable {d : ℕ} {f g : PC d ≃ PC d} {a b : ℝ}

theorem readField_refl (X : PC d → PC d) :
    readField (Equiv.refl _) X = X := by
  funext x
  change fderiv ℝ id x (X x) = X x
  rw [fderiv_id]; rfl

theorem readField_trans (hf : Ratio f a) (hg : Ratio g b) (X : PC d → PC d) :
    readField (f.trans g) X = readField f (readField g X) := by
  funext x
  rw [readField_apply, readField_apply, readField_apply,
    show ⇑(f.trans g).symm = f.symm ∘ g.symm from rfl, Equiv.trans_apply,
    fderiv_comp _ ((hf.symm (isSymp_std _)).differentiable _)
      ((hg.symm (isSymp_std _)).differentiable _), g.symm_apply_apply, comp_apply]

theorem readField_addRight (v : PC d) (X : PC d → PC d) :
    readField (Equiv.addRight v) X = fun x => X (x + v) := by
  funext x
  rw [readField_apply, Equiv.addRight_symm]
  change fderiv ℝ (fun y => id y + -v) (x + v) (X (x + v)) = _
  rw [fderiv_add_const, fderiv_id]; rfl

/-! ## Adjoint formula -/

/-- Symplectic adjoint as an operator. -/
def mate (d : ℕ) :
    (PC d →L[ℝ] PC d) →L[ℝ] PC d →L[ℝ] PC d :=
  spAdjL (std d) (std d)

theorem mate_apply (A : PC d →L[ℝ] PC d) :
    mate d A = spAdj (std d) (std d) A := spAdjL_apply ..

theorem fderiv_leftInverse (hf : Ratio f a) (x : PC d) :
    Function.LeftInverse (fderiv ℝ f.symm (f x)) (fderiv ℝ f x) :=
  leftInverse_fderiv ((hf.symm (isSymp_std _)).differentiable _) (hf.differentiable _)
    (Filter.Eventually.of_forall f.left_inv)

theorem fderiv_rightInverse (hf : Ratio f a) (x : PC d) :
    Function.RightInverse (fderiv ℝ f.symm (f x)) (fderiv ℝ f x) :=
  (fderiv_leftInverse hf x).rightInverse_of_surjective
    (hf.isInvertible (isSymp_std _) x).surjective

theorem eq_mate {A B : PC d →L[ℝ] PC d} (ha : a ≠ 0)
    (pr : Preserves (a • std d) (std d) A) (right : Function.RightInverse B A) :
    B = a⁻¹ • mate d A := by
  suffices h : a • B = mate d A by rw [← h, inv_smul_smul₀ ha]
  refine ContinuousLinearMap.ext fun v => (isSymp_std _).ext_right fun u => ?_
  rw [mate_apply, (isSymp_std _).spAdj_left, smul_apply, map_smul]
  exact (pr _ _).symm.trans (congrArg (fun y => std d y _) (right v))

theorem adjoint_formula (hf : Ratio f a) (x : PC d) :
    fderiv ℝ f.symm (f x) = a⁻¹ • mate d (fderiv ℝ f x) :=
  eq_mate hf.ne (hf.preserves x) (fderiv_rightInverse hf x)

theorem readField_eq (hf : Ratio f a) (X : PC d → PC d) :
    readField f X = fun x => a⁻¹ • mate d (fderiv ℝ f x) (X (f x)) := by
  funext x
  rw [readField_apply, adjoint_formula hf, smul_apply]

variable {X Y : PC d → PC d} {χ η : ℝ}

theorem _root_.OAI.MathematicalPhysics.NewtonianGravity.ContDiff.readField {n : ℕ∞ω} (hX :
    ContDiff ℝ n X) (hf : Ratio f a) :
    ContDiff ℝ n (readField f X) := by
  rw [readField_eq hf]
  exact (((mate d).contDiff.comp (hf.analytic.fderiv_right le_top)).clm_apply
    (hX.comp hf.contDiff)).const_smul _

/-! ## Infinitesimal conformal fields -/

/-- Variation of the standard form by a vector field. -/
@[expose]
def defect (X : PC d → PC d) : PC d → Bil (PC d) :=
  d1 (std d ∘ X)

theorem defect_apply (hX : ContDiff ℝ ∞ X) (x u v : PC d) :
    defect X x u v = std d (fderiv ℝ X x u) v + std d u (fderiv ℝ X x v) :=
  (isSymp_std _).skew.d1_comp (hX.differentiable (by simp) x) u v

theorem defect_add (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y) (x : PC d) :
    defect (X + Y) x = defect X x + defect Y x := by
  have h : (∞ : ℕ∞ω) ≠ 0 := by simp
  rw [defect, show std d ∘ (X + Y) = std d ∘ X + std d ∘ Y from
    funext fun _ => map_add _ _ _]
  exact d1_add ((std d).differentiable.comp (hX.differentiable h) _)
    ((std d).differentiable.comp (hY.differentiable h) _)

theorem defect_smul (c : ℝ) (X : PC d → PC d) (x : PC d) :
    defect (c • X) x = c • defect X x := by
  rw [defect, show std d ∘ (c • X) = c • (std d ∘ X) from
    funext fun z => map_smul (std d) c (X z)]
  exact d1_const_smul ..

theorem defect_readField (hf : Ratio f a) (hX : ContDiff ℝ ∞ X) (x : PC d) :
    defect (readField f X) x = a⁻¹ • pull (defect X (f x)) (fderiv ℝ f x) := by
  have h : std d ∘ readField f X = a⁻¹ • pull1 (std d ∘ X) f := by
    rw [readField_eq hf]
    funext z
    refine ContinuousLinearMap.ext fun v => ?_
    rw [Function.comp_apply, map_smul, mate_apply, smul_apply, (isSymp_std _).spAdj_left]
    rfl
  rw [defect, h, d1_const_smul,
    d1_pull1 ((std d).differentiable.comp (hX.differentiable (by simp)) _)
      hf.contDiff.contDiffAt]
  rfl

/-- A smooth vector field varying the symplectic form at constant rate. -/
structure HasRate (X : PC d → PC d) (χ : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ X
  eqn (x) : defect X x = χ • std d

@[simp]
theorem hasRate_zero : HasRate X 0 ↔ IsHam (std d) X := by
  constructor
  · intro h
    refine ⟨h.smooth, fun x => (fderiv_mem_spAlg_iff (isSymp_std _).skew
      (h.smooth.differentiable (by simp) x)).mpr ?_⟩
    exact (h.eqn x).trans (zero_smul ℝ (std d))
  · intro h
    exact ⟨h.smooth, fun _ => (h.d1 (isSymp_std _).skew _).trans (zero_smul ℝ (std d)).symm⟩

theorem HasRate.add (h : HasRate X χ) (g : HasRate Y η) : HasRate (X + Y) (χ + η) where
  smooth := h.smooth.add g.smooth
  eqn _ := by rw [defect_add h.smooth g.smooth, h.eqn, g.eqn, add_smul]

theorem HasRate.smul (h : HasRate X χ) (c : ℝ) : HasRate (c • X) (c * χ) where
  smooth := h.smooth.const_smul c
  eqn _ := by rw [defect_smul, h.eqn, smul_smul]

theorem HasRate.sub (h : HasRate X χ) (g : HasRate Y η) : HasRate (X - Y) (χ - η) := by
  simpa only [sub_eq_add_neg, neg_one_smul, neg_one_mul] using h.add (g.smul (-1))

theorem HasRate.readField (h : HasRate X χ) (hf : Ratio f a) :
    HasRate (readField f X) χ where
  smooth := ContDiff.readField h.smooth hf
  eqn x := by
    rw [defect_readField hf h.smooth, h.eqn, pull_smul, (hf.preserves x).pull_eq,
      smul_comm a⁻¹, inv_smul_smul₀ hf.ne]

theorem _root_.OAI.MathematicalPhysics.NewtonianGravity.Symp.IsHam.readField (h : IsHam (std d) X)
    (hf : Ratio f a) :
    IsHam (std d) (readField f X) :=
  hasRate_zero.mp ((hasRate_zero.mpr h).readField hf)

theorem contDiff_euler {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ∞ω} :
    ContDiff ℝ n (euler : E → E) :=
  contDiff_id.const_smul (1/2 : ℝ)

theorem hasRate_euler (d : ℕ) : HasRate (d := d) euler 1 where
  smooth := contDiff_euler
  eqn x := by
    have hd : fderiv ℝ euler x = (1/2 : ℝ) • ContinuousLinearMap.id ℝ _ :=
      (((1/2 : ℝ) • ContinuousLinearMap.id ℝ _).hasFDerivAt).fderiv
    rw [one_smul]
    refine bil_ext fun u v => ?_
    rw [defect_apply contDiff_euler, hd, smul_apply, id_apply, map_smul, smul_apply,
      smul_apply, id_apply, map_smul, ← add_smul]
    rw [show (1/2 + 1/2 : ℝ) = 1 by norm_num, one_smul]

theorem HasRate.ham (h : HasRate X χ) : IsHam (std d) (X - χ • euler) :=
  hasRate_zero.mp (by
    simpa only [mul_one, sub_self] using h.sub ((hasRate_euler d).smul χ))

theorem HasRate.ham_coboundary (h : HasRate X χ) (hf : Ratio f a) :
    IsHam (std d) (Renewal.readField f X - X) :=
  hasRate_zero.mp (by simpa only [sub_self] using (h.readField hf).sub h)

/-! ## First variations -/

namespace Tick

variable (F : Tick d → PC d → PC d)

theorem ratio (t : Tick d) : Ratio t.equiv 1 := Word.isChart _

theorem run_ratio (l : List (Tick d)) : Ratio (run equiv l) 1 := by
  rw [run_eq_word]
  exact Word.isChart _

theorem variation_append (l m : List (Tick d)) :
    variation (l ++ m) F = variation l F + readField (run equiv l) (variation m F) := by
  induction l with
  | nil => rw [List.nil_append, variation_nil, zero_add, run_nil, readField_refl]
  | cons x l ih =>
    rw [List.cons_append, variation_cons, ih, variation_cons, map_add,
      run_cons, readField_trans x.ratio (run_ratio _), add_assoc]

theorem variation_coboundary (l : List (Tick d)) (h : ∀ t, F t = readField t.equiv X - X) :
    variation l F = readField (run equiv l) X - X := by
  induction l with
  | nil => rw [variation_nil, run_nil, readField_refl, sub_self]
  | cons x l ih =>
    rw [variation_cons, h, ih, map_sub, run_cons, readField_trans x.ratio (run_ratio _),
      add_comm, sub_add_sub_cancel]

theorem isHam_variation (h : ∀ t, IsHam (std d) (F t)) (l : List (Tick d)) :
    IsHam (std d) (variation l F) := by
  induction l with
  | nil => exact isHam_const _ 0
  | cons x l ih => exact (h x).add (ih.readField x.ratio)

end Tick

/-! ## Reading costs -/

variable {k : ℕ} {x : PC d} {R M : ℝ}

/-- Jet bound multiplier up to inverse absolute ratio, if placement bound is R. -/
@[expose]
def readCost (d k : ℕ) (R : ℝ) : ℝ :=
  2 ^ k * (‖mate d‖ * R) * k.factorial * (max 1 R) ^ k

theorem readCost_nonneg (d k : ℕ) {R : ℝ} (hR : 0 ≤ R) : 0 ≤ readCost d k R := by
  unfold readCost
  positivity

theorem _root_.OAI.MathematicalPhysics.NewtonianGravity.CBound.backward (hf : CBound (k+1) f x R) (h :
    Ratio f a) :
    CBound k (fun z => fderiv ℝ f.symm (f z)) x (|a|⁻¹ * (‖mate d‖ * R)) := by
  simp only [adjoint_formula h, ← abs_inv]
  exact ((hf.fderiv).clm _).const_smul _

private theorem reorder (s a b f M t : ℝ) :
    s * (a * b) * (f * M * t) = s * b * f * t * a * M := by ac_rfl

theorem _root_.OAI.MathematicalPhysics.NewtonianGravity.CBound.readField (hX : CBound k X (f x) M)
    (hf : CBound (k+1) f x R) (h : Ratio f a) :
    CBound k (readField f X) x (readCost d k R * |a|⁻¹ * M) := by
  rw [readCost, ← reorder]
  exact (hf.backward h).clm_apply (hX.comp (hf.of_le k.le_succ))

end Two.Renewal

/-!
## Ratios and dilations

Some elementary lemmas shared by cancellation, scheduling and contraction proofs.
-/

namespace Two.Renewal

open Symp ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : ℝ}

theorem fderiv_dil (ha : a ≠ 0) (x : E) :
    fderiv ℝ (dil a) x = a • ContinuousLinearMap.id ℝ E := by
  rw [funext (dil_apply ha)]
  exact (a • ContinuousLinearMap.id ℝ E).hasFDerivAt.fderiv

theorem fderiv_dil_symm (ha : a ≠ 0) (x : E) :
    fderiv ℝ (dil a).symm x = a⁻¹ • ContinuousLinearMap.id ℝ E := by
  rw [funext (dil_symm_apply ha)]
  exact (a⁻¹ • ContinuousLinearMap.id ℝ E).hasFDerivAt.fderiv

theorem isChart_dil (Ω : Bil E) (ha : a ≠ 0) :
    IsChart Ω Ω (dil a) (a ^ 2) where
  ne := pow_ne_zero _ ha
  analytic := by rw [funext (dil_apply ha)]; exact (a • ContinuousLinearMap.id ℝ E).contDiff
  preserves x := by
    rw [fderiv_dil ha]
    intro u v
    change Ω (a • u) (a • v) = (a ^ 2) • Ω u v
    rw [map_smul, map_smul, smul_apply, smul_smul, sq]

theorem readField_dil (ha : a ≠ 0) (X : E → E) :
    readField (dil a) X = fun x => a⁻¹ • X (a • x) := by
  funext x
  rw [readField_apply, fderiv_dil_symm ha, dil_apply ha]
  rfl

theorem readField_dil_euler (ha : a ≠ 0) :
    readField (dil a) euler = (euler : E → E) := by
  rw [readField_dil ha]
  funext x
  rw [euler, euler, smul_comm a⁻¹, inv_smul_smul₀ ha]

variable {d : ℕ}

theorem ratio_dil (ha : a ≠ 0) : Ratio (d := d) (dil a) (a ^ 2) :=
  isChart_dil (std d) ha

theorem IsPlacement.ratio {M : ℝ} {f : PC d ≃ PC d}
    (hf : IsPlacement M f) (hM : M ≠ 0) : Ratio f (M ^ 2)⁻¹ := by
  obtain ⟨u, v, -, -, rfl⟩ := hf
  rw [← inv_pow]
  exact (u.isChart.one_trans (ratio_dil (inv_ne_zero hM))).trans_one v.isChart

end Two.Renewal

namespace Two

variable {d : ℕ}

open ContinuousLinearMap in
theorem Gen.isPoly_X (g : Gen d) : IsPoly 2 g.X := by
  let p (i : Fin d) := proj (R := ℝ) (φ := fun _ => ℝ) i
  have l (i : Fin d) : IsPoly 1 (fun z : PC d => z.1 i) :=
    IsPoly.linear (p i ∘L fst ℝ (Rn d) (Rn d))
  have r (i : Fin d) : IsPoly 1 (fun z : PC d => z.2 i) :=
    IsPoly.linear (p i ∘L snd ℝ (Rn d) (Rn d))
  have h : 1 ≤ (2 : ℕ) := by decide
  cases g with
  | ct => exact IsPoly.const 0
  | q i => exact IsPoly.const (-eP i)
  | p i => exact IsPoly.const (eQ i)
  | qs i => exact ((l i).smul_const (eP i)).neg.mono h
  | ps i => exact ((r i).smul_const (eQ i)).mono h
  | qc i => exact (((l i).pow 2).smul_const (eP i)).neg
  | pc i => exact ((r i).pow 2).smul_const (eQ i)
  | mix i j =>
    exact (((l i).smul_const (eP j)).add ((l j).smul_const (eP i))).neg.mono h

theorem Gen.isPoly (g : Gen d) (t : ℝ) : IsPoly 2 (g.step t) :=
  (IsPoly.id.mono (by decide)).add (g.isPoly_X.const_smul t)

theorem Word.isPoly (w : Word d) : IsPoly (2 ^ w.length) w.act := by
  induction w with
  | nil => exact IsPoly.id
  | cons a w ih =>
    rw [List.length_cons, pow_succ]
    exact ih.comp (a.1.isPoly a.2)

end Two

end

end

end OAI.MathematicalPhysics.NewtonianGravity
