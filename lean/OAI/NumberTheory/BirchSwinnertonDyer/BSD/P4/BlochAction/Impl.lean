module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.BlochAction.Core
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Marks
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HeightPair
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HeightAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.BlochLift


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.BlochAction

open CategoryTheory BSD.Common Matrix
open scoped TensorProduct

section torsion

open Submodule
attribute [local instance high] Submodule.Quotient.module Submodule.Quotient.instSMul

variable {M ι : Type*} [AddCommGroup M] [Fintype ι] {y : ι → M} (hy : IsMWBasis y)

def coords (x : M) : ι → ℤ :=
  hy.basis.equivFun ((torsion ℤ M).mkQ x)

lemma coords_error (x : M) :
    (x - ∑ i, coords hy x i • y i) ∈ torsion ℤ M := by
  rw [← Submodule.Quotient.mk_eq_zero]
  change (torsion ℤ M).mkQ _ = _
  rw [map_sub, map_sum, sub_eq_zero]
  simp_rw [map_zsmul, ← hy.basis_apply]
  exact (hy.basis.sum_repr _).symm

lemma tmul_eq (x : M) :
    (1 : ℂ) ⊗ₜ[ℤ] x = ∑ i, coords hy x i • ((1 : ℂ) ⊗ₜ[ℤ] y i) := by
  have h := tmul_of_torsion ℂ 1 (coords_error hy x)
  rw [TensorProduct.tmul_sub, TensorProduct.tmul_sum, sub_eq_zero] at h
  simp_rw [TensorProduct.tmul_smul] at h
  exact h

lemma nsmul_eq (x : M) (n : ℕ) (hn : Nat.card (torsion ℤ M) ∣ n) :
    n • x = ∑ i, coords hy x i • (n • y i) := by
  let d : torsion ℤ M := ⟨_, coords_error hy x⟩
  have hd : n • d = 0 := by
    obtain ⟨k,rfl⟩ := hn
    rw [mul_comm, mul_smul, card_nsmul_eq_zero', smul_zero]
  have h := congrArg Subtype.val hd
  change n • (_ - _) = 0 at h
  rw [smul_sub, sub_eq_zero, Finset.smul_sum] at h
  simpa only [smul_comm n] using h

end torsion

local notation "η" => (algebraMap ℚ ℚ)
variable (A : AV ℚ) [A.BlochSetup]

def heightCoord : (ℂ ⊗[ℤ] A.pts ℚ) ≃ₗ[ℂ] (Fin A.rank → ℂ) :=
  (A.heightPair η ℂ).toPerfPair.trans
    ((A.isMWBasis_blochQ.baseChange ℂ).dualBasis.equivFun)

lemma heightCoord_apply (x) (j) :
    heightCoord A x j = A.heightPair η ℂ x (1 ⊗ₜ A.blochQ j) := by
  rw [heightCoord, LinearEquiv.trans_apply,
    Module.Basis.dualBasis_equivFun, IsMWBasis.baseChange_apply]
  rfl

variable {A}

def dualOp (f : End A.toGS) : A.dual.pts ℚ →+ A.dual.pts ℚ :=
  (AV.dualHom (A := A) (B := A) (forgetEnd f)).app η

omit [A.BlochSetup] in
lemma height_action (f : End A.toGS) (x : ℂ ⊗[ℤ] A.pts ℚ) (y : A.dual.pts ℚ) :
    A.heightPair η ℂ (A.ptAction ℂ η (1 ⊗ₜ f) x) (1 ⊗ₜ y) =
      A.heightPair η ℂ x (1 ⊗ₜ dualOp f y) := by
  induction x with
  | add _ _ hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | tmul z p =>
    rw [GS.ptAction_tmul_tmul, AV.heightPair_tmul_tmul, AV.heightPair_tmul_tmul,
      one_mul, AV.height_adj (A := A) (B := A)]
    rfl

def matrix (f : End A.toGS) : Matrix (Fin A.rank) (Fin A.rank) ℤ :=
  Matrix.of fun i => coords A.isMWBasis_blochQ (dualOp f (A.blochQ i))

lemma comm (f : End A.toGS) (x) :
    (matrix f).map (Int.castRingHom ℂ) *ᵥ heightCoord A x =
      heightCoord A (A.ptAction ℂ η (1 ⊗ₜ f) x) := by
  funext j
  rw [heightCoord_apply, height_action, tmul_eq A.isMWBasis_blochQ]
  simp only [mulVec, dotProduct, map_apply, heightCoord_apply, map_sum, map_zsmul]
  simp [matrix]

variable (A)

lemma integral :
    ∃ M : End A.toGS →+* Matrix (Fin A.rank) (Fin A.rank) ℤ, ∀ f, M f = matrix f := by
  let i := Algebra.TensorProduct.includeRight (R := ℤ) (A := ℂ) (B := End A.toGS)
  let j := (coordinate (heightCoord A)).toAlgHom.comp (A.ptAction ℂ η)
  exact integral_of_cast (j.toRingHom.comp i.toRingHom) matrix fun f =>
    coordinate_eq _ (comm f)

/-!
## Integral lifts (denominator cleared)
-/

def d : ℕ :=
  if A.dual.torsCount ∣ A.blochMult then 1 else A.dual.torsCount

lemma d_pos : 0 < d A := by
  unfold d
  split
  · exact Nat.zero_lt_one
  exact A.dual.torsCount_pos

lemma dvd_d_mul : A.dual.torsCount ∣ d A * A.blochMult := by
  unfold d
  split
  · rwa [one_mul]
  exact dvd_mul_right ..

variable {A}

lemma compat (f : End A.toGS) (i) :
    (AV.dualHom (A := A) (B := A) (d A • forgetEnd f)).app η (A.classG i) =
      ∑ j, (d A • matrix f) i j • A.classG j := by
  rw [AV.dualHom_nsmul, GS.nsmul_app]
  change d A • dualOp f _ = _
  simp_rw [AV.classG_apply]
  rw [map_nsmul, ← mul_smul, nsmul_eq A.isMWBasis_blochQ _ _ (dvd_d_mul A)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_smul, Matrix.smul_apply, smul_comm _ (d A), smul_assoc]
  rfl

def lift (f : End A.toGS) : A.G ⟶ A.G :=
  AV.blochLift A.classG A.classG (d A • matrix f) (d A • forgetEnd f) (compat f)

open Preadditive

lemma proj (f : End A.toGS) :
    lift f ≫ A.projG = d A • (A.projG ≫ forgetEnd f) := by
  rw [lift, AV.blochLift_proj, comp_nsmul]

lemma incl (f : End A.toGS) :
    A.inclG ≫ lift f = d A • (GS.torusMap ℚ (matrix f) ≫ A.inclG) := by
  have h : GS.torusMap ℚ (d A • matrix f) = d A • GS.torusMap ℚ (matrix f) :=
    map_nsmul (AddMonoidHom.mk' _ (GS.torusMap_add ℚ)) (d A) (matrix f)
  rw [lift, AV.blochLift_incl, h, nsmul_comp]

lemma ext {f g : A.G ⟶ A.G}
    (hl : A.inclG ≫ f = A.inclG ≫ g)
    (hr : f ≫ A.projG = g ≫ A.projG) : f = g :=
  AV.bloch_hom_ext hl hr

lemma lift_add (f g : End A.toGS) : lift (f + g) = lift f + lift g := by
  obtain ⟨M,h⟩ := integral A
  apply ext
  · rw [incl, Preadditive.comp_add, incl, incl, ← h, map_add, h, h,
      GS.torusMap_add, Preadditive.add_comp, smul_add]
  · rw [proj, map_add, Preadditive.comp_add, Preadditive.add_comp, proj, proj, smul_add]

lemma lift_mul (f g : End A.toGS) :
    lift g ≫ lift f = d A • lift (f * g) := by
  obtain ⟨M,h⟩ := integral A
  apply ext
  · rw [comp_nsmul, incl, ← h, map_mul, h, h, ← Category.assoc, incl, nsmul_comp,
      Category.assoc, incl, comp_nsmul, GS.torusMap_mul, Category.assoc]
  · rw [nsmul_comp, proj, forgetEnd_mul, Category.assoc, proj, comp_nsmul,
      ← Category.assoc (lift g), proj, nsmul_comp, Category.assoc]

lemma lift_one : lift (1 : End A.toGS) = d A • 𝟙 A.G := by
  obtain ⟨M,h⟩ := integral A
  apply ext
  · rw [incl, ← h, map_one, GS.torusMap_one, Category.id_comp, comp_nsmul, Category.comp_id]
  · rw [proj, forgetEnd_one, Category.comp_id, nsmul_comp, Category.id_comp]

variable (A)

def liftAdd : End A.toGS →+ End A.G :=
  AddMonoidHom.mk' (fun f => lift f) (fun f g => lift_add f g)

lemma tor (f : End A.toGS) (i) :
    A.torG i ≫ lift f = d A • ∑ j, matrix f j i • A.torG j := by
  rw [AV.torG, Category.assoc, incl, comp_nsmul]
  congr 1
  have h : 𝟙 (GS.splitTorus ℚ (Fin A.rank)) = _ := (GS.pi_total _).symm
  unfold AV.torG
  conv_lhs =>
    rw [← Category.assoc, ← Category.id_comp A.inclG, h,
      Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Category.assoc (GS.piπ _ _), ← Category.assoc, Category.assoc (GS.piι _ i),
    GS.torusMap_π, GS.ι_torusChar, Preadditive.zsmul_comp, Category.id_comp]

/-!
## Scalar extension
-/

lemma extend {R S : Type*} [Ring R] [Ring S] (f : R →+ S)
    {d : ℕ} (hd : 0 < d)
    (hm : ∀ a b, f a * f b = d • f (a * b))
    (h1 : f 1 = d • (1 : S)) :
    ∃ g : ℂ ⊗[ℤ] R →ₐ[ℂ] ℂ ⊗[ℤ] S, ∀ z a, g (z ⊗ₜ a) = (z / d) ⊗ₜ f a := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  let r : R →+* ℂ ⊗[ℤ] S := {
    toFun a := (d : ℂ)⁻¹ ⊗ₜ f a
    map_zero' := by simp
    map_add' _ _ := by rw [map_add, TensorProduct.tmul_add]
    map_one' := by
      rw [h1, TensorProduct.tmul_smul, TensorProduct.smul_tmul', nsmul_eq_mul,
        mul_inv_cancel₀ hd', Algebra.TensorProduct.one_def]
    map_mul' _ _ := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, hm, TensorProduct.tmul_smul,
        TensorProduct.smul_tmul', nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hd', one_mul] }
  refine ⟨AlgHom.liftEquiv _ _ _ _ r.toIntAlgHom, fun z a => ?_⟩
  change z • ((d : ℂ)⁻¹ ⊗ₜ[ℤ] f a) = _
  rw [TensorProduct.smul_tmul', smul_eq_mul, div_eq_mul_inv]

public theorem exists_core : Nonempty (Core A) := by
  obtain ⟨M,h⟩ := integral A
  obtain ⟨g,hg⟩ := extend (liftAdd A) (d_pos A) lift_mul lift_one
  exact ⟨{
    d := d A
    d_pos := d_pos A
    d_one h := _root_.ite_eq_left h
    lift := liftAdd A
    lift_mul := lift_mul
    lift_one := lift_one
    proj := proj
    torus := M
    tor := by
      intro f i
      simp_rw [h]
      exact tor A f i
    coords := heightCoord A
    comm f x := by
      rw [h]
      exact comm f x
    act := g
    act_tmul := hg
  }⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.BlochAction
