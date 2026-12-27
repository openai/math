module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Primary.Top
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Columns
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Height
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CoeffAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.LocalAccess
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.FrameModel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.GJet

/-!
# Coefficients of insertion

With a primary insertion we have the period comparison matrix Λ.
Its inverse is integral (nonnegative weights). After allowing for phase,
pass to jets of this inverse (`betaCoeff`). This is the value that needs
to be realized at a leg when we insert an étale column, then read in the
de Rham coordinates.

We also prove the generation formula: linear combinations of étale columns
(with continuous jet coefficients) realize every element of Fil, and t
times every element in filtration degree minus one.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Primary

open Module Common Hodge
open scoped _root_.Matrix

variable (V : Primary) (p : Nat.Primes) {κ : Type} [Fintype κ] [DecidableEq κ]

private theorem weights : ∃ N, (V.obj.localRep p).DRWeights 0 N :=
  ⟨_,V.height_spec.localRep p⟩

theorem betaDR : (V.obj.localRep p).IsDR :=
  (MatRep.drWeights_iff ..).mp (weights V p).choose_spec |>.1

/-! ## The inverse comparison pairing -/

private theorem exists_integral_inv :
    ∃ b : Basis V.obj.ι ℚ_[p] (V.dR p),
      ∀ i j, ((V.betaDR p).lambda b).inv i j ∈ BDR.plus p := by
  obtain ⟨b,w,h⟩ := (V.betaDR p).exists_adapted
  refine ⟨b,fun i j => ?_⟩
  have hw := (h.weights_iff.mp (weights V p).choose_spec.weights i).1
  rw [← BDR.mem_fil_zero]
  apply BDR.fil_anti p (show 0 ≤ 0 + w i from by simpa using hw)
  refine (h.sum_mem_fil_iff 0 (((V.betaDR p).lambda b).inv.col j)).mp ?_ i
  rw [Periods.mem_fil_iff_col, (V.obj.localRep p).col_sum Kind.dr (base p) b,
      ← (V.betaDR p).val_lambda]
  intro k
  change (((V.betaDR p).lambda b).val * ((V.betaDR p).lambda b).inv) k j ∈ _
  rw [MIso.val_inv, BDR.mem_fil_zero, Matrix.one_apply]
  split
  · exact (BDR.plus p).one_mem
  · exact (BDR.plus p).zero_mem

private theorem exists_pair (l : Dual ℚ_[p] (V.dR p)) :
    ∃ y : V.obj.ι → BDRPlus p, ∀ d : V.dR p,
      (algebraMap _ (BDR p) ∘ y) ⬝ᵥ Periods.col p d.val = algebraMap _ _ (l d) := by
  obtain ⟨b,hb⟩ := V.exists_integral_inv p
  let a := fun i => algebraMap _ (BDR p) (l (b i))
  let r := a ᵥ* ((V.betaDR p).lambda b).inv
  have hr i : r i ∈ BDR.plus p :=
    (BDR.plus p).sum_mem fun j _ =>
      (BDR.plus p).mul_mem ((BDR.plus p).algebraMap_mem _) (hb j i)
  choose y hy using fun i => (BDR.mem_plus p _).mp (hr i)
  refine ⟨y,fun d => ?_⟩
  rw [show algebraMap _ (BDR p) ∘ y = r from funext hy]
  rw [(V.betaDR p).lambda_repr b, Matrix.dotProduct_mulVec]

  unfold r
  rw [Matrix.vecMul_vecMul, MIso.inv_val, Matrix.vecMul_one]
  conv_rhs => rw [← b.sum_repr d]
  simp only [map_sum, map_smul, smul_eq_mul, map_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

def betaPair (l : Dual ℚ_[p] (V.dR p)) : V.obj.ι → BDRPlus p :=
  (V.exists_pair p l).choose

theorem betaPair_col (l : Dual ℚ_[p] (V.dR p)) (d : V.dR p) :
    (algebraMap _ (BDR p) ∘ V.betaPair p l) ⬝ᵥ Periods.col p d.val =
      algebraMap _ _ (l d) :=
  (V.exists_pair p l).choose_spec d

theorem betaPair_eq (b : Basis κ ℚ_[p] (V.dR p)) (l : Dual ℚ_[p] (V.dR p)) :
    algebraMap _ (BDR p) ∘ V.betaPair p l =
      (fun i => algebraMap _ _ (l (b i))) ᵥ* ((V.betaDR p).lambda b).inv := by
  rw [show (fun i => algebraMap _ _ (l (b i))) =
        (algebraMap _ (BDR p) ∘ V.betaPair p l) ᵥ* ((V.betaDR p).lambda b).val by
          rw [MatRep.IsDR.val_lambda]; exact funext fun i => (V.betaPair_col p l (b i)).symm]
  rw [Matrix.vecMul_vecMul, MIso.val_inv, Matrix.vecMul_one]

theorem betaPair_basis (b : Basis κ ℚ_[p] (V.dR p)) (i : κ) (j) :
    algebraMap _ (BDR p) (V.betaPair p (b.coord i) j) =
      ((V.betaDR p).lambda b).inv i j := by
  rw [← Function.comp_apply (f := algebraMap _ _), betaPair_eq V p b]
  simp [Matrix.vecMul, dotProduct, Finsupp.single_apply]

/-! ## Phased coefficients -/

def betaPhase (l : Dual ℚ_[p] (V.dR p)) (g : GalAbs ℚ) : V.obj.ι → BDRPlus p :=
  V.betaPair p l ᵥ* (V.obj.act p g⁻¹).map (algebraMap _ _)

theorem betaPhase_map (l : Dual ℚ_[p] (V.dR p)) (g : GalAbs ℚ) :
    V.betaPhase p l g =
      V.betaPair p l ᵥ* (V.obj.act p g⁻¹).map (algebraMap _ _) := by rfl

theorem betaPhase_basis (b : Basis κ ℚ_[p] (V.dR p)) (i : κ) (g j) :
    algebraMap _ (BDR p) (V.betaPhase p (b.coord i) g j) =
      (((V.betaDR p).lambda b).inv * (V.obj.act p g⁻¹).map (algebraMap _ (BDR p))) i j := by
  simp only [betaPhase_map, Matrix.vecMul, dotProduct, Matrix.map_apply, map_sum,
    map_mul, betaPair_basis, ← IsScalarTower.algebraMap_apply]
  rfl

private theorem cont_act (τ i j) : Continuous fun g =>
    algebraMap _ (Jet p τ) (V.obj.act p g i j) := by
  rw [IsScalarTower.algebraMap_eq _ ℚ_[p] (Jet p τ)]
  exact (continuous_algebraMap ℚ_[p] (Jet p τ)).comp <|
    (continuous_algebraMap ℤ_[p] ℚ_[p]).comp <|
    (V.obj.continuous_act p).matrix_elem i j

/-- Jet of a phased comparison coefficient. -/
def betaCoeff (τ : ℕ) (l : Dual ℚ_[p] (V.dR p)) (i : V.obj.ι) : GJet p τ where
  toFun g := algebraMap _ _ (V.betaPhase p l g i)
  continuous_toFun := by
    simp only [betaPhase_map, Matrix.vecMul, dotProduct, Matrix.map_apply, map_sum,
      map_mul, ← IsScalarTower.algebraMap_apply]
    exact continuous_finsetSum _ (fun _ _ =>
      continuous_const.mul ((V.cont_act p τ _ _).comp continuous_inv))

theorem betaCoeff_apply (τ : ℕ) (l : Dual ℚ_[p] (V.dR p)) (i : V.obj.ι) (g) :
    V.betaCoeff p τ l i g = algebraMap _ _ (V.betaPhase p l g i) := by rfl

theorem betaCoeff_repr (τ : ℕ) (b : Basis κ ℚ_[p] (V.dR p))
    (l : Dual ℚ_[p] (V.dR p)) (i) :
    V.betaCoeff p τ l i =
      ∑ j, l (b j) • V.betaCoeff p τ (b.coord j) i := by
  have h k : V.betaPair p l k =
      ∑ j, l (b j) • V.betaPair p (b.coord j) k := by
    apply BDRPlus.inj p
    change (algebraMap _ _ ∘ _) k = _
    rw [V.betaPair_eq p b l, map_sum]
    simp only [Algebra.smul_def, map_mul, betaPair_basis, ← IsScalarTower.algebraMap_apply]
    rfl
  ext g
  simp only [ContinuousMap.sum_apply, ContinuousMap.smul_apply, betaCoeff_apply,
    betaPhase_map, Matrix.vecMul, dotProduct, h, Finset.sum_mul, smul_mul_assoc, map_sum]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]

/-! ## Generation -/

private theorem betaCoeff_span (τ : ℕ) (d : V.dR p) (f : BDRPlus p)
    (hd : ∀ i, algebraMap _ (BDR p) f * Periods.col p d.val i ∈ BDR.plus p) :
    ∃ c : V.obj.ι → GJet p τ, ∀ l : Dual ℚ_[p] (V.dR p),
      ∑ i, V.betaCoeff p τ l i * c i =
        l d • ContinuousMap.const _ (algebraMap _ _ f) := by
  choose y hy using fun i => (BDR.mem_plus p _).mp (hd i)
  let r (g) := (V.obj.act p g).map (algebraMap _ (BDRPlus p)) *ᵥ y
  refine ⟨fun i => ⟨fun g => algebraMap _ _ (r g i), ?_⟩, fun l => ?_⟩
  · simp only [r, Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum,
        map_mul, ← IsScalarTower.algebraMap_apply]
    exact continuous_finsetSum _ fun _ _ => (V.cont_act p τ _ _).mul continuous_const
  ext g
  simp only [ContinuousMap.sum_apply, ContinuousMap.mul_apply,
    betaCoeff_apply, ContinuousMap.smul_apply]
  change ∑ i, _ * algebraMap _ _ (r g i) = _ • algebraMap _ _ f
  simp only [← map_mul, ← map_sum]
  have h : V.betaPhase p l g ⬝ᵥ r g = l d • f := by
    unfold r
    rw [Matrix.dotProduct_mulVec, betaPhase_map, Matrix.vecMul_vecMul, ← Matrix.map_mul,
      ← map_mul, inv_mul_cancel, map_one, Matrix.map_one _ (map_zero _) (map_one _),
      Matrix.vecMul_one]
    apply BDRPlus.inj p
    simp only [dotProduct, map_sum, Algebra.smul_def, map_mul, hy,
      ← IsScalarTower.algebraMap_apply]
    rw [← V.betaPair_col p l d, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by simp only [Function.comp_apply]; ring
  rw [← dotProduct, h, Algebra.smul_def, Algebra.smul_def, map_mul,
    ← IsScalarTower.algebraMap_apply]

theorem betaCoeff_span_fil (τ : ℕ) (d : V.fil p) :
    ∃ c : V.obj.ι → GJet p τ, ∀ l : Dual ℚ_[p] (V.dR p),
      ∑ i, V.betaCoeff p τ l i * c i = l d • 1 := by
  have h i : algebraMap (BDRPlus p) (BDR p) 1 * Periods.col p d.val.val i ∈ BDR.plus p := by
    rw [map_one, one_mul, ← BDR.mem_fil_zero]
    exact d.property (LinearMap.proj i)
  simpa using V.betaCoeff_span p τ d 1 h

theorem betaCoeff_span_t (τ : ℕ) (w : Weights (base p) (V.obj.localRep p).V 0 1) (d : V.dR p) :
    ∃ c : V.obj.ι → GJet p τ, ∀ l : Dual ℚ_[p] (V.dR p),
      ∑ i, V.betaCoeff p τ l i * c i =
        l d • ContinuousMap.const _ (algebraMap _ _ (BDRPlus.t p)) := by
  have hd : d ∈ DR.fil (base p) (V.obj.localRep p).V (-1) := by
    rw [w.1]
    trivial
  apply betaCoeff_span
  intro i
  rw [← BDR.mem_fil_zero, show (0:ℤ) = 1 + -1 from rfl]
  apply BDR.mul_mem_fil
  · change BDR.t p ∈ _
    simpa using BDR.t_zpow_mem_fil p 1
  · exact hd (LinearMap.proj i)

open CategoryTheory Log in
/-- Generic: insertion of étale columns generates each Fil-column. -/
theorem beta_gen_fil (τ)
    {K : Type*} [Category* K] [Preadditive K] [Linear ℚ_[p] K] {X S : K}
    (jet : GJet p τ →ₐ[ℚ_[p]] CategoryTheory.End S)
    (d : Columns ℚ_[p] (V.dR p) S X) (β : V.obj.ι → (S ⟶ X))
    (h : ∀ i l, β i ≫ d.row l = show S ⟶ S from jet (V.betaCoeff p τ l i))
    (v : V.fil p) :
    ∃ c : V.obj.ι → GJet p τ,
      ∑ i, (show S ⟶ S from jet (c i)) ≫ β i = d.col v := by
  obtain ⟨c,hc⟩ := V.betaCoeff_span_fil p τ v
  refine ⟨c, d.row_ext (fun l => ?_)⟩
  simp only [Preadditive.sum_comp, Category.assoc,h,d.col_row]
  have := congrArg jet (hc l)
  simp only [map_sum,map_mul,map_smul,map_one] at this
  exact this


theorem betaCoeff_span_pow (τ k : ℕ) (v : V.dR p)
    (hv : v ∈ DR.fil (base p) (V.obj.localRep p).V (-k)) :
    ∃ c : V.obj.ι → GJet p τ, ∀ l : Dual ℚ_[p] (V.dR p),
      ∑ i, V.betaCoeff p τ l i * c i =
        l v • ContinuousMap.const _ (algebraMap _ _ (BDRPlus.t p ^ k)) := by
  apply betaCoeff_span
  intro i
  rw [← BDR.mem_fil_zero, ← add_neg_cancel (k:ℤ)]
  apply BDR.mul_mem_fil
  · rw [map_pow]
    change BDR.t p ^ k ∈ _
    simpa using BDR.t_zpow_mem_fil p k
  · exact hv (LinearMap.proj i)


open CategoryTheory Log in
theorem beta_gen_pow (τ)
    {K : Type*} [Category* K] [Preadditive K] [Linear ℚ_[p] K] {X S : K}
    (jet : GJet p τ →ₐ[ℚ_[p]] CategoryTheory.End S)
    (d : Columns ℚ_[p] (V.dR p) S X) (β : V.obj.ι → (S ⟶ X))
    (h : ∀ i l, β i ≫ d.row l = show S ⟶ S from jet (V.betaCoeff p τ l i))
    (k : ℕ) (v : V.dR p) (hv : v ∈ DR.fil (base p) (V.obj.localRep p).V (-k)) :
    ∃ c : V.obj.ι → GJet p τ,
      ∑ i, (show S ⟶ S from jet (c i)) ≫ β i =
        (show S ⟶ S from jet (ContinuousMap.const _ (algebraMap _ _ (BDRPlus.t p ^ k)))) ≫
          d.col v := by
  obtain ⟨c,hc⟩ := V.betaCoeff_span_pow p τ k v hv
  refine ⟨c, d.row_ext (fun l => ?_)⟩
  simp only [Preadditive.sum_comp, Category.assoc,h,d.col_row,Linear.comp_smul,Category.comp_id]
  have := congrArg jet (hc l)
  simp only [map_sum,map_mul,map_smul] at this
  exact this

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Primary
