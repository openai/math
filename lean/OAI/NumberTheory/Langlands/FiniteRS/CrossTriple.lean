module

public import OAI.NumberTheory.Langlands.FiniteRS.Crossing
public import OAI.NumberTheory.Langlands.ProductMap
import OAI.NumberTheory.Langlands.FiniteRS.CrossBounds
import OAI.NumberTheory.Langlands.FiniteRS.JacquetGrowth
import OAI.NumberTheory.Langlands.MGL.SimpleBin

/-! # Two-step crossings: evaluation calculus -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FiniteRS

open _root_.MeasureTheory BZ MGL Matrix
open scoped TensorProduct

section
variable {V W Z : Type} [AddCommGroup V] [AddCommGroup W] [AddCommGroup Z]
  [Module ℂ V] [Module ℂ W] [Module ℂ Z]
  (L : V →ₗ[ℂ] ℂ) (S : W →ₗ[ℂ] ℂ) (R : Z →ₗ[ℂ] ℂ)

lemma tensorEval_assoc (x : (V ⊗[ℂ] W) ⊗[ℂ] Z) :
    tensorEval L (tensorEval S R) (TensorProduct.assoc ℂ V W Z x) =
      tensorEval (tensorEval L S) R x := by
  induction x with
  | add v w hv hw => simp only [map_add,hv,hw]
  | tmul y z =>
    induction y with
    | add v w hv hw => rw [TensorProduct.add_tmul,map_add,map_add,map_add,hv,hw]
    | tmul => simp only [TensorProduct.assoc_tmul,tensorEval_tmul,mul_assoc]

lemma tensorEval_right (x : V ⊗[ℂ] W) : ∃ w, ∀ f, tensorEval L f x = f w := by
  induction x with

  | add _ _ hx hy =>
    obtain ⟨x,hx⟩ := hx; obtain ⟨y,hy⟩ := hy
    exact ⟨x+y,fun f => by rw [map_add,hx,hy,map_add]⟩
  | tmul v w => exact ⟨L v • w,fun f => by rw [tensorEval_tmul,map_smul,smul_eq_mul]⟩

lemma tensorEval_left (x : V ⊗[ℂ] W) : ∃ v, ∀ f, tensorEval f S x = f v := by
  obtain ⟨v,h⟩ := tensorEval_right S (TensorProduct.comm ℂ V W x)
  exact ⟨v,fun f => by rw [← h,tensorEval_comm]⟩
end

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {a b c d e n : ℕ} {ψ : AddCharacter K}
  {π π' : SmRep (MGL a K)} {τ τ' : SmRep (MGL b K)} {σ : SmRep (MGL c K)}

lemma ev_map (h : a+b=n) (L : π' →ₗ[ℂ] ℂ) (S : τ' →ₗ[ℂ] ℂ)
    (i : π.Hom π') (j : τ.Hom τ') (g) (f) :
    ev h π' τ' L S g (lowerProdMap h i j f) =
      ev h π τ (L.comp i.toLinearMap) (S.comp j.toLinearMap) g f := by
  rw [ev_eq,lowerEval_lowerProdMap,tensorEval_map,ev_eq]

omit [LocalFld K] [IsUltrametricDist K] in
lemma lin_id (L : π →ₗ[ℂ] ℂ) : L.comp (SmRep.Hom.id π).toLinearMap = L := rfl



section
variable [LowerAssociation K]
variable (hab : a+b=d) (hdc : d+c=n) (hbc : b+c=e) (hae : a+e=n)
  (L : π →ₗ[ℂ] ℂ) (R : τ →ₗ[ℂ] ℂ) (S : σ →ₗ[ℂ] ℂ)

lemma ev_assoc (g) (f) :
    ev hae π (lowerProdAt hbc τ σ) L (ev hbc τ σ R S 1) g
        (lowerAssoc hab hdc hbc hae π τ σ f) =
      ev hdc (lowerProdAt hab π τ) σ (ev hab π τ L R 1) S g f := by
  have e := congrArg (tensorEval L (tensorEval R S))
    (lowerAssoc_eval hab hdc hbc hae π τ σ g f)
  rw [tensorEval_assoc,tensorEval_map,tensorEval_map] at e
  exact e.symm

lemma ev_assoc_symm (g) (f) :
    ev hdc (lowerProdAt hab π τ) σ (ev hab π τ L R 1) S g
        ((lowerAssoc hab hdc hbc hae π τ σ).symm f) =
      ev hae π (lowerProdAt hbc τ σ) L (ev hbc τ σ R S 1) g f := by
  rw [← ev_assoc hab hdc hbc hae,SmRep.Iso.apply_symm_apply]
end

lemma nu_cross (hab : a+b=d) (s : ℂ) (Y : Matrix (Fin a) (Fin b) K) :
    nu s (cross hab Y) = 1 := by
  rw [cross,map_mul,nu_unip _ (rad₂_mem_unip ..)]
  simp [nu_apply,detNorm_swap]

variable [MeasurableSpace K] [BorelSpace K]


lemma IsCrossMap.step₂ {hbc : b+c=e} (hae : a+e=n)
    {M : Operator hbc τ σ} (hm : IsCrossMap hbc ψ M)
    (L : π →ₗ[ℂ] ℂ) (R : wh ψ τ) (S : wh ψ σ) (g) (f) :
    ev hae π (lowerProdAt (rev hbc) σ τ) L (ev (rev hbc) σ τ S.val R.val 1) g
        (lowerProdMap hae (.id π) M f) =
      ∫ Y, ev hae π (lowerProdAt hbc τ σ) L (ev hbc τ σ R.val S.val 1)
        (block₂ _ _ hae (1,cross hbc Y) * g) f ∂rect ψ := by
  obtain ⟨w,h⟩ := tensorEval_right L (lowerEval hae π (lowerProdAt hbc τ σ) g f)
  rw [ev_map,lin_id,ev_eq,h,LinearMap.comp_apply]
  change ev (rev hbc) _ _ _ _ _ (M w) = _
  rw [hm]
  apply integral_congr_ae
  filter_upwards with Y
  rw [mul_one,ev_eq hae,lowerEval_block,deltaHalf_nu,map_one,nu_cross,
    one_mul,inv_one,one_smul,tensorEval_map]
  dsimp only
  rw [map_one,show L.comp 1 = L from rfl,h,LinearMap.comp_apply,ev_ρ,one_mul]


lemma IsCrossMap.step₁ {hab : a+b=d} (hdc : d+c=n)
    {M : Operator hab π τ} (hm : IsCrossMap hab ψ M)
    (L : wh ψ π) (R : wh ψ τ) (S : σ →ₗ[ℂ] ℂ) (g) (f) :
    ev hdc (lowerProdAt (rev hab) τ π) σ (ev (rev hab) τ π R.val L.val 1) S g
        (lowerProdMap hdc M (.id σ) f) =
      ∫ Y, ev hdc (lowerProdAt hab π τ) σ (ev hab π τ L.val R.val 1) S
        (block₂ _ _ hdc (cross hab Y,1) * g) f ∂rect ψ := by
  obtain ⟨w,h⟩ := tensorEval_left S (lowerEval hdc (lowerProdAt hab π τ) σ g f)
  rw [ev_map,lin_id,ev_eq,h,LinearMap.comp_apply]
  change ev (rev hab) _ _ _ _ _ (M w) = _
  rw [hm]
  apply integral_congr_ae
  filter_upwards with Y
  rw [mul_one,ev_eq hdc,lowerEval_block,deltaHalf_nu,map_one,nu_cross,
    one_mul,inv_one,one_smul,tensorEval_map]
  dsimp only
  rw [map_one,show S.comp 1 = S from rfl,h,LinearMap.comp_apply,ev_ρ,one_mul]

omit [LocalFld K] [IsUltrametricDist K] [MeasurableSpace K] [BorelSpace K]

open scoped Matrix

lemma cross_mulVec (h : a+b=n) (X : Matrix (Fin a) (Fin b) K) (y) (x) :
    (cross h X).val *ᵥ cat (rev h) y x = cat h (x + X *ᵥ y) y := by
  rw [cross,Units.val_mul, ← mulVec_mulVec,swap₂_mulVec_cat,rad₂_mulVec_cat]


lemma cross_vcat {k : ℕ} (hab : a+b=d) (hdc : d+c=n) (hbc : b+c=e) (hae : a+e=n)
    (hac : a+c=k) (hkb : k+b=n)
    (X : Matrix (Fin a) (Fin c) K) (Y : Matrix (Fin b) (Fin c) K) :
    block₂ _ _ hae (1,cross hbc Y) * block₂ _ _ hkb (cross hac X,1) =
      cross hdc (vcat hab X Y) := by
  apply ext_mulVec_cat (rev hdc)
  intro z t
  obtain ⟨x,y,rfl⟩ := cat_surj hab t
  rw [cross_mulVec,vcat_mulVec,← cat_assoc (rev hac) hkb hab (rev hdc),Units.val_mul,
    ← mulVec_mulVec,block₂_mulVec_cat]
  dsimp only
  rw [Units.val_one,one_mulVec,cross_mulVec,cat_assoc hac hkb (rev hbc) hae,
    block₂_mulVec_cat]
  dsimp only
  rw [Units.val_one,one_mulVec,cross_mulVec,← cat_assoc hab hdc hbc hae]
  congr 1
  apply cat_ext hab <;> simp

end OAI.NumberTheory.Langlands.FiniteRS
