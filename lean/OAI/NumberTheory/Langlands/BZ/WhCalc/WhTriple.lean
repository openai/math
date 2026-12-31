module

public import OAI.NumberTheory.Langlands.BZ.WhCalc.WhProbes
import OAI.NumberTheory.Langlands.MGL.Cat
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Box-test proof of strict associativity of induced Whittaker functionals
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ.WhCalc

open MeasureTheory.Langlands

open Matrix MGL Geo _root_.MeasureTheory
open scoped TensorProduct
variable {K : Type} [NontriviallyNormedField K] {a b c d e n : ℕ}

private lemma v_box (hab : a+b=d) (X : Mat K a c) (Y : Mat K b c) :
    vcat hab X Y ∈ box ↔ X ∈ box ∧ Y ∈ box := by
  simp only [mem_box]
  constructor
  · exact fun h => ⟨fun i j => by simpa using h (catL hab i) j,
      fun i j => by simpa using h (catR hab i) j⟩
  · rintro ⟨x,y⟩ i
    refine cat_cases hab ?_ ?_ i
    · simpa using x
    · simpa using y

private lemma transpose_box (X : Mat K a b) : Xᵀ ∈ box ↔ X ∈ box := by
  rw [mem_box,mem_box]
  exact forall_comm

variable (hab : a+b=d) (hdc : d+c=n) (hbc : b+c=e) (hae : a+e=n)

private lemma cross (X : Mat K a b) (D : Mat K a c) (Y : Mat K b c) :
    nb hdc (nr hab X) 1 * nr hdc (vcat hab (D-X*Y) Y) =
    nb hae 1 (nr hbc Y) * nr hae (hcat hbc X D) := by
  apply Subtype.ext
  change block₂ _ _ hdc (rad₂ _ _ hab X, 1) * rad₂ _ _ hdc _ =
    block₂ _ _ hae (1,rad₂ _ _ hbc Y) * rad₂ _ _ hae _
  apply ext_mulVec_cat hdc
  intro x z
  obtain ⟨x,y,rfl⟩ := cat_surj hab x
  simp only [Units.val_mul, ← mulVec_mulVec]
  conv => rhs; rw [cat_assoc _ _ hbc hae]
  simp only [rad₂_mulVec_cat,block₂_mulVec_cat,Units.val_one,one_mulVec,vcat_mulVec,cat_add,
    hcat_mulVec,sub_mulVec,← mulVec_mulVec,mulVec_add]
  rw [cat_assoc hab hdc hbc hae]
  congr 1
  abel

variable [IsUltrametricDist K]

private lemma box_center (X : Mat K a b) (D : Mat K a c) (Y : Mat K b c)
    (x : X ∈ box) (y : Y ∈ box) :
    D-X*Y ∈ box ↔ D ∈ box := by
  rw [mem_box] at x y
  have small i j : ‖(X * Y) i j‖ ≤ 1 := by
    rw [mul_apply]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun k _ => ?_
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (x i k)).trans (y k j)
  rw [mem_box,mem_box]
  constructor
  · intro t i j
    conv => lhs; rw [← sub_add_cancel D (X*Y),Matrix.add_apply]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (t i j) (small i j))
  · intro t i j
    rw [Matrix.sub_apply,sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (t i j)
      ((norm_neg _).trans_le (small i j)))

private lemma change_coordinates (W : Mat K a e) (Y : Mat K b c) :
    ∃ X Z, nb hdc (nr hab X) 1 * nr hdc Z = nb hae 1 (nr hbc Y) * nr hae W ∧
      (X ∈ box ∧ Z ∈ box ↔ Y ∈ box ∧ W ∈ box) := by
  obtain ⟨X,D,rfl⟩ : ∃ X D, W = hcat hbc X D := by
    obtain ⟨x,d,g⟩ := cat_surj hbc Wᵀ
    exact ⟨(Matrix.of x)ᵀ,(Matrix.of d)ᵀ,
      transpose_injective ((congrArg Matrix.of g).trans (by rfl))⟩
  refine ⟨_,_,cross hab hdc hbc hae _ _ _,?_⟩
  rw [v_box,hcat,transpose_box,v_box,transpose_box,transpose_box]
  exact ⟨fun ⟨x,d,y⟩ => ⟨y,x,(box_center _ _ _ x y).mp d⟩,
    fun ⟨y,x,d⟩ => ⟨x,(box_center _ _ _ x y).mpr d,y⟩⟩

variable [LocalFld K] (ψ : AddCharacter K)
variable {π : SmRep (MGL a K)} {τ : SmRep (MGL b K)} {σ : SmRep (MGL c K)}

private lemma outer (A : unip a K) (B : unip b K) (X : Mat K a b)
    (v : lowerProdAt hab π τ) :
    let g := nb hab A B * nr hab X
    (ψ.whit g)⁻¹ • lowerEval hab π τ g v =
      ((ψ.whit A) * (ψ.whit B))⁻¹ • TensorProduct.map (π.ρ A) (τ.ρ B) (F hab ψ X v) := by
  dsimp only
  rw [map_mul,whit_nb,F,LinearMap.smul_apply,map_smul,smul_smul,mul_inv]
  rw [show (nb hab A B * nr hab X).val = block₂ _ _ hab (A,B) * rad₂ _ _ hab X from rfl,
    lowerEval_block]
  simp [deltaHalf_apply,det_of_mem_unip A.property,det_of_mem_unip B.property,nr]

private lemma left (X : Mat K a b) (Z : Mat K d c)
    (v : lowerProdAt hdc (lowerProdAt hab π τ) σ) :
    let g := nb hdc (nr hab X) 1 * nr hdc Z
    TensorProduct.map (lowerEval hab π τ 1) LinearMap.id
      ((ψ.whit g)⁻¹ • lowerEval hdc _ σ g v) =
    TensorProduct.map (F hab ψ X) LinearMap.id (F hdc ψ Z v) := by
  dsimp only
  rw [outer,map_one,mul_one]
  generalize F hdc ψ Z v = z
  induction z with
  | tmul x y =>
    simp [lowerEval_ρ,F,nr,TensorProduct.smul_tmul']
  | add x y hx hy => rw [map_add, smul_add,map_add,map_add,hx,hy]

private lemma right (W : Mat K a e) (Y : Mat K b c)
    (v : lowerProdAt hae π (lowerProdAt hbc τ σ)) :
    let g := nb hae 1 (nr hbc Y) * nr hae W
    TensorProduct.map LinearMap.id (lowerEval hbc τ σ 1)
      ((ψ.whit g)⁻¹ • lowerEval hae π _ g v) =
    TensorProduct.map LinearMap.id (F hbc ψ Y) (F hae ψ W v) := by
  dsimp only
  rw [outer,map_one,one_mul]
  generalize F hae ψ W v = z
  induction z with
  | tmul x y =>
    simp [lowerEval_ρ,F,nr,TensorProduct.tmul_smul]
  | add x y hx hy => rw [map_add, smul_add,map_add,map_add,hx,hy]

variable {hab hdc hbc hae}
variable {f : (lowerProdAt hdc (lowerProdAt hab π τ) σ).Iso (lowerProdAt hae π (lowerProdAt hbc τ σ))}
variable (hf : IsLowerAssoc hab hdc hbc hae π τ σ f)
include hf

open Classical in
private lemma toRight (x : π) (y : τ) (z : σ) (W : Mat K a e) (Y : Mat K b c) :
    TensorProduct.map LinearMap.id (F hbc ψ Y) (F hae ψ W
        (f (test hdc ψ (test hab ψ (x ⊗ₜ y) ⊗ₜ z)))) =
      if Y ∈ box ∧ W ∈ box then (x ⊗ₜ[ℂ] (y ⊗ₜ[ℂ] z)) else 0 := by
  obtain ⟨X,Z,e,b⟩ := change_coordinates hab hdc hbc hae W Y
  rw [← right,← e,map_smul, ← hf, ← map_smul, ← map_smul, left,
    (test_spec ..).2]
  simp only [← b]
  by_cases hz : Z ∈ box
  · rw [Set.indicator_of_mem hz,TensorProduct.map_tmul,(test_spec ..).2]
    by_cases hx : X ∈ box <;> simp [hx,hz]
  · simp [hz]

omit hf

section
variable {S T U : Type} [AddCommGroup S] [Module ℂ S] [AddCommGroup T] [Module ℂ T]
  [AddCommGroup U] [Module ℂ U] (l : S →ₗ[ℂ] ℂ)

private def contract : (S ⊗[ℂ] T) →ₗ[ℂ] T :=
  (TensorProduct.lid ℂ T).toLinearMap.comp (TensorProduct.map l LinearMap.id)

private lemma contract_tmul (x : S) (y : T) :
    contract l (x ⊗ₜ y) = l x • y := by simp [contract]

private lemma contract_map (z : S ⊗[ℂ] T) (L : T →ₗ[ℂ] U) :
    L (contract l z) = contract l (TensorProduct.map LinearMap.id L z) := by
  induction z with
  | tmul x y => simp [contract_tmul]
  | add x y hx hy => simp [hx,hy]

private lemma eval_contract (r : T →ₗ[ℂ] ℂ) (z : S ⊗[ℂ] T) :
    tensorEval l r z = r (contract l z) := by
  induction z with
  | tmul x y => simp [contract_tmul]
  | add x y hx hy => simp [hx,hy]
end

variable {ψ} [MeasurableSpace K] [BorelSpace K] (hne : ψ ≠ 1)
  (m : Measure K) [m.IsAddHaarMeasure]
  (L : wh ψ π) (M : wh ψ τ) (N : wh ψ σ)

include hne

private lemma eval_if (v : lowerProdAt hab π τ) (z : ℂ)
    (e : ∀ X, tensorEval L.val M.val (F hab ψ X v) = box.indicator (fun _ => z) X) :
    (inducedWh m hab L M).val v = (matMeasure (Fin a) (Fin b) m).real box * z := by
  have g : inducedWhIntegrand hab L M v = box.indicator (fun _ => z) :=
    (integrand hab ψ L M v).trans (funext e)
  rw [integral_wh hab ψ hne m L M v, g, integral_indicator box_open.measurableSet,
    setIntegral_const]
  · rfl
  rw [g]
  exact HasCompactSupport.of_support_subset_isCompact box_compact
    (Set.support_indicator_subset ..)

include hf

private lemma test_right (x : π) (y : τ) (z : σ) :
    (inducedWh m hae L (inducedWh m hbc M N)).val
        (f (test hdc ψ (test hab ψ (x ⊗ₜ y) ⊗ₜ z))) =
      (matMeasure (Fin a) (Fin e) m).real box *
      ((matMeasure (Fin b) (Fin c) m).real box * (L.val x * (M.val y * N.val z))) := by
  apply eval_if hne
  intro W
  rw [eval_contract]
  have t (u v : ℂ) :
      box.indicator (fun _ => u*v) W = u * box.indicator (fun _ => v) W := by
    by_cases h : W ∈ box <;> simp [h]
  rw [t]
  apply eval_if hne
  intro Y
  rw [contract_map, toRight ψ hf]
  by_cases hy : Y ∈ box
  · by_cases hw : W ∈ box <;> simp [hy,hw,contract_tmul]
  · simp [hy]

theorem assoc :
    whPull ψ f.toHom (inducedWh m hae L (inducedWh m hbc M N)) =
      inducedWh m hdc (inducedWh m hab L M) N := by
  apply values_probes hne (values_probes hne (values_id _) (values_id _)) (values_id _)
  funext ⟨⟨x,y⟩,z⟩
  refine (test_right hf hne m L M N x y z).trans
    (Eq.trans ?_ (test_induced m hne (inducedWh m hab L M) N
      (test hab ψ (x ⊗ₜ y)) z).symm)
  rw [test_induced m hne, box_vol, box_vol, box_vol, box_vol]
  subst d; subst e
  rw [mul_add,add_mul,pow_add,pow_add]
  push_cast
  ring

end OAI.NumberTheory.Langlands.BZ.WhCalc
