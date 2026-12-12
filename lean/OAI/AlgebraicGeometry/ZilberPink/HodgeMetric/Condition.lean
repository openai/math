module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.ProductBound
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.ShortBasis

/-!
# Bounding condition number
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

open Transport OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open scoped Matrix.Norms.Elementwise

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
variable {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι}
variable {n : Type} [DecidableEq n] [Fintype n]

open FlagGeneration.GrowthBounds Module

local notation "ιQ" => algebraMap ℚ ℂ

omit [DecidableEq n] in
private lemma rep (X : Matrix n n ℂ) (i : n × n) :
    (stdBasis ℂ n n).repr X i = X i.1 i.2 := by
  simp [stdBasis]

private def twist (D : GL n ℂ) : Matrix n n ℂ →ₐ[ℂ] Matrix n n ℂ where
  toFun x := D⁻¹.val * x * D.val
  map_zero' := by simp
  map_one' := by rw [mul_one,Units.inv_mul]
  map_add' _ _ := by rw [mul_add,add_mul]
  map_mul' _ _ := by simp only [Matrix.mul_assoc, Units.mul_inv_cancel_left]
  commutes' a := by rw [← Algebra.commutes, Matrix.mul_assoc, Units.inv_mul,mul_one]

variable {q s t : GrowthTerm}

private lemma price_inv : BoundExists fun u => ∀ {r} {n : Type} [DecidableEq n] [Fintype n]
    (A : Matrix n n ℚ), WithinBound r (Fintype.card n) q → WithinBound r A s →
      WithinBound r (A.map ιQ)⁻¹ u := by
  start_ticket
  intro r n _ _ A hc hA
  rw [Matrix.inv_def, Ring.inverse_eq_inv',
    ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← map_inv₀]
  apply WithinBound.mat
  intro i j
  rw [Matrix.smul_apply, smul_eq_mul]
  apply WithinBound.mul (BoundedScalars.rat.run ((WithinBound.det hc hA).inv))
  exact (WithinBound.adjugate hc (WithinBound.mat (A := A.map ιQ)
    (fun i j => BoundedScalars.rat.run (hA.entry i j)))).entry i j

private lemma price_twist : BoundExists fun u => ∀ {r} {n : Type} [DecidableEq n] [Fintype n]
    {I : Type} (f : I → Matrix n n ℚ)
    (_ : Algebra.adjoin ℂ (Set.range fun i => (f i).map ιQ) = ⊤)
    (D : GL n ℂ),
    WithinBound r (Fintype.card n) q → (∀ i, WithinBound r (f i) s) →
    (∀ i, WithinBound r (twist D ((f i).map ιQ)) t) →
    ∀ i j, WithinBound r (twist D (single i j 1)) u := by
  start_ticket
  intro r n _ _ I f g D hc hf ht i j
  let e := stdBasis ℂ n n
  obtain ⟨b,h⟩ := basis_short e _ g
  choose w l h using h
  have hc₂ := hc.mul hc
  have dim := hc₂.smaller (Fintype.card_prod n n).le
  have len (a) := hc₂.smaller (show (w a).length ≤ _ from by
    simpa [finrank_matrix] using l a)
  let A := Matrix.of fun (i j : n × n) => ((w j).map f).prod i.1 i.2
  have mat : e.toMatrix b = A.map ιQ := by
    ext k a
    rw [Basis.toMatrix_apply,rep, ← h]
    show _ = ((ιQ).mapMatrix (((w a).map f).prod)) _ _
    rw [map_list_prod,List.map_map]
    rfl
  rw [← stdBasis_eq_single, ← b.sum_repr (e (i,j)), map_sum]
  apply WithinBound.mat; intro k m
  rw [Matrix.sum_apply]
  apply WithinBound.sumAll dim; intro a
  rw [map_smul,Matrix.smul_apply,smul_eq_mul]
  apply WithinBound.mul
  · rw [← Basis.toMatrix_apply, ← Matrix.inv_eq_right_inv (e.toMatrix_mul_toMatrix_flip b), mat]
    exact (price_inv.pay A dim (WithinBound.mat (fun x y =>
      (price_word.pay f (w y) hc hf (len y)).entry x.1 x.2))).entry a _
  · rw [← h,map_list_prod,List.map_map]
    exact (price_word.pay _ _ hc ht (len a)).entry k m

omit [DecidableEq n] in
private lemma peak [Nonempty n] (A : Matrix n n ℂ) :
    ∃ i j, ‖A‖ = ‖A i j‖ := by
  obtain ⟨⟨i,j⟩,_,h⟩ := Finset.exists_max_image Finset.univ
    (fun p : n × n => ‖A p.1 p.2‖) Finset.univ_nonempty
  exact ⟨i,j,le_antisymm ((norm_le_iff (norm_nonneg _)).mpr
    fun k l => h (k,l) (Finset.mem_univ _)) A.norm_entry_le_entrywise_sup_norm⟩

theorem condition_number : BoundExists fun u =>
    ∀ {r} {n : Type} [DecidableEq n] [Fintype n] [Nonempty n]
    {I : Type} (f : I → Matrix n n ℚ)
    (_ : Algebra.adjoin ℂ (Set.range fun i => (f i).map ιQ) = ⊤)
    (D : GL n ℂ),
    WithinBound r (Fintype.card n) q → (∀ i, WithinBound r (f i) s) →
    (∀ i, WithinBound r (D⁻¹.val * (f i).map ιQ * D.val) t) →
    WithinBound r (‖D⁻¹.val‖ * ‖D.val‖) u := by
  start_ticket
  intro r n _ _ _ I f g D hc hf ht
  obtain ⟨k,i,h⟩ := peak D⁻¹.val
  obtain ⟨j,l,w⟩ := peak D.val
  rw [h,w,← norm_mul, show _ * _ = twist D (single i j 1) k l by
    simp [twist, mul_apply, single, ite_and]]
  exact ((price_twist.pay f g D hc hf ht i j).entry k l).norm

end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
