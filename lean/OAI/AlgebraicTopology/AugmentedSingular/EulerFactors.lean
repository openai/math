module

public import OAI.AlgebraicTopology.AugmentedSingular.EulerOpenCover

/-! Multiplicativity of Euler characteristic for products with selected spaces. -/

namespace OAI

@[expose] public section

/-!
# Constant price factors

Carry Euler identities under product on the first component. Only used for spaces in universe 0.
Eliminates need to invoke any finite generation/triangulation realization theorems.
-/
set_option autoImplicit false
noncomputable section
namespace AlgebraicTopology.AugmentedSingular
open Function Metric Set Filter Topology TopologicalSpace ContinuousMap AugmentedComplex AugmentedComplex.Subcomplex Suspension LinearMap
open scoped unitInterval
universe u
variable {k : Type u} [Field k] {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {A B : Set X} {e a b c d : ℤ}

lemma HasEulerCharacteristic.sum (a' : HasEulerCharacteristic k X a)
    (b' : HasEulerCharacteristic k Y b) : HasEulerCharacteristic k (X ⊕ Y) (a+b) := by
 let A : Set (X⊕Y) := Set.range Sum.inl; let B : Set (X⊕Y) := Set.range Sum.inr
 have h : Set.univ ⊆ interior A ∪ interior B := by
   rw [(show IsOpen A from isOpen_range_inl).interior_eq, (show IsOpen B from isOpen_range_inr).interior_eq]; rintro (x|x) _; exacts [Or.inl (mem_range_self _), Or.inr (mem_range_self _)]
 have W : IsEmpty (↥(A ∩ B)) := ⟨fun ⟨x, u⟩ => by obtain ⟨⟨x, rfl⟩, y, h⟩ := u; cases h⟩
 have t := HasEulerCharacteristic.open_cover h (HasEulerCharacteristic.homeomorph (IsOpenEmbedding.inl.isEmbedding.toHomeomorph) a') (HasEulerCharacteristic.homeomorph (IsOpenEmbedding.inr.isEmbedding.toHomeomorph) b') (HasEulerCharacteristic.empty (k := k)); simpa using t

structure EulerFactor (k : Type u) [Field k] (X : Type) [TopologicalSpace X] (x : ℤ) : Prop where
    product_rule : ∀ {Z : Type} [TopologicalSpace Z] {y}, HasEulerCharacteristic k Z y → HasEulerCharacteristic k (X × Z) (x*y)
namespace EulerFactor
theorem product_left (p : EulerFactor k X a) (q : HasEulerCharacteristic k Y b) :
    HasEulerCharacteristic k (X × Y) (a*b) := p.product_rule q
lemma homotopyEquiv (f : X≃ₕ Y) (p : EulerFactor k X e) : EulerFactor k Y e :=
 ⟨fun {Z} [_] {_} u => HasEulerCharacteristic.homotopyEquiv (f.prodCongr (HomotopyEquiv.refl Z)) (p.product_left u)⟩
lemma homeomorph (f : X≃ₜ Y) (p : EulerFactor k X e) : EulerFactor k Y e :=
    homotopyEquiv f.toHomotopyEquiv p
lemma empty [IsEmpty X] : EulerFactor k X 0 := by constructor; intro Z _ y _; rw [zero_mul]; exact HasEulerCharacteristic.empty
lemma contractible [ContractibleSpace X] : EulerFactor k X 1 := by
 constructor; intro Z _ y u; rw [one_mul]; exact HasEulerCharacteristic.homotopyEquiv (contractible_factor Z X).symm u
lemma characteristic (p : EulerFactor k X a) :
    HasEulerCharacteristic k X a := by rw [← mul_one a]; exact HasEulerCharacteristic.homeomorph (Homeomorph.prodUnique X Unit) (p.product_left HasEulerCharacteristic.contractible)
lemma product_right (p : EulerFactor k Y b) (q : HasEulerCharacteristic k X a) :
    HasEulerCharacteristic k (X × Y)
    (a*b) := by rw [mul_comm]; exact HasEulerCharacteristic.homeomorph (Homeomorph.prodComm Y X) (p.product_left q)
lemma product (p : EulerFactor k X a) (q : EulerFactor k Y b) : EulerFactor k (X × Y) (a*b) := by
 constructor; intro Z _ l k; rw [mul_assoc]; exact HasEulerCharacteristic.homeomorph (Homeomorph.prodAssoc X Y Z).symm (p.product_left (q.product_left k))
lemma sum (p : EulerFactor k X a) (q : EulerFactor k Y b) : EulerFactor k (X ⊕ Y) (a+b) := by
 constructor; intro Z _ y u; rw [add_mul]; exact HasEulerCharacteristic.homeomorph Homeomorph.sumProdDistrib.symm (HasEulerCharacteristic.sum (p.product_left u) (q.product_left u))

lemma discrete_equiv [DiscreteTopology X] [DiscreteTopology Y] (f : X≃ Y)
    (p : EulerFactor k X e) : EulerFactor k Y e := homeomorph
    (X := X) (Y := Y) { f with continuous_toFun := continuous_of_discreteTopology, continuous_invFun := continuous_of_discreteTopology } p
lemma fin (n) : EulerFactor k (Fin n) n := by induction n with
 | zero => rw [Nat.cast_zero]; exact EulerFactor.empty
 | succ n ih => rw [Nat.cast_succ]; exact discrete_equiv finSumFinEquiv (X := (Fin n⊕Fin 1)) (sum ih contractible)
lemma finite_discrete [Fintype X] [DiscreteTopology X] : EulerFactor k X (Fintype.card X) :=
    discrete_equiv (Fintype.equivFin X).symm (fin _)

variable (T : Type) [TopologicalSpace T]
def subtypeProdHomeomorph (A : Set X) : (↥(A ×ˢ (Set.univ : Set T))) ≃ₜ A × T :=
 (Homeomorph.Set.prod ..).trans ((Homeomorph.refl _).prodCongr (Homeomorph.Set.univ _))
lemma open_cover (p : Set.univ ⊆ interior A ∪ interior B) (x : EulerFactor k A a)
    (y : EulerFactor k B b) (z : EulerFactor k ↥(A ∩ B) c) : EulerFactor k X (a+b-c) := by
 constructor; intro V _ u l; rw [sub_mul, add_mul]
 let U : Set V := univ
 apply HasEulerCharacteristic.open_cover (A := A ×ˢ U) (B := B ×ˢ U)
 · rw [interior_prod_eq, interior_prod_eq, isOpen_univ.interior_eq]; intro x _; rcases p (mem_univ x.1) with h|h; exacts [Or.inl ⟨h, mem_univ _⟩, Or.inr ⟨h, mem_univ _⟩]
 · exact HasEulerCharacteristic.homeomorph (subtypeProdHomeomorph V A).symm (x.product_left l)
 · exact HasEulerCharacteristic.homeomorph (subtypeProdHomeomorph V B).symm (y.product_left l)
 rw [Set.prod_inter_prod, Set.inter_self]; exact HasEulerCharacteristic.homeomorph (subtypeProdHomeomorph V _).symm (z.product_left l)

-- Punct model recursion. ℝ×..
lemma punctured_succ {n} (p : EulerFactor k (Punct (0 : EuclideanSpaceModel n)) a) :
    EulerFactor k (Punct (0 : EuclideanSpaceModel (n+1))) (2-a) := by
 apply homotopyEquiv (Suspension.puncturedHomeomorph Suspension.splitCoordinates (x := 0) Suspension.splitCoordinates_zero).toHomotopyEquiv.symm
 rw [show 2-a = 1+1-a by ring]; apply open_cover (PuncturedProduct.cover_interiors (0 : EuclideanSpaceModel n))
 · exact homotopyEquiv (PuncturedProduct.homotopyEquiv_factor _ (by norm_num : (0 : ℝ)<1*1)).symm contractible
 · exact homotopyEquiv (PuncturedProduct.homotopyEquiv_factor _ (by norm_num : (0 : ℝ)<(-1)*(-1))).symm contractible
 exact homotopyEquiv ((PuncturedProduct.overlapHomeomorph _).toHomotopyEquiv.trans (contractible_factor _ ℝ)).symm p
lemma punctured_plane : EulerFactor k (Punct (0 : EuclideanSpaceModel 2)) 0 := by
 let _ : IsEmpty (Punct (0 : EuclideanSpaceModel 0)) := ⟨fun x => x.2 (Subsingleton.elim x.val 0)⟩
 exact (show 2-(2-0 : ℤ) = 0 by ring) ▸ (@punctured_succ k _  (2-(0 : ℤ)) _ (@punctured_succ k _ 0 0 empty))
end EulerFactor
end AlgebraicTopology.AugmentedSingular

end

end

end OAI
