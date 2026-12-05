module

public import OAI.AlgebraicTopology.FaceSystem.Complex

namespace OAI

@[expose] public section

/-!
Submodules spanned by specified sets of cells.
-/
set_option autoImplicit false
noncomputable section
namespace AlgebraicTopology.FaceSystem
open LinearMap AugmentedComplex AugmentedComplex.Subcomplex Set Function
universe u v w w'
variable {A : FaceSystem.{u}} {B : FaceSystem.{v}} {k : Type w} [CommRing k]
 {W : Type w'} [AddCommGroup W] [Module k W]
variable {n m : ℕ}
variable {x : (A.chain k).M n} {u : A.C n}
variable (S S' : Set (A.C n))
-- avoid directly using Finsupp lemmas everywhere

def carrier : Submodule k ((A.chain k).M n) := Finsupp.supported k k S
lemma carrier_def (x : (A.chain k).M n) : x ∈ carrier S ↔
    ((x : A.Chains k n).support : Set (A.C n)) ⊆ S := Iff.rfl
lemma carrier_non {x : A.Chains k n} : x ∈ (carrier S).carrier ↔ ∀ y, x y ≠ 0 → y ∈ S := by
  rw [show x ∈ (carrier S).carrier ↔ (x : (A.chain k).M n) ∈ carrier S from Iff.rfl, carrier_def]
  simp [Set.subset_def]
lemma support_univ : carrier (k := k) (Set.univ : Set (A.C n)) =⊤ := Finsupp.supported_univ
lemma support_empty : carrier (k := k) (∅ : Set (A.C n)) =⊥ := Finsupp.supported_empty
lemma mono (p : S ⊆ S') : carrier (k := k) S ≤ carrier S' := Finsupp.supported_mono p
lemma masked : carrier (k := k) (S ∩ S') = carrier S⊓carrier S' := Finsupp.supported_inter S S'
lemma carrier_union : carrier (k := k) (S ∪ S') = carrier S⊔carrier S' := Finsupp.supported_union S S'
lemma carrier_span : carrier (k := k) S = Submodule.span _ (basisVector '' S) :=
    Finsupp.supported_eq_span_single k S
lemma basis_mem_support (hu : u ∈ S) : (basisVector u : (A.chain k).M n) ∈ carrier S :=
    Finsupp.single_mem_supported k 1 hu
lemma support_le {L : Submodule k ((A.chain k).M n)}
    (h : ∀ x : A.C n, x ∈ S → basisVector x ∈ L) : carrier S ≤ L := by
 rw [carrier_span]; apply Submodule.span_le.mpr; rintro _ ⟨x, hx, rfl⟩; exact h x hx
lemma maps_support (f : (A.chain k).M n →ₗ[k] W) (L : Submodule k W)
    (h : ∀ x : A.C n, x∈S → f (basisVector x) ∈ L) : carrier S ≤ L.comap f := support_le S h
lemma mem_of_support (f : (A.chain k).M n →ₗ[k] W) (L : Submodule k W)
    (h : ∀ x : A.C n, f (basisVector x) ∈ L) (x) : f x∈ L :=
 maps_support _ f L (fun x _ => h x) (show x ∈ carrier univ by rw [support_univ]; exact Submodule.mem_top)
lemma equal_on (f g : (A.chain k).M n →ₗ[k] W)
    (h : ∀ x ∈ S, f (basisVector x)=g (basisVector x)) (w : x∈ carrier S) : f x=g x :=
 sub_eq_zero.mp (show (f-g) x = 0 from support_le S (L := ker (f-g)) (fun x s => mem_ker.mpr (sub_eq_zero.mpr (h x s))) w)

def SupportedOn (P : ∀ n, Set (A.C n))
    (h : ∀ n (i : Fin (n+1)), MapsTo (A.face i) (P (n+1)) (P n)) : Subcomplex (A.chain k) :=
  ⟨carrier (P _), fun {n x} hx => maps_support (P (n+1)) (L := carrier (P n)) (f := (A.chain k).d)
     (fun z hz => by rw [d_basis]; exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (basis_mem_support _ (h n i hz))) hx⟩
end AlgebraicTopology.FaceSystem

end

end

end OAI
