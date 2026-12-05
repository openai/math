module

public import OAI.AlgebraicTopology.AugmentedComplex.Subcomplex

namespace OAI

@[expose] public section

/-!
The homology of a direct sum and the exact sequence for sums of subcomplexes.
-/
set_option autoImplicit false
noncomputable section
namespace AlgebraicTopology.AugmentedComplex
open Function LinearMap _root_.OAI.AlgebraicTopology.AugmentedComplex.Subcomplex
universe u v w w'
variable {k : Type u} [CommRing k]
variable (A : AugmentedComplex.{u, v} k) (B : AugmentedComplex.{u, w} k) {C : AugmentedComplex.{u, w'} k}
variable {n : ℕ}
def directSum : AugmentedComplex.{u, max v w} k := { M := fun n => A.M n × B.M n, d := LinearMap.prodMap A.d B.d, sq := fun x => Prod.ext (A.sq x.1) (B.sq x.2) }
namespace directSum
def i₁ : A.Hom (A.directSum B) := ⟨inl k _ _, fun _ => Prod.ext rfl (map_zero B.d)⟩
def i₂ : B.Hom (A.directSum B) := ⟨inr k _ _, fun _ => Prod.ext (map_zero A.d) rfl⟩
def π₁ : (A.directSum B).Hom A := ⟨fst k _ _, fun _ => rfl⟩
def π₂ : (A.directSum B).Hom B := ⟨snd k _ _, fun _ => rfl⟩
variable {A B}
def mk (f : Hom C A) (g : Hom C B) : Hom C (A.directSum B) :=
  ⟨f.f.prod g.f, fun x => Prod.ext (f.comm x) (g.comm x)⟩
def elim (f : A.Hom C) (g : B.Hom C) : Hom (A.directSum B) C :=
  ((π₁ _ _).compose f).add ((π₂ _ _).compose g)
-- biproduct identities imply same on homology
variable (A B)
lemma sum_projections_eq_id : ((π₁ A B).compose (i₁ A B)).add ((π₂ A B).compose (i₂ A B)) =.id
    (A.directSum B) := by
  apply Hom.ext; intro m x; exact Prod.ext (add_zero x.1) (zero_add x.2)
lemma fst_inl : (i₁ A B).compose (π₁ A B) =.id A := Hom.ext _ _ fun _ _ => rfl
lemma snd_inr : (i₂ A B).compose (π₂ A B) =.id B := Hom.ext _ _ fun _ _ => rfl
lemma snd_inl : (i₁ A B).compose (π₂ A B) = .zero := Hom.ext _ _ fun _ _ => rfl
lemma fst_inr : (i₂ A B).compose (π₁ A B) = .zero := Hom.ext _ _ fun _ _ => rfl

def homologyEquiv (n) : (A.directSum B).H n ≃ₗ[k] A.H n × B.H n :=
 LinearEquiv.ofLinearMap (((π₁ A B).homologyMap n).prod ((π₂ A B).homologyMap n)) (((i₁ A B).homologyMap n).coprod ((i₂ A B).homologyMap n)) (by
   apply LinearMap.ext; rintro ⟨x, y⟩; apply Prod.ext
   · change (π₁ A B).homologyMap n ((i₁ A B).homologyMap n x+(i₂ A B).homologyMap n y) = x
     rw [map_add,←LinearMap.comp_apply,←LinearMap.comp_apply,←Hom.homologyMap_comp,←Hom.homologyMap_comp, fst_inl, fst_inr, Hom.homologyMap_zero, Hom.homologyMap_id]; exact add_zero _
   change (π₂ A B).homologyMap n ((i₁ A B).homologyMap n x+(i₂ A B).homologyMap n y) = y
   rw [map_add,←LinearMap.comp_apply,←LinearMap.comp_apply,←Hom.homologyMap_comp,←Hom.homologyMap_comp, snd_inl, snd_inr, Hom.homologyMap_zero, Hom.homologyMap_id]; exact zero_add _)
 (LinearMap.ext fun x => DFunLike.congr_fun (x:=x) (show (i₁ A B).homologyMap n ∘ₗ (π₁ A B).homologyMap n + (i₂ A B).homologyMap n ∘ₗ (π₂ A B).homologyMap n=LinearMap.id from by
   rw [← Hom.homologyMap_comp,← Hom.homologyMap_comp,← Hom.homologyMap_add, sum_projections_eq_id, Hom.homologyMap_id]))
end directSum
namespace Subcomplex
variable {A B} (T L : Subcomplex A)
-- `T ⊓ L → T⊕L → T+L`
def diagonal : Hom (T.inter L).complex (T.complex.directSum L.complex) :=
    directSum.mk (inclusionMap (T.inter_le_left L)) (inclusionMap (T.inter_le_right L))
def fromUnion : Hom (T.complex.directSum L.complex) (T.plus L).complex :=
    directSum.elim (inclusionMap (T.left_le_sum L)) (Hom.zero.sub (inclusionMap (T.right_le_sum L)))
lemma fromUnionVal (x : (T.complex.directSum L.complex).M n) : (T.plus L).inclusion.f
    ((T.fromUnion L).f x) =
    T.inclusion.f ((directSum.π₁ _ _).f x)-L.inclusion.f ((directSum.π₂ _ _).f x) := by change (x.1).1+(0-x.2.1) = x.1.1 -x.2.1; abel

lemma unionSeq : ShortExact (T.diagonal L) (T.fromUnion L) := by
  refine ⟨fun n x y h => Subtype.ext ?_, fun n y => ?_, fun n x => ?_⟩
  · exact congrArg (fun x : (T.complex.directSum L.complex).M _ => x.1.1) h
  · obtain ⟨x, hx, z, hz, e⟩ := (T.mem_plus L).1 y.2
    refine ⟨(⟨x, hx⟩, ⟨-z, L.S.neg_mem hz⟩), Subtype.ext ?_⟩
    refine (T.fromUnionVal L _).trans ?_; change x - -z = y.1; rwa [sub_neg_eq_add]
  constructor
  · intro h
    have W : x.1.1 = x.2.1 := sub_eq_zero.mp ((T.fromUnionVal L _).symm.trans (by rw [h, map_zero]))
    have a : x.1.1∈L.S := W.symm ▸ x.2.2
    exact ⟨(T.inter L).term x.1.1 ⟨x.1.2, a⟩, Prod.ext rfl (Subtype.ext W)⟩
  rintro ⟨y, rfl⟩; apply (T.plus L).shortExact.inj n; rw [fromUnionVal, map_zero]; exact sub_self y.1
end Subcomplex
end AlgebraicTopology.AugmentedComplex

end

end

end OAI
