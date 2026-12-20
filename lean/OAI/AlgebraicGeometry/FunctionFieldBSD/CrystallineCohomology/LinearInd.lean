module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.UniversalLift
public import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight
/-!
# Restriction of a UVE lift to the kernel

Let g : B → E be a group morphism to the UVE such that
B→E→A is fpqc-surjective. Then g induces a map from the
kernel to the vector part whose image spans all directions:
a linear form v vanishing there must be zero.

Indeed v extends to a function on E by first-order fpqc descent:
locally write a point z as g(y) plus a vector w and evaluate
on w, independent of choices by hypothesis. By universality
such a function must vanish.
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Function

open scoped TensorProduct

namespace OAI.NumberTheory.Transcendence.AGp

/-- Local surjectivity for the fpqc topology. -/
def HomOver.FPSurj {k l R : Type} [CommRing k] [CommRing l] [CommRing R]
    {A : AGp (Sp k)} {B : AGp (Sp l)}
    {s : k →+* R} {t : l →+* R} (f : HomOver A s B t) : Prop :=
  ∀ {T : Type} [CommRing T] (i : R →+* T) (y : B.atPt (i.comp t)),
    ∃ (D : Type) (_ : CommRing D) (_ : Algebra T D) (_ : Module.FaithfullyFlat T D),
      ∃ x, f.pt ((algebraMap T D).comp i) x =
        B.mapPt (algebraMap T D) (RingHom.comp_assoc ..).symm y

namespace UVE

open Algebra.TensorProduct

variable {T : Type} [CommRing T]

private lemma descend_val
    (P : ∀ {D : Type} [CommRing D], (T →+* D) → D → Prop)
    (uniq : ∀ {D : Type} [CommRing D] {i : T →+* D} {x y : D}, P i x → P i y → x = y)
    (nat : ∀ {D D' : Type} [CommRing D] [CommRing D'] {i : T →+* D} {x : D}
      (φ : D →+* D'), P i x → P (φ.comp i) (φ x))
    {B : Type} [CommRing B] [Algebra T B] [Module.FaithfullyFlat T B] {x : B}
    (hx : P (algebraMap T B) x) :
    ∃ y : T, ∀ {D : Type} [CommRing D] {i : T →+* D} {x : D}, P i x → i y = x := by
  have nat' {D D' : Type} [CommRing D] [CommRing D'] [Algebra T D] [Algebra T D'] {x : D}
      (φ : D →ₐ[T] D') (h : P (algebraMap T D) x) : P (algebraMap T D') (φ x) := by
    rw [← φ.comp_algebraMap]
    exact nat _ h
  obtain ⟨y,rfl⟩ := (Algebra.IsEffective.of_faithfullyFlat T B x).mp
    (sub_eq_zero.mpr (uniq
      (nat' (includeLeft : B →ₐ[T] B ⊗[T] B) hx) (nat' includeRight hx)))
  refine ⟨y,?_⟩
  intro D _ i x h
  let := i.toAlgebra
  apply FaithfulSMul.algebraMap_injective D (D ⊗[T] B)
  change (includeLeft : D →ₐ[T] _) (algebraMap T D y) = _
  rw [AlgHom.commutes, ← (includeRight : B →ₐ[T] D ⊗[T] B).commutes]
  change _ = (includeLeft : D →ₐ[T] D ⊗[T] B) x
  exact uniq (nat' (includeRight : B →ₐ[T] D ⊗[T] B) hx)
    (nat' (includeLeft : D →ₐ[T] D ⊗[T] B) h)

open UVBase

variable {k l R : Type} [CommRing k] [CommRing l] [CommRing R]
    {A : AGp (Sp k)} (U : A.UVE) {B : AGp (Sp l)}
    {s : k →+* R} {t : l →+* R}
    (g : HomOver B t U.E s) (hg : ((U.p.atOver s).comp g).FPSurj)

include hg in
lemma exists_ff_split (i : R →+* T) (z : U.E.atPt (i.comp s)) :
    ∃ (D : Type) (_ : CommRing D) (_ : Algebra T D) (_ : Module.FaithfullyFlat T D),
      ∃ y v, U.E.mapPt (algebraMap T D) (RingHom.comp_assoc ..).symm z =
        g.pt ((algebraMap T D).comp i) y + U.i _ v := by
  obtain ⟨D,_,_,_,y,hy⟩ := hg i (U.p.pt _ z)
  rw [← Hom.pt_mapPt, HomOver.comp_pt, Hom.atOver_pt, AddMonoidHom.comp_apply] at hy
  exact ⟨D,_,_,inferInstance,y,U.exists_add_i hy⟩

variable (v : Fin U.n → R)
    (hv : ∀ {D : Type} [CommRing D] (j : R →+* D) y w,
      g.pt j y = U.i _ w → dotProduct (j ∘ v) w = 0)

include hg hv in
private lemma split_val (i : R →+* T) (z : U.E.atPt (i.comp s)) :
    ∃ a : T, ∀ {D : Type} [CommRing D] {j : R →+* D} (φ : T →+* D) (h : φ.comp i = j) y w,
      U.E.mapPt φ (over s h) z = g.pt j y + U.i _ w → φ a = dotProduct (j ∘ v) w := by
  let P {D : Type} [CommRing D] (φ : T →+* D) (b : D) :=
    ∃ y w, U.E.mapPt φ (RingHom.comp_assoc ..).symm z =
      g.pt (φ.comp i) y + U.i _ w ∧ b = dotProduct ((φ.comp i) ∘ v) w
  obtain ⟨D,_,_,_,y,w,he⟩ := U.exists_ff_split g hg i z
  refine (descend_val P ?_ ?_ (B := D) ⟨y,w,he,rfl⟩).imp (fun a ha => by
    rintro T _ _ φ rfl y w h
    exact ha ⟨y,w,h,rfl⟩)
  · rintro T _ φ _ _ ⟨y,w,h,rfl⟩ ⟨y',w',h',rfl⟩
    rw [← sub_eq_zero, ← dotProduct_sub]
    apply hv _ (y'-y)
    rw [map_sub,map_sub]
    rw [sub_eq_sub_iff_add_eq_add]
    exact (h'.symm.trans h).trans (add_comm ..)
  · rintro D D' _ _ φ _ ψ ⟨y,w,h,rfl⟩
    refine ⟨B.mapPt ψ (over t (RingHom.comp_assoc ..).symm) y,ψ ∘ w,?_,RingHom.map_dotProduct ..⟩
    rw [← U.E.mapPt_mapPt φ (over s (i := i) (φ := φ) rfl) ψ
          (over s (RingHom.comp_assoc ..).symm), h, map_add,
        ← g.naturality' ψ (RingHom.comp_assoc ..).symm, mapPt_i]
    rfl

include hg hv in
lemma restriction_faithful : v = 0 := by
  choose f hf using fun {T : Type} [CommRing T] => U.split_val g hg v hv (T := T)
  have base {T : Type} [CommRing T] (i : R →+* T) (w : Fin U.n → T) :
      f i (U.i _ w) = dotProduct (i ∘ v) w :=
    hf i _ (.id T) (RingHom.id_comp _) 0 w (by rw [mapPt_id,map_zero,zero_add])
  funext j
  let w : Fin U.n → R := Pi.single j 1
  have e : v j = f (.id R) (U.i _ w) := by rw [base]; simp [w]
  refine e.trans ((U.universal s).zero (fun _ => f) ?_ ?_ ?_ trivial (.id R) _)
  · intro T _ _ i; simpa using base i 0
  · intro T _ _ i z r v
    obtain ⟨D,_,_,_,y,w,h⟩ := U.exists_ff_split g hg i z
    let a := algebraMap T D
    apply FaithfulSMul.algebraMap_injective T D
    rw [base,map_add,map_mul,hf i z a rfl y w h, RingHom.map_dotProduct,
        hf i _ a rfl y (w + a r • (a ∘ v)), dotProduct_add, dotProduct_smul]
    · rfl
    · rw [map_add,h,mapPt_i,map_add,add_assoc]
      congr 3
      ext; simp
  · rintro T D _ _ i _ _ _ φ rfl z
    obtain ⟨B,_,_,_,y,w,h⟩ := U.exists_ff_split g hg (φ.comp i) (U.E.mapPt φ (over s rfl) z)
    apply FaithfulSMul.algebraMap_injective D B
    rw [hf _ _ _ rfl _ _ h]
    exact (hf i z _ (RingHom.comp_assoc ..) y w (by rw [mapPt_mapPt] at h; exact h)).symm

end UVE
end OAI.NumberTheory.Transcendence.AGp
