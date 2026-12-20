module
public import Mathlib.RingTheory.IsTensorProduct

/-!
# Ring pushouts

Unbundled criterion for a ring square to be a pushout. The definition
tests at the tensor product universe, plus uniqueness for endomorphisms.
The API gives universality in every universe.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.AG

open scoped TensorProduct
open Function

universe u v
variable {R : Type*} {S : Type u} {T : Type v} {P Q : Type*}
  [CommRing R] [CommRing S] [CommRing T] [CommRing P] [CommRing Q]

structure RingPush (f : R →+* S) (g : R →+* T) (a : S →+* P) (b : T →+* P) : Prop where
  comm : a.comp f = b.comp g
  lifts' : ∀ {Q : Type (max u v)} [CommRing Q] (x : S →+* Q) (y : T →+* Q),
    x.comp f = y.comp g → ∃ k : P →+* Q, k.comp a = x ∧ k.comp b = y
  unique' : ∀ k : P →+* P, k.comp a = a → k.comp b = b → k = RingHom.id P

namespace RingPush
variable {f : R →+* S} {g : R →+* T} {a : S →+* P} {b : T →+* P}

section
variable [Algebra R S] [Algebra R T]
open Algebra.TensorProduct


private theorem tensor_lifts (x : S →+* Q) (y : T →+* Q)
    (h : x.comp (algebraMap R S) = y.comp (algebraMap R T)) :
    ∃ k : S ⊗[R] T →+* Q, k.comp includeLeftRingHom = x ∧
      k.comp includeRight.toRingHom = y := by
  let := (x.comp (algebraMap R S)).toAlgebra
  let u : S →ₐ[R] Q := ⟨x,fun _ => rfl⟩
  let v : T →ₐ[R] Q := ⟨y,fun z => DFunLike.congr_fun h.symm z⟩
  let k := lift u v (fun _ _ => Commute.all ..)
  refine ⟨k.toRingHom,RingHom.ext fun s => ?_,RingHom.ext fun t => ?_⟩
  · change lift u v (fun _ _ => Commute.all ..) (s ⊗ₜ[R] 1) = u s
    rw [lift_tmul,map_one,mul_one]
  · change lift u v (fun _ _ => Commute.all ..) (1 ⊗ₜ[R] t) = v t
    rw [lift_tmul,map_one,one_mul]

theorem tensor : RingPush (algebraMap R S) (algebraMap R T)
    (includeLeftRingHom (B := T) (R := R)) includeRight.toRingHom where
  comm := includeLeftRingHom_comp_algebraMap
  lifts' := tensor_lifts
  unique' _ h k := ringHom_ext h k


theorem exists_bijective (h : RingPush (algebraMap R S) (algebraMap R T) a b) :
    ∃ k : S ⊗[R] T →+* P, Bijective k ∧
      k.comp includeLeftRingHom = a ∧ k.comp includeRight.toRingHom = b := by
  obtain ⟨k,c,d⟩ := tensor_lifts a b h.comm
  obtain ⟨i,e,f⟩ := h.lifts' (Q := S ⊗[R] T) includeLeftRingHom includeRight.toRingHom
    (includeLeftRingHom_comp_algebraMap (A := S) (B := T))
  have ki := h.unique' (k.comp i) (by rw [RingHom.comp_assoc,e,c])
    (by rw [RingHom.comp_assoc,f,d])
  have ik : i.comp k = RingHom.id _ := ringHom_ext
    (by rw [RingHom.comp_assoc,c,e]; rfl)
    (by rw [RingHom.comp_assoc,d,f]; rfl)
  exact ⟨k,⟨LeftInverse.injective (g := i) (DFunLike.congr_fun ik),
    fun p => ⟨_,DFunLike.congr_fun ki p⟩⟩,c,d⟩

end

open Algebra.TensorProduct


theorem lifts (h : RingPush f g a b) (x : S →+* Q) (y : T →+* Q)
    (c : x.comp f = y.comp g) :
    ∃ k : P →+* Q, k.comp a = x ∧ k.comp b = y := by
  let := f.toAlgebra
  let := g.toAlgebra
  obtain ⟨i,e,d⟩ := h.lifts' (Q := S ⊗[R] T) includeLeftRingHom includeRight.toRingHom
    (includeLeftRingHom_comp_algebraMap (R := R) (A := S) (B := T))
  obtain ⟨k,rfl,rfl⟩ := tensor_lifts (R := R) x y c
  exact ⟨k.comp i,by rw [RingHom.comp_assoc,e], by rw [RingHom.comp_assoc,d]⟩

theorem hom_ext (h : RingPush f g a b) {x y : P →+* Q}
    (e : x.comp a = y.comp a) (d : x.comp b = y.comp b) : x = y := by
  let := f.toAlgebra
  let := g.toAlgebra
  obtain ⟨k,hk,rfl,rfl⟩ := exists_bijective (R := R) h
  have l : x.comp k = y.comp k := ringHom_ext e d
  exact RingHom.ext fun p => by obtain ⟨z,rfl⟩ := hk.2 p; exact DFunLike.congr_fun l z

theorem flip (h : RingPush f g a b) : RingPush g f b a where
  comm := h.comm.symm
  lifts' y x c := by obtain ⟨k,e,d⟩ := h.lifts x y c.symm; exact ⟨k,d,e⟩
  unique' k e d := h.unique' k d e


theorem unique (h : RingPush f g a b) {a' : S →+* Q} {b' : T →+* Q}
    (h' : RingPush f g a' b') :
    ∃ i : P →+* Q, Bijective i ∧ i.comp a = a' ∧ i.comp b = b' := by
  obtain ⟨i,rfl,rfl⟩ := h.lifts a' b' h'.comm
  obtain ⟨j,e,d⟩ := h'.lifts a b h.comm
  have ji := h.unique' (j.comp i) e d
  have ij := h'.unique' (i.comp j) (by rw [RingHom.comp_assoc,e]) (by rw [RingHom.comp_assoc,d])
  exact ⟨i,⟨LeftInverse.injective (g := j) (DFunLike.congr_fun ji),
    fun p => ⟨_,DFunLike.congr_fun ij p⟩⟩,rfl,rfl⟩

theorem post (h : RingPush f g a b) (i : P →+* Q) (hi : Bijective i) :
    RingPush f g (i.comp a) (i.comp b) where
  comm := by rw [RingHom.comp_assoc,h.comm,RingHom.comp_assoc]
  lifts' x y c := by
    obtain ⟨k,rfl,rfl⟩ := h.lifts x y c
    let e := RingEquiv.ofBijective i hi
    exact ⟨k.comp e.symm.toRingHom,
      RingHom.ext fun _ => congrArg k (e.symm_apply_apply _),
      RingHom.ext fun _ => congrArg k (e.symm_apply_apply _)⟩
  unique' k e d := by
    have z : k.comp i = i := h.hom_ext e d
    exact RingHom.ext fun q => by obtain ⟨p,rfl⟩ := hi.2 q; exact DFunLike.congr_fun z p


theorem pre (h : RingPush f g a b) (i : Q →+* R) (hi : Surjective i) :
    RingPush (f.comp i) (g.comp i) a b where
  comm := by rw [← RingHom.comp_assoc,h.comm,RingHom.comp_assoc]
  lifts' x y c := h.lifts x y (RingHom.ext fun r => by
    obtain ⟨q,rfl⟩ := hi r; exact DFunLike.congr_fun c q)
  unique' := h.unique'

theorem side (h : RingPush f g a b) (i : Q →+* S) (hi : Bijective i)
    (f' : R →+* Q) (e : i.comp f' = f) :
    RingPush f' g (a.comp i) b where
  comm := by rw [RingHom.comp_assoc,e,h.comm]
  lifts' x y c := by
    let w := RingEquiv.ofBijective i hi
    let z := x.comp w.symm.toRingHom
    have zi : z.comp i = x := RingHom.ext fun _ => congrArg x (w.symm_apply_apply _)
    obtain ⟨k,ek,dk⟩ := h.lifts z y (by rw [← e,← RingHom.comp_assoc,zi,c])
    exact ⟨k,by rw [← RingHom.comp_assoc,ek,zi],dk⟩
  unique' k c d := h.unique' k (RingHom.ext fun s => by
    obtain ⟨q,rfl⟩ := hi.2 s; exact DFunLike.congr_fun c q) d


theorem iff_isPushout [Algebra R S] [Algebra R T] [Algebra S P] [Algebra T P]
    [Algebra R P] [IsScalarTower R S P] [IsScalarTower R T P] :
    RingPush (algebraMap R S) (algebraMap R T) (algebraMap S P) (algebraMap T P) ↔
      Algebra.IsPushout R S T P := by
  constructor
  · intro h
    obtain ⟨k,hk,c,d⟩ := h.exists_bijective
    let e : S ⊗[R] T ≃ₐ[S] P := AlgEquiv.ofRingEquiv (f := RingEquiv.ofBijective k hk)
      (fun s => DFunLike.congr_fun c s)
    exact ⟨IsBaseChange.of_equiv e.toLinearEquiv (fun t => DFunLike.congr_fun d t)⟩
  · intro h
    let e := Algebra.IsPushout.equiv R S T P
    let k : S ⊗[R] T →+* P := e.toRingEquiv.toRingHom
    have c : k.comp includeLeftRingHom = algebraMap S P :=
      RingHom.ext fun s => e.commutes s
    have d : k.comp includeRight.toRingHom = algebraMap T P := RingHom.ext fun t => by
      change Algebra.IsPushout.equiv R S T P (1 ⊗ₜ[R] t) = _
      rw [Algebra.IsPushout.equiv_tmul,map_one,one_mul]
    rw [← c,← d]
    exact tensor.post k e.bijective

end RingPush
end OAI.NumberTheory.BSD.AG
