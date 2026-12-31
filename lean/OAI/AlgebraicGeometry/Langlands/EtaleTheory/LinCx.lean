module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Cx.One
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Graded

/-! # Scalar action on complexes -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

structure LinCx (R : Type) [CommRing R] where
  cx : Cx
  mul (r : R) : cx.Hom cx
  add_mul (r s : R) : mul (r+s) = mul r + mul s
  one_mul : mul 1 = cx.id
  mul_mul (r s : R) : mul (r*s) = (mul r).comp (mul s)

namespace LinCx

variable {R S : Type} [CommRing R] [CommRing S] (A B C : LinCx R)

lemma zero_mul : A.mul 0 = 0 := by simpa using A.add_mul 0 0

def term : GMod R where
  V i := A.cx.X i
  module i := {
    smul := fun r x => (A.mul r).f i x
    smul_zero := fun r => map_zero _
    smul_add := fun _ => map_add _
    one_smul := fun x => by
      change (A.mul _).f i x = _
      rw [one_mul]; rfl
    mul_smul := fun r s x => by
      change (A.mul _).f i x = _
      rw [mul_mul]; rfl
    add_smul := fun r s x => by
      change (A.mul _).f i x = _
      rw [add_mul]; rfl
    zero_smul := fun x => by
      change (A.mul _).f i x = _
      rw [zero_mul]; rfl
  }

def H : GMod R where
  V i := A.cx.H i
  module i := {
    smul := fun r x => (A.mul r).H i x
    smul_zero := fun r => map_zero _
    smul_add := fun _ => map_add _
    one_smul := fun x => by
      change (A.mul _).H i x = _
      rw [one_mul, Cx.Hom.id_H]; rfl
    mul_smul := fun r s x => by
      change (A.mul _).H i x = _
      rw [mul_mul, Cx.Hom.comp_H]; rfl
    add_smul := fun r s x => by
      change (A.mul _).H i x = _
      rw [add_mul, Cx.Hom.add_H]; rfl
    zero_smul := fun x => by
      change (A.mul _).H i x = _
      rw [zero_mul, Cx.Hom.zero_H]; rfl
  }

def d (i) : A.term i →ₗ[R] A.term (i+1) :=
  ⟨(A.cx.d i).toAddHom, fun r x => (A.mul r).comm i x⟩

structure Map (A : LinCx R) (B : LinCx S) (σ : R →+* S) where
  f : A.cx.Hom B.cx
  comm (r) : f.comp (A.mul r) = (B.mul (σ r)).comp f

abbrev Hom := Map A B (.id R)

structure Pair where
  p : A.cx.Pair B.cx C.cx
  left (r) : p.Comm p (A.mul r) B.cx.id (C.mul r)
  right (r) : p.Comm p A.cx.id (B.mul r) (C.mul r)

variable {A B C} {D : LinCx S} {σ : R →+* S}

def Map.term (f : A.Map D σ) (i) : A.term i →ₛₗ[σ] D.term i :=
  ⟨(f.f.f i).toAddHom, fun r x => congrArg (fun h => Cx.Hom.f h i x) (f.comm r)⟩

def Map.H (f : A.Map D σ) (i) : A.H i →ₛₗ[σ] D.H i := by
  refine ⟨(f.f.H i).toAddHom, fun r x => ?_⟩
  have h := congrArg (fun g => Cx.Hom.H g i x) (f.comm r)
  rw [Cx.Hom.comp_H,Cx.Hom.comp_H] at h
  exact h

def Pair.term (p : A.Pair B C) : A.term.Bilin B.term C.term :=
  fun {_ _ _} e => LinearMap.mk₂ _ (fun a b => p.p.cup e a b)
    (fun a b x => DFunLike.congr_fun (map_add _ a b) x)
    (fun r x y => (p.left r e x y).symm)
    (fun _ => map_add _)
    (fun r x y => (p.right r e x y).symm)

def Pair.H (p : A.Pair B C) : A.H.Bilin B.H C.H := by
  refine fun {_ _ _} e => LinearMap.mk₂ _ (fun a b => p.p.H e a b)
    (fun a b x => DFunLike.congr_fun (map_add _ a b) x) ?_ (fun _ => map_add _) ?_
  · intro r x y
    have h := (p.left r).H e x y
    rw [Cx.Hom.id_H] at h
    exact h.symm
  · intro r x y
    have h := (p.right r).H e x y
    rw [Cx.Hom.id_H] at h
    exact h.symm

end LinCx
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
