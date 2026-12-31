module

public import OAI.ArithmeticGeometry.Langlands.AinfBrackets
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.IsTensorProduct

/-!
# The global Ainf order

The tensor product of `AinfC` with the ring of integers; an opaque model to keep
type comparisons inexpensive. Used for number fields; no `NumberField` dependency
until results requiring finiteness.

* `Algebra.IsPushout` and in particular `Algebra.IsPushout.equiv`
* `AinfOrder.lift`, `AinfOrder.map` along field hom, `AinfOrder.phi`
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands

open NumberTheory.Langlands

open NumberField
open scoped TensorProduct

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K]

structure AinfOrder.Model where
  carrier : Type
  [ring : CommRing carrier]
  [left : Algebra (AinfC p) carrier]
  [right : Algebra (𝓞 K) carrier]
  [pushout : Algebra.IsPushout ℤ (AinfC p) (𝓞 K) carrier]

section
attribute [local instance] Algebra.TensorProduct.rightAlgebra

opaque AinfOrder.model : AinfOrder.Model p K :=
  { carrier := AinfC p ⊗[ℤ] 𝓞 K
    pushout := TensorProduct.isPushout }
end

/-- Global Ainf order, tensor with the ring of integers. -/
def AinfOrder := (AinfOrder.model p K).carrier

namespace AinfOrder

instance : CommRing (AinfOrder p K) := (model p K).ring

instance : Algebra (AinfC p) (AinfOrder p K) := (model p K).left

instance : Algebra (𝓞 K) (AinfOrder p K) := (model p K).right

instance : Algebra.IsPushout ℤ (AinfC p) (𝓞 K) (AinfOrder p K) := (model p K).pushout

variable {p K} {R : Type*} [CommRing R]

section lift
variable (f : AinfC p →+* R) (g : 𝓞 K →+* R)

opaque liftAux :
    {F : AinfOrder p K →+* R //
     (∀ x, F (algebraMap (AinfC p) _ x) = f x) ∧
     (∀ x, F (algebraMap (𝓞 K) _ x) = g x)} :=
  ⟨(Algebra.pushoutDesc _ f.toIntAlgHom g.toIntAlgHom (fun _ _ ↦ mul_comm ..)).toRingHom,
    Algebra.pushoutDesc_left _ f.toIntAlgHom g.toIntAlgHom _,
    Algebra.pushoutDesc_right _ f.toIntAlgHom g.toIntAlgHom _⟩

/-- The ring hom induced from the two factors. -/
def lift : AinfOrder p K →+* R := (liftAux f g).1

@[simp] theorem lift_left (x) : lift f g (algebraMap (AinfC p) _ x) = f x :=
  (liftAux f g).2.1 x

@[simp] theorem lift_right (x) : lift f g (algebraMap (𝓞 K) _ x) = g x :=
  (liftAux f g).2.2 x

end lift

theorem hom_ext {F G : AinfOrder p K →+* R}
    (ha : ∀ x, F (algebraMap (AinfC p) _ x) = G (algebraMap (AinfC p) _ x))
    (hb : ∀ x, F (algebraMap (𝓞 K) _ x) = G (algebraMap (𝓞 K) _ x)) : F = G :=
  congrArg AlgHom.toRingHom <|
    show F.toIntAlgHom = G.toIntAlgHom from
      Algebra.IsPushout.algHom_ext (S := AinfC p) (R' := 𝓞 K) _
        (AlgHom.ext hb) (AlgHom.ext ha)

section map

variable (p) {L : Type} [Field L]

/-- The algebra map induced by an embedding of number fields. -/
def map (σ : K →+* L) : AinfOrder p K →ₐ[AinfC p] AinfOrder p L where
  toRingHom := lift (algebraMap _ _) ((algebraMap _ _).comp (RingOfIntegers.mapRingHom σ))
  commutes' x := lift_left _ _ x

@[simp] theorem map_right (σ : K →+* L) (x) :
    map p σ (algebraMap (𝓞 K) _ x) =
      algebraMap (𝓞 L) _ (RingOfIntegers.mapRingHom σ x) := by
  change lift _ _ _ = _
  rw [lift_right]
  rfl
end map

section phi

variable (p K)

def phiHom (j : ℤ) : AinfOrder p K →+* AinfOrder p K :=
  lift ((algebraMap _ _).comp (boxPhi p j).toRingHom) (algebraMap _ _)

theorem phiHom_zero : phiHom p K 0 = RingHom.id _ := by
  apply hom_ext
  · intro x
    rw [phiHom, lift_left, boxPhi_zero]
    rfl
  · exact fun x ↦ lift_right _ _ x

theorem phiHom_add (j k) :
    phiHom p K (j+k) = (phiHom p K j).comp (phiHom p K k) := by
  unfold phiHom
  apply hom_ext
  · intro x
    simp only [lift_left, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe, boxPhi_add_apply]
  · intro x
    rw [RingHom.comp_apply, lift_right, lift_right, lift_right]

/-- Frobenius on the first factor only. -/
def phi (j : ℤ) : AinfOrder p K ≃+* AinfOrder p K :=
  RingEquiv.ofRingHom (phiHom p K j) (phiHom p K (-j))
    (by rw [← phiHom_add, add_neg_cancel, phiHom_zero])
    (by rw [← phiHom_add, neg_add_cancel, phiHom_zero])

@[simp]
theorem phi_left (j : ℤ) (x) :
    phi p K j (algebraMap (AinfC p) _ x) = algebraMap _ _ (boxPhi p j x) := by
  change lift _ _ _ = _
  rw [lift_left]
  rfl

@[simp]
theorem phi_right (j : ℤ) (x) :
    phi p K j (algebraMap (𝓞 K) _ x) = algebraMap _ _ x := by
  change lift _ _ _ = _
  rw [lift_right]

@[simp] theorem phi_zero : phi p K 0 = RingEquiv.refl _ := by
  have h := DFunLike.congr_fun (phiHom_zero p K)
  exact RingEquiv.ext h

theorem phi_add (j k) : phi p K (j+k) = phi p K j * phi p K k := by
  have h := DFunLike.congr_fun (phiHom_add p K j k)
  exact RingEquiv.ext h

theorem phi_neg (j) : phi p K (-j) = (phi p K j).symm :=
  RingEquiv.ext fun _ ↦ rfl

end phi

end AinfOrder
end OAI.ArithmeticGeometry.Langlands
