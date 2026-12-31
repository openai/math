module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Film.Params
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Film.Frame.Width
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The coefficient extension

Adjoin the integers of the number field by tensoring. We work entirely through the
two ring maps and additive coordinates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
namespace Glass

open Film
open scoped TensorProduct

variable (W : Type*) [CommRing W] (O : Type) [CommRing O]

/-- Coefficient extension (opaque type synonym). -/
@[no_expose] def Cup := W ⊗[ℤ] O

@[no_expose] instance : CommRing (Cup W O) := (inferInstance : CommRing (W ⊗[ℤ] O))

variable {W O}

@[no_expose] def sap (O : Type) [CommRing O] : W →+* Cup W O :=
  Algebra.TensorProduct.includeLeftRingHom

@[no_expose] def oil (W : Type*) [CommRing W] : O →+* Cup W O :=
  Algebra.TensorProduct.includeRight.toRingHom

private lemma pure_eq (w : W) (a : O) :
    sap O w * oil W a = (show Cup W O from w ⊗ₜ[ℤ] a) := by
  change (w ⊗ₜ[ℤ] (1 : O)) * ((1 : W) ⊗ₜ[ℤ] a) = _
  simp

namespace Cup

@[elab_as_elim]
lemma induction {motive : Cup W O → Prop} (x : Cup W O)
    (pair : ∀ w a, motive (sap O w * oil W a))
    (add : ∀ x y, motive x → motive y → motive (x+y)) : motive x :=
  TensorProduct.inductionOn x
    (fun w a => Eq.mp (congrArg motive (pure_eq w a)) (pair w a)) add

variable {R : Type*} [CommRing R]

@[no_expose] def lift (f : W →+* R) (g : O →+* R) : Cup W O →+* R :=
  (Algebra.TensorProduct.lift f.toIntAlgHom g.toIntAlgHom (fun _ _ => mul_comm ..)).toRingHom

@[simp] lemma lift_sap (f : W →+* R) (g : O →+* R) (w : W) :
    lift f g (sap O w) = f w := by
  change f w * g 1 = _; simp

@[simp] lemma lift_oil (f : W →+* R) (g : O →+* R) (a : O) :
    lift f g (oil W a) = g a := by
  change f 1 * g a = _; simp

def map (O : Type) [CommRing O] (f : W →+* R) : Cup W O →+* Cup R O :=
  lift ((sap O).comp f) (oil R)

@[simp] lemma map_sap (f : W →+* R) (w : W) : map O f (sap O w) = sap O (f w) := by simp [map]
@[simp] lemma map_oil (f : W →+* R) (a : O) : map O f (oil W a) = oil R a := by simp [map]

lemma map_surjective {f : W →+* R} (h : Function.Surjective f) :
    Function.Surjective (map O f) := by
  intro y; induction y using induction with
  | pair r a => obtain ⟨w,rfl⟩ := h r; exact ⟨sap O w * oil W a, by simp⟩

  | add x y hx hy =>
    obtain ⟨u,rfl⟩ := hx
    obtain ⟨v,rfl⟩ := hy
    exact ⟨_, map_add _ _ _⟩

@[no_expose] def push (O : Type) [CommRing O] (f : W →+ R) : Cup W O →+ Cup R O :=
  (TensorProduct.map f.toIntLinearMap LinearMap.id).toAddMonoidHom

lemma push_pair (f : W →+ R) (w : W) (a : O) :
    push O f (sap O w * oil W a) = sap O (f w) * oil R a := by
  rw [pure_eq,pure_eq]; rfl

lemma push_oil_mul (f : W →+ R) (a : O) (x : Cup W O) :
    push O f (oil W a * x) = oil R a * push O f x := by
  induction x using induction with
  | pair w b =>
    rw [push_pair, mul_left_comm (oil W a), ← map_mul, push_pair, map_mul, mul_left_comm]
  | add x y hx hy => rw [mul_add, map_add, map_add, mul_add, hx, hy]

variable (b : Frame O)

/-- Additive coordinates. -/
@[no_expose] def part (i : b.Index) : Cup W O →+ W :=
  ((TensorProduct.rid ℤ W).toLinearMap.comp (TensorProduct.map LinearMap.id
    ((LinearMap.proj i).comp b.coord.toAddMonoidHom.toIntLinearMap))).toAddMonoidHom

lemma part_pair (w : W) (a : O) (i : b.Index) :
    part b i (sap O w * oil W a) = (b.coord a i) • w := by
  rw [pure_eq]; rfl


lemma unfold_eq (x : Cup W O) :
    x = ∑ i, sap O (part b i x) * oil W (b.unit i) := by
  induction x using induction with
  | pair w a =>
    simp_rw [part_pair, map_zsmul, smul_mul_assoc, ← mul_smul_comm, ← map_zsmul]
    conv_lhs => rw [← b.expansion a, map_sum]
    exact Finset.mul_sum _ (fun i => oil W (b.coord a i • b.unit i)) (sap O w)
  | add x y hx hy =>
    simp only [map_add, add_mul, Finset.sum_add_distrib, ← hx, ← hy]

lemma ext {x y : Cup W O} (h : ∀ i, part b i x = part b i y) : x = y := by
  rw [unfold_eq b x, unfold_eq b y]; simp_rw [h]

lemma part_sap_mul (w : W) (x : Cup W O) (i : b.Index) :
    part b i (sap O w * x) = w * part b i x := by
  induction x using induction with
  | pair v a => rw [part_pair, ← mul_assoc, ← map_mul, part_pair, mul_smul_comm]
  | add x y hx hy => rw [mul_add, map_add, map_add, mul_add, hx, hy]

lemma part_map (f : W →+* R) (x : Cup W O) (i : b.Index) :
    part b i (map O f x) = f (part b i x) := by
  induction x using induction with
  | pair => rw [map_mul,map_sap,map_oil,part_pair,part_pair,map_zsmul]
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]

lemma part_push (f : W →+ R) (x : Cup W O) (i : b.Index) :
    part b i (push O f x) = f (part b i x) := by
  induction x using induction with
  | pair => rw [push_pair,part_pair,part_pair,map_zsmul]
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]


include b in
lemma sap_regular {w : W} (h : IsLeftRegular w) : IsLeftRegular (sap O w) := by
  intro x y hxy
  refine ext b fun i => h ?_
  beta_reduce
  rw [← part_sap_mul, ← part_sap_mul]
  exact congrArg _ hxy

lemma dvd_iff (w : W) (x : Cup W O) :
    sap O w ∣ x ↔ ∀ i, w ∣ part b i x := by
  constructor
  · rintro ⟨y,rfl⟩ i
    rw [part_sap_mul]; exact dvd_mul_right ..
  · intro h
    rw [unfold_eq b x]
    exact Finset.dvd_sum (fun i _ => dvd_mul_of_dvd_left (map_dvd _ (h i)) _)

end Cup

end Glass

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
