module

public import Mathlib.RingTheory.WittVector.Truncated
public import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.Algebra.Ring.TransferInstance

/-!
# A wrapper around truncated Witt vectors

Mathlib's truncated Witt vectors are definitionally ordinary functions,
so truncated Witt vector operations and pointwise operations (and the
operations for different primes) coexist on defeq types. Our wrapper is a
structure, and the ring operations are kept opaque. We provide explicit
maps on coefficients, a quotient map from the infinite Witt vectors
and a ring equivalence back to Mathlib's type.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ABC.Witt

/-- Truncated Witt vectors of length `s`. -/
structure W (p s : ℕ) (R : Type*) where
  slot : Fin s → R

namespace W

variable {p s : ℕ} {R S : Type*}

@[ext] theorem ext {x y : W p s R} (h : ∀ j, x.slot j = y.slot j) : x = y := by
  cases x; cases y; exact congrArg mk (funext h)

/-- Equivalence with the slots. -/
def slotEquiv : W p s R ≃ (Fin s → R) :=
  ⟨slot, mk, fun _ => rfl, fun _ => rfl⟩

/-- Forgetful equivalence with Mathlib. -/
def mathEquiv : W p s R ≃ TruncatedWittVector p s R :=
  ⟨fun x => .mk p x.slot, fun x => mk fun j => x.coeff j, fun _ => rfl, fun _ => rfl⟩

variable [Fact p.Prime] [CommRing R] [CommRing S]

/-- Opaque implementation to avoid unfolding Witt operations. -/
opaque setup : { _c : CommRing (W p s R) //
    letI := _c
    (∀ x y : W p s R, mathEquiv (x + y) = mathEquiv x + mathEquiv y) ∧
    ∀ x y : W p s R, mathEquiv (x * y) = mathEquiv x * mathEquiv y } :=
  ⟨mathEquiv.commRing, fun _ _ => rfl, fun _ _ => rfl⟩

instance : CommRing (W p s R) := setup.val

/-- Ring equivalence with Mathlib. -/
def mathRingEquiv : W p s R ≃+* TruncatedWittVector p s R where
  toEquiv := mathEquiv
  map_add' := setup.property.1
  map_mul' := setup.property.2

/-- Quotient map from full Witt vectors. -/
def ofFull : WittVector p R →+* W p s R :=
  mathRingEquiv.symm.toRingHom.comp (WittVector.truncate s)

@[simp] theorem slot_ofFull (x : WittVector p R) (j : Fin s) :
    (ofFull x).slot j = x.coeff j := rfl

theorem ofFull_surjective : Function.Surjective (ofFull (p := p) (R := R) (s := s)) :=
  mathRingEquiv.symm.surjective.comp (WittVector.truncate_surjective _ _ _)


/-- A constructor for homomorphisms out of `W`. -/
def ofDesc (f : W p s R → S) (g : WittVector p R →+* S)
    (h : ∀ x, f (ofFull x) = g x) : W p s R →+* S where
  toFun := f
  map_one' := by rw [← map_one ofFull, h, map_one]
  map_zero' := by rw [← map_zero ofFull, h, map_zero]
  map_add' a b := by
    obtain ⟨x,rfl⟩ := ofFull_surjective a; obtain ⟨y,rfl⟩ := ofFull_surjective b
    rw [← map_add, h, map_add, h, h]
  map_mul' a b := by
    obtain ⟨x,rfl⟩ := ofFull_surjective a; obtain ⟨y,rfl⟩ := ofFull_surjective b
    rw [← map_mul, h, map_mul, h, h]

/-- Apply a ring map slot-wise. -/
def map {F : Type*} [FunLike F R S] [RingHomClass F R S] (f : F) :
    W p s R →+* W p s S :=
  ofDesc (fun x => mk fun j => f (x.slot j)) (ofFull.comp (WittVector.map (f : R →+* S)))
    (by intro x; ext j; simp)

/-- Base slot as a ring homomorphism. -/
def base [NeZero s] : W p s R →+* R :=
  ofDesc (fun x => x.slot 0) WittVector.constantCoeff (fun _ => rfl)


/-- Teichmüller lift. -/
def teich : R →*₀ W p s R := {
  ofFull.toMonoidHom.comp (WittVector.teichmuller p) with
  map_zero' := by simp }

/-- Truncate to shorter length. -/
def trunc {t : ℕ} (h : t ≤ s) : W p s R →+* W p t R :=
  ofDesc (fun x => mk fun j => x.slot (Fin.castLE h j)) ofFull (fun _ => rfl)

/-- Lower bound for the index of the first nonzero slot. -/
def Starts (n : ℕ) (x : W p s R) : Prop :=
  ∀ j : Fin s, j.val < n → x.slot j = 0

@[simp] theorem slot_zero (j : Fin s) : (0 : W p s R).slot j = 0 := by
  rw [← map_zero ofFull, slot_ofFull, WittVector.zero_coeff]

@[simp] theorem slot_map {F : Type*} [FunLike F R S] [RingHomClass F R S]
    (f : F) (x : W p s R) (j : Fin s) :
    (map f x).slot j = f (x.slot j) := rfl

theorem base_apply [NeZero s] (x : W p s R) : base x = x.slot 0 := rfl

@[simp] theorem slot_teich (r : R) (j : Fin s) :
    (teich (p := p) r).slot j = if j.val = 0 then r else 0 := by
  change (WittVector.teichmuller p r).coeff j.val = _
  cases j.val <;> simp

@[simp] theorem slot_trunc {t : ℕ} (h : t ≤ s) (x : W p s R) (j : Fin t) :
    (trunc h x).slot j = x.slot (Fin.castLE h j) := rfl

end W
end OAI.NumberTheory.ABC.Witt
