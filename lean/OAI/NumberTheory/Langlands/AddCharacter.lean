module

public import Mathlib.Topology.Algebra.PontryaginDual
public import Mathlib.Algebra.Group.AddChar

/-!
# Continuous additive characters

`AddCharacter G` is a thin wrapper around `PontryaginDual (Multiplicative G)`.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

noncomputable section

open Multiplicative

/-- Continuous additive characters (not required to be nontrivial). -/
def AddCharacter (G : Type*) [AddMonoid G] [TopologicalSpace G] :=
  PontryaginDual (Multiplicative G)
deriving CommGroup, TopologicalSpace, IsTopologicalGroup, T2Space

namespace AddCharacter

variable {G H : Type*} [AddMonoid G] [TopologicalSpace G] [AddMonoid H] [TopologicalSpace H]

/-- View as a character on the multiplicative group. -/
def toDual (ψ : AddCharacter G) : PontryaginDual (Multiplicative G) := ψ

instance : FunLike (AddCharacter G) G Circle where
  coe ψ x := ψ.toDual (ofAdd x)
  coe_injective := by
    intro ψ φ h
    exact PontryaginDual.ext (fun x => congrFun h x.toAdd)

@[simp] theorem toDual_apply (ψ : AddCharacter G) (x : Multiplicative G) :
    ψ.toDual x = ψ x.toAdd := rfl

instance : ContinuousMapClass (AddCharacter G) G Circle where
  map_continuous ψ := map_continuous ψ.toDual

@[fun_prop] theorem continuous (ψ : AddCharacter G) : Continuous ψ :=
  map_continuous _

@[ext] theorem ext {ψ φ : AddCharacter G} (h : ∀ x, ψ x = φ x) : ψ = φ :=
  DFunLike.ext _ _ h

/-- Build a continuous additive character from a function. -/
def mk (f : G → Circle) (h : ∀ x y, f (x + y) = f x * f y) (hc : Continuous f) :
    AddCharacter G where
  toFun x := f x.toAdd
  map_one' := by simpa using h 0 0
  map_mul' x y := h x.toAdd y.toAdd
  continuous_toFun := hc

@[simp] theorem mk_apply (f : G → Circle) (h : ∀ x y, f (x + y) = f x * f y) (hc : Continuous f)
    (x : G) : mk f h hc x = f x := rfl

@[simp] protected theorem map_zero (ψ : AddCharacter G) : ψ 0 = 1 :=
  map_one ψ.toDual

@[simp] protected theorem map_add (ψ : AddCharacter G) (x y : G) : ψ (x + y) = ψ x * ψ y :=
  map_mul ψ.toDual (ofAdd x) (ofAdd y)

@[simp] protected theorem map_nsmul (ψ : AddCharacter G) (x : G) (n : ℕ) : ψ (n • x) = ψ x ^ n :=
  map_pow ψ.toDual (ofAdd x) n

@[simp] theorem one_apply (x : G) : (1 : AddCharacter G) x = 1 := rfl
@[simp] theorem mul_apply (ψ φ : AddCharacter G) (x : G) : (ψ * φ) x = ψ x * φ x := rfl
@[simp] theorem inv_apply (ψ : AddCharacter G) (x : G) : ψ⁻¹ x = (ψ x)⁻¹ := rfl
@[simp] theorem div_apply (ψ φ : AddCharacter G) (x : G) : (ψ / φ) x = ψ x / φ x := rfl

section Group

variable {A : Type*} [AddGroup A] [TopologicalSpace A] (ψ : AddCharacter A)

@[simp] protected theorem map_neg (x : A) : ψ (-x) = (ψ x)⁻¹ :=
  map_inv ψ.toDual (ofAdd x)

@[simp] protected theorem map_sub (x y : A) : ψ (x - y) = ψ x / ψ y :=
  map_div ψ.toDual (ofAdd x) (ofAdd y)

@[simp] protected theorem map_zsmul (x : A) (n : ℤ) : ψ (n • x) = ψ x ^ n :=
  map_zpow ψ.toDual (ofAdd x) n

end Group

/-- Pull back an additive character. -/
def comp (ψ : AddCharacter G) (f : H →ₜ+ G) : AddCharacter H :=
  mk (ψ ∘ f) (by simp) (ψ.continuous.comp f.continuous)

@[simp] theorem comp_apply (ψ : AddCharacter G) (f : H →ₜ+ G) (x : H) :
    ψ.comp f x = ψ (f x) := rfl

/-- Forget continuity. -/
def toAddChar (ψ : AddCharacter G) : AddChar G Circle where
  toFun := ψ
  map_zero_eq_one' := ψ.map_zero
  map_add_eq_mul' := ψ.map_add

@[simp] theorem toAddChar_apply (ψ : AddCharacter G) (x : G) : ψ.toAddChar x = ψ x := rfl

instance : ContinuousEvalConst (AddCharacter G) G Circle :=
  (inferInstance : ContinuousEvalConst (Multiplicative G →ₜ* Circle) (Multiplicative G) Circle)

instance [LocallyCompactSpace G] : ContinuousEval (AddCharacter G) G Circle :=
  (inferInstance : ContinuousEval (Multiplicative G →ₜ* Circle) (Multiplicative G) Circle)

theorem continuous_of_uncurry {X : Type*} [TopologicalSpace X] {f : X → AddCharacter G}
    (h : Continuous (fun p : X × G => f p.1 p.2)) : Continuous f :=
  ContinuousMonoidHom.continuous_of_continuous_uncurry
    (show X → Multiplicative G →ₜ* Circle from f) h

section Scale

variable {R : Type*} [Ring R] [TopologicalSpace R] [IsTopologicalRing R]

/-- Scale by left-multiplication in the argument. -/
def scale (ψ : AddCharacter R) (a : R) : AddCharacter R :=
  mk (fun x => ψ (a * x)) (by simp [mul_add]) (by fun_prop)

@[simp] theorem scale_apply (ψ : AddCharacter R) (a x : R) : ψ.scale a x = ψ (a * x) := rfl

@[simp] theorem scale_zero (ψ : AddCharacter R) : ψ.scale 0 = 1 :=
  ext fun _ => by simp

@[simp] theorem scale_one (ψ : AddCharacter R) : ψ.scale 1 = ψ :=
  ext fun _ => by simp

theorem scale_add (ψ : AddCharacter R) (a b : R) : ψ.scale (a + b) = ψ.scale a * ψ.scale b :=
  ext fun _ => by simp [add_mul]

@[simp] theorem scale_scale (ψ : AddCharacter R) (a b : R) :
    (ψ.scale a).scale b = ψ.scale (a * b) :=
  ext fun _ => by simp [mul_assoc]

theorem scale_neg (ψ : AddCharacter R) (a : R) : ψ.scale (-a) = (ψ.scale a)⁻¹ :=
  ext fun _ => by simp

theorem one_scale (a : R) : (1 : AddCharacter R).scale a = 1 :=
  ext fun _ => rfl

@[fun_prop] theorem continuous_scale (ψ : AddCharacter R) : Continuous ψ.scale :=
  continuous_of_uncurry (by simp only [scale_apply]; fun_prop)

@[simp] theorem scale_unit_eq_one {ψ : AddCharacter R} (a : Rˣ) :
    ψ.scale a = 1 ↔ ψ = 1 :=
  ⟨fun h => by
    have := congrArg (fun φ : AddCharacter R => φ.scale (↑a⁻¹)) h
    simpa [one_scale] using this, fun h => h ▸ one_scale _⟩

end Scale

@[simp] protected theorem map_sum {A : Type*} [AddCommMonoid A] [TopologicalSpace A]
    (ψ : AddCharacter A) {ι : Type*} (s : Finset ι) (f : ι → A) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert _ _ hi ih => simp [hi, ih]

end AddCharacter
end
end OAI.NumberTheory.Langlands
