module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Term
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Coordinate.CoordinateBasic
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Equivariants on the scheme fiber

Equivariance is tested on complex points of the *group*. It is an
identity in the fiber ring itself (not its reduction).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic
open LatticeModifications Step

variable {n : ℕ} {E : Type} (O : Coordinate n E) (θ : Equiv.Perm E) (s : D n E ℂ)
  {A B C A' B' : Word n E}

namespace Coordinate

/-- Argument change by twisted conjugation. -/
def move (g : D n E ℂ) : O.Fiber θ s →ₐ[ℂ] O.Fiber θ s :=
  Ideal.Quotient.liftₐ (O.ideal θ s)
    ((O.specialize θ s).comp (changeArg O θ g⁻¹)) (by
      change O.ideal θ s ≤ RingHom.ker ((O.specialize θ s).comp (changeArg O θ g⁻¹))
      apply Ideal.span_le.mpr
      rintro _ ⟨a, ha, rfl⟩
      change O.specialize θ s (changeArg O θ g⁻¹ _) = 0
      rw [map_sub, invariant_fixed O _ _ ha, AlgHom.commutes, map_sub, AlgHom.commutes,
        O.specialize_eq θ s ha, sub_self])

lemma move_specialize (g : D n E ℂ) (a : O) :
    O.move θ s g (O.specialize θ s a) = O.specialize θ s (changeArg O θ g⁻¹ a) := rfl

lemma move_point (g : D n E ℂ) :
    mapD (O.move θ s g).toRingHom (O.point θ s) =
      twist θ (mapD (algebraMap ℂ _) g) (O.point θ s) := by
  have e : (O.move θ s g).comp (O.specialize θ s) = O.eval
      (twist θ (mapD (algebraMap ℂ _) g) (O.point θ s)) := by
    ext a
    rw [AlgHom.comp_apply, move_specialize]
    have p := eval_changeArg O θ g⁻¹ (O.point θ s) a
    rwa [point, O.unique, inv_inv] at p
  rw [← O.eval_x (twist θ _ _), ← e]; rfl

end Coordinate

/-- Equivariance over the fiber for regular matrix-valued functions. -/
def Equivariant (f : Mat A B (O.Fiber θ s)) : Prop :=
  ∀ g : D n E ℂ, f.map (O.move θ s g) * extend _ (rho A g) =
    extend _ (rho B g) * f

lemma equivariantVec_iff (f : Vec A (O.Fiber θ s)) :
    Equivariant O θ s f ↔ ∀ g, f.map (O.move θ s g) = extend _ (rho A g) * f := by
  simp only [Equivariant, rho_nil, extend_one, Matrix.mul_one]

lemma equivariant_zero : Equivariant O θ s (0 : Mat A B _) :=
  fun g => by rw [Matrix.map_zero _ (map_zero _), Matrix.zero_mul, Matrix.mul_zero]

section Closure

variable {O θ s}

lemma Equivariant.add {f h : Mat A B _}
    (hf : Equivariant O θ s f) (hh : Equivariant O θ s h) :
    Equivariant O θ s (f + h) :=
  fun g => by
    rw [Matrix.map_add, Matrix.add_mul, Matrix.mul_add, hf g, hh g]
    exact map_add _

lemma Equivariant.smul {f : Mat A B _}
    (hf : Equivariant O θ s f) (c : ℂ) :
    Equivariant O θ s (c • f) := fun g => by
  have e : (c • f).map (O.move θ s g) = c • f.map (O.move θ s g) :=
    Matrix.ext fun i j => map_smul (O.move θ s g) c (f i j)
  rw [e, Matrix.smul_mul, Matrix.mul_smul, hf g]

lemma Equivariant.mul {f : Mat B C _} {h : Mat A B _}
    (hf : Equivariant O θ s f) (hh : Equivariant O θ s h) :
    Equivariant O θ s (f * h) := fun g => by
  rw [Matrix.map_mul, Matrix.mul_assoc, hh g, ← Matrix.mul_assoc, hf g, Matrix.mul_assoc]

lemma extend_tensor (R : Type) [CommRing R] [Algebra ℂ R] (f : Mat A B ℂ) (h : Mat A' B' ℂ) :
    extend R (tensor f h) = tensor (extend R f) (extend R h) :=
  map_tensor ..

lemma Equivariant.tensor {f : Mat A B _} {h : Mat A' B' _}
    (hf : Equivariant O θ s f) (hh : Equivariant O θ s h) :
    Equivariant O θ s (tensor f h) := fun g => by
  rw [map_tensor, rho_append, rho_append, extend_tensor, extend_tensor, tensor_mul, tensor_mul,
    hf g, hh g]

end Closure

lemma Intertwines.equivariant {f : Mat A B ℂ} (hf : Intertwines f) :
    Equivariant O θ s (Cyclic.extend _ f) := fun g => by
  rw [map_extend, ← extend_mul, ← extend_mul, hf g]

lemma extend_rho (R : Type) [CommRing R] [Algebra ℂ R] (g : D n E ℂ) :
    extend R (rho A g) = rho A (mapD (algebraMap ℂ R) g) :=
  map_rho ..

lemma equivariant_turn :
    Equivariant O θ s (turn θ A B (O.point θ s)) := fun g => by
  rw [map_turn, extend_rho, extend_rho]
  erw [O.move_point]; exact turn_twist ..

lemma equivariant_arrow :
    Equivariant O θ s (arrow θ A (O.point θ s)) := fun g => by
  rw [map_arrow, extend_rho, extend_rho]
  erw [O.move_point]; exact arrow_twist ..

def equivariants (A : Word n E) : Submodule ℂ (Vec A (O.Fiber θ s)) where
  carrier := {f | Equivariant O θ s f}
  zero_mem' := equivariant_zero O θ s
  add_mem' := Equivariant.add
  smul_mem' c _ hf := Equivariant.smul hf c

/-- Centralizer-invariant vectors. -/
def fixedSpace (θ : Equiv.Perm E) (s : D n E ℂ) (A : Word n E) :
    Submodule ℂ (Vec A ℂ) where
  carrier := {f | ∀ g, twist θ g s = s → rho A g * f = f}
  zero_mem' _ _ := Matrix.mul_zero _
  add_mem' hf hh g hg := by rw [Matrix.mul_add, hf g hg, hh g hg]
  smul_mem' c _ hf g hg := by rw [Matrix.mul_smul, hf g hg]

/-- Another representative of the fiber. -/
def SameFiber (z : D n E ℂ) : Prop :=
  ∀ a, O.Invariant θ a → O.eval z a = O.eval s a

variable {O θ s} {z : D n E ℂ}
namespace SameFiber
variable (h : SameFiber O θ s z)

lemma refl : SameFiber O θ s s := fun _ _ => rfl

/-- Evaluation at z. -/
def value (h : SameFiber O θ s z) : O.Fiber θ s →ₐ[ℂ] ℂ :=
  Ideal.Quotient.liftₐ _ (O.eval z) (by
    change O.ideal θ s ≤ RingHom.ker (O.eval z)
    apply Ideal.span_le.mpr
    rintro _ ⟨a,ha,rfl⟩
    change O.eval z _ = 0
    rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply, h _ ha, sub_self])

lemma value_move {g} (hg : twist θ g z = z) (a : O.Fiber θ s) :
    h.value (O.move θ s g a) = h.value a := by
  obtain ⟨b, rfl⟩ : ∃ b, O.specialize θ s b = a := Ideal.Quotient.mk_surjective _
  have e : mapD (algebraMap ℂ ℂ) g = g := rfl
  change O.eval z (changeArg O θ g⁻¹ b) = O.eval z b
  rw [eval_changeArg,inv_inv,e,hg]

end SameFiber

section
variable (p : SameFiber O θ s z)

lemma Equivariant.value_fixed
    {f : Vec A _} (hf : Equivariant O θ s f) :
    f.map p.value ∈ fixedSpace θ z A := by
  intro g hg
  have h := (equivariantVec_iff ..).mp hf g
  rw [← extend_self (rho A g), ← map_extend p.value, ← Matrix.map_mul, ← h]
  exact Matrix.ext fun i j => p.value_move hg _

/-- Testing functions on the scheme fiber by restriction to the orbit suffices.
In particular, this is the criterion to read “the scheme fiber is
the closed orbit” for semisimple z. -/
def OrbitSeparates (O : Coordinate n E) (θ : Equiv.Perm E) (s z : D n E ℂ) : Prop :=
  ∀ a : O, (∀ g, O.eval (twist θ g z) a = 0) → a ∈ O.ideal θ s

lemma OrbitSeparates.test {p : SameFiber O θ s z} (h : OrbitSeparates O θ s z)
    (a : O.Fiber θ s) (ha : ∀ g, p.value (O.move θ s g a) = 0) : a = 0 := by
  obtain ⟨b,rfl⟩ : ∃ b, O.specialize θ s b = a := Ideal.Quotient.mk_surjective _
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  refine h _ (fun g => ?_)
  have e : mapD (algebraMap ℂ ℂ) g = g := rfl
  specialize ha g
  change O.eval z (changeArg O θ g⁻¹ b) = 0 at ha
  rwa [eval_changeArg,inv_inv,e] at ha

lemma OrbitSeparates.zero_of_value {p : SameFiber O θ s z}
    (h : OrbitSeparates O θ s z) {f : Vec A _} (hf : Equivariant O θ s f)
    (d : f.map p.value = 0) : f = 0 :=
  Matrix.ext fun i j => h.test (p := p) _ (fun g => by
    have e : (f.map (O.move θ s g)).map p.value = 0 := by
      rw [(equivariantVec_iff ..).mp hf, Matrix.map_mul, d, Matrix.mul_zero]
    exact Matrix.ext_iff.mpr e i j)

def specializeVector (A) : equivariants O θ s A →ₗ[ℂ] fixedSpace θ z A where
  toFun f := ⟨f.val.map p.value, Equivariant.value_fixed p f.prop⟩
  map_add' f g := Subtype.ext <| Matrix.ext fun i j => map_add p.value (f.val i j) (g.val i j)
  map_smul' c f := Subtype.ext <| Matrix.ext fun i j => map_smul p.value c (f.val i j)

end

universe u
namespace States
variable {S : Cycles.{u} n E θ} {Φ : S.space []} (t : States S Φ (O.point θ s))

/-- Restriction to equivariant functions. -/
def onInv (A) : equivariants O θ s A →ₗ[ℂ] S.space A :=
  (t.T A).comp (equivariants O θ s A).subtype

variable (p : SameFiber O θ s z)

/-- The postulated surjection, isomorphism in the orbit case. -/
def ReadsOrbit : Prop :=
  ∀ A, ∃ f : LinearMap.range (t.onInv A) →ₗ[ℂ] fixedSpace θ z A,
    Function.Surjective f ∧
    (∀ v, f ((t.onInv A).rangeRestrict v) = specializeVector p A v) ∧
    (OrbitSeparates O θ s z → Function.Injective f)

lemma readsOrbit_of
    (surj : ∀ A, Function.Surjective (specializeVector p A))
    (ker : ∀ A (u : Vec A _), Equivariant O θ s u →
      t.T A u = 0 → u.map p.value = 0) : t.ReadsOrbit p := by
  intro A
  let L := t.onInv A
  let π := specializeVector p A
  have h : LinearMap.ker L ≤ LinearMap.ker π :=
    fun u hu => Subtype.ext (ker A u.val u.prop hu)
  let f := ((LinearMap.ker L).liftQ π h).comp L.quotKerEquivRange.symm.toLinearMap
  have hf (u) : f (L.rangeRestrict u) = π u := by
    have e : L.quotKerEquivRange.symm (L.rangeRestrict u) = (LinearMap.ker L).mkQ u :=
      L.quotKerEquivRange_symm_apply_image u _
    unfold f
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, e]
    rfl
  refine ⟨f, fun y => ?_, hf, fun sep => ?_⟩
  · obtain ⟨u, rfl⟩ := surj A y
    exact ⟨_, hf u⟩
  · rw [injective_iff_map_eq_zero]
    intro v
    obtain ⟨u, rfl⟩ := L.surjective_rangeRestrict v
    rw [hf]
    intro z
    have hu : u = 0 := Subtype.ext
      (sep.zero_of_value (p := p) u.prop (congrArg Subtype.val z))
    rw [hu, map_zero]

end States

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic
