module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.RealDensity
import Mathlib.LinearAlgebra.Lagrange

/-!
# Galois-symmetric parameters on a finite orbit
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set Filter Topology

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Operand

abbrev Index (b : ℂ) := ↥(range (fun σ : GalC => σ b))

variable {b : ℂ}

def main (b : ℂ) : Index b := ⟨b,.refl ℂ,rfl⟩

def perm (σ : GalC) : Equiv.Perm (Index b) where
  toFun i := ⟨σ i.val,by obtain ⟨_,τ,rfl⟩ := i; exact ⟨τ.trans σ,rfl⟩⟩
  invFun i := ⟨σ.symm i.val,by obtain ⟨_,τ,rfl⟩ := i; exact ⟨τ.trans σ.symm,rfl⟩⟩
  left_inv i := Subtype.ext (σ.symm_apply_apply _)
  right_inv i := Subtype.ext (σ.apply_symm_apply _)

lemma perm_invol (i : Index b) : perm cc (perm cc i) = i :=
  Subtype.ext (star_star i.val)

def rationals (b : ℂ) : AddSubgroup (Index b → ℂ) where
  carrier := {f | ∀ σ : GalC, ∀ i, σ (f i) = f (perm σ i)}
  zero_mem' := fun _ _ => map_zero _
  add_mem' h g σ i := by rw [Pi.add_apply,map_add,h σ,g σ]; rfl
  neg_mem' h σ i := by rw [Pi.neg_apply,map_neg,h σ]; rfl

variable [Fintype (Index b)]

lemma span (f : Index b → ℂ) :
    f ∈ Submodule.span ℂ (SetLike.coe (rationals b)) := by
  classical
  let p := Lagrange.interpolate Finset.univ Subtype.val f
  have e : (fun i : Index b => p.eval i.val) = f := funext fun i =>
    Lagrange.eval_interpolate_at_node f Subtype.val_injective.injOn (Finset.mem_univ i)
  rw [← e]
  generalize p = q
  induction q using Polynomial.induction_on' with
  | add q r h k =>
    simp only [Polynomial.eval_add]
    exact Submodule.add_mem _ h k
  | monomial n a =>
    simp only [Polynomial.eval_monomial]
    have h : (fun i : Index b => i.val ^ n) ∈ rationals b :=
      fun σ i => map_pow σ _ _
    exact Submodule.smul_mem _ a (Submodule.subset_span h)

lemma approx (f : Index b → ℂ) (h : ∀ i, cc (f i) = f (perm cc i)) :
    f ∈ closure (SetLike.coe (rationals b)) := by
  let c : (Index b → ℂ) →ₗ⋆[ℂ] (Index b → ℂ) :=
    { toFun := fun x i => cc (x (perm cc i))
      map_add' := fun _ _ => funext fun _ => map_add cc _ _
      map_smul' := fun _ _ => funext fun _ => map_mul cc _ _ }
  refine RealApproximation.approx c _ ?_ ?_ ?_ (span f)
  · intro t x hx σ i
    rw [← RealApproximation.complex_smul,Complex.ofReal_ratCast,Pi.smul_apply,Pi.smul_apply,
      smul_eq_mul,map_mul,map_ratCast,hx σ]
    rfl
  · exact fun x hx => funext fun i => (hx cc _).trans (congrArg x (perm_invol _))
  · exact funext fun i => (h _).trans (congrArg f (perm_invol _))

lemma approx_mul_cc (f : Index b → ℂˣ) :
    f * (fun i => twist cc (f (perm cc i))) ∈
      closure {g : Index b → ℂˣ | ∀ σ i, twist σ (g i) = g (perm σ i)} := by
  have o : IsOpenEmbedding (Pi.map fun _ : Index b => (Units.val : ℂˣ → ℂ)) :=
    .piMap fun _ => Units.isOpenEmbedding_val
  refine closure_mono ?_ (o.isOpenMap.preimage_closure_subset_closure_preimage
    (s := SetLike.coe (rationals b)) ?_)
  · exact fun _ h σ i => Units.ext (h σ i)
  · apply approx
    intro i
    change cc ((f i).val * cc (f (perm cc i)).val) =
      (f (perm cc i)).val * cc (f (perm cc (perm cc i))).val
    have e (x : ℂ) : cc (cc x) = x := star_star _
    rw [perm_invol,map_mul,e,mul_comm]
