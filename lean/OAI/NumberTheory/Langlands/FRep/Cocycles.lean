module

public import OAI.NumberTheory.Langlands.FRep.Defs
public import Mathlib.Topology.Algebra.Ring.Basic

/-!
# First cohomology

Continuous crossed cocycles and their classes. Continuity is tested on all linear
functionals (finite-dimensional vector spaces); as with `FRep.IsContinuous`, the
coefficient field need not be complete. We don't require continuity of the action as a
prerequisite for the definitions (we quotient by the **continuous** coboundaries).
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FRep

variable {k G : Type} [Field k] [Group G] [TopologicalSpace k] [TopologicalSpace G]
  [IsTopologicalRing k] (X : FRep k G)

def zAux : Submodule k (G → X) where
  carrier := {c | (∀ g h, c (g*h) = c g + X.ρ g (c h)) ∧
    ∀ f : X →ₗ[k] k, Continuous (fun g => f (c g))}
  zero_mem' := by simp [continuous_const]
  add_mem' := by
    rintro c d ⟨hc, hc'⟩ ⟨hd, hd'⟩
    exact ⟨fun g h => by simp [hc, hd]; abel,
      fun f => by simpa using! (hc' f).add (hd' f)⟩
  smul_mem' := by
    rintro a c ⟨hc, hc'⟩
    exact ⟨fun g h => by simp [hc, smul_add],
      fun f => by simpa using! continuous_const (y := a) |>.mul (hc' f)⟩

/-- Continuous crossed cocycles. -/
def Z1 : Type := X.zAux

namespace Z1
variable {X}
instance : AddCommGroup X.Z1 := inferInstanceAs (AddCommGroup X.zAux)
instance : Module k X.Z1 := inferInstanceAs (Module k X.zAux)
instance : CoeFun X.Z1 (fun _ => G → X) := ⟨Subtype.val⟩

/-- Constructor for cocycles. -/
def mk (c : G → X) (law : ∀ g h, c (g*h) = c g + X.ρ g (c h))
    (cts : ∀ f : X →ₗ[k] k, Continuous (fun g => f (c g))) : X.Z1 :=
  ⟨c, law, cts⟩

@[simp] lemma mk_apply (c : G → X) (h h') (g) : mk c h h' g = c g := rfl

variable (c d : X.Z1)

@[ext] lemma ext (h : ∀ g, c g = d g) : c = d := Subtype.ext (funext h)

lemma map_mul (g h : G) : c (g*h) = c g + X.ρ g (c h) := c.2.1 g h

lemma continuous (f : X →ₗ[k] k) : Continuous (fun g => f (c g)) := c.2.2 f

@[simp] lemma map_one : c 1 = 0 := by simpa using c.map_mul 1 1

lemma map_inv (g : G) : c g⁻¹ = -X.ρ g⁻¹ (c g) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← map_mul]
  simp

@[simp] lemma zero_apply (g) : (0 : X.Z1) g = 0 := rfl
@[simp] lemma add_apply (g) : (c + d) g = c g + d g := rfl
@[simp] lemma neg_apply (g) : (-c) g = -c g := rfl
@[simp] lemma sub_apply (g) : (c - d) g = c g - d g := rfl
@[simp] lemma smul_apply (a : k) (g) : (a • c) g = a • c g := rfl

/-- Evaluation at one group element. -/
def eval (g : G) : X.Z1 →ₗ[k] X where
  toFun c := c g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma eval_apply (g) : eval g c = c g := rfl

end Z1

/-- Continuous coboundaries. -/
def boundaries : Submodule k X.Z1 where
  carrier := {c | ∃ x, ∀ g, c g = X.ρ g x - x}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro c d ⟨x, hx⟩ ⟨y, hy⟩
    exact ⟨x + y, fun g => by simp [hx, hy]; abel⟩
  smul_mem' := by
    rintro a c ⟨x, hx⟩
    exact ⟨a • x, fun g => by simp [hx, smul_sub]⟩

/-- Continuous first cohomology. -/
def H1 : Type := X.Z1 ⧸ X.boundaries

instance : AddCommGroup X.H1 := inferInstanceAs (AddCommGroup (X.Z1 ⧸ X.boundaries))
instance : Module k X.H1 := inferInstanceAs (Module k (X.Z1 ⧸ X.boundaries))

/-- Take class of a cocycle. -/
def mkH1 : X.Z1 →ₗ[k] X.H1 := X.boundaries.mkQ

lemma mkH1_surjective : Function.Surjective X.mkH1 := X.boundaries.mkQ_surjective

variable {X}

lemma mkH1_eq_zero (c : X.Z1) :
    X.mkH1 c = 0 ↔ ∃ x, ∀ g, c g = X.ρ g x - x :=
  (Submodule.Quotient.mk_eq_zero _)

lemma mkH1_eq_mkH1 (c d : X.Z1) :
    X.mkH1 c = X.mkH1 d ↔ ∃ x, ∀ g, c g - d g = X.ρ g x - x := by
  rw [← sub_eq_zero, ← map_sub]
  exact mkH1_eq_zero (c - d)

namespace H1

@[elab_as_elim]
lemma inductionOn {motive : X.H1 → Prop} (c : X.H1)
    (mk : ∀ z, motive (X.mkH1 z)) : motive c := by
  obtain ⟨z, rfl⟩ := X.mkH1_surjective c
  exact mk z

variable {M : Type*} [AddCommGroup M] [Module k M]

def lift (f : X.Z1 →ₗ[k] M)
    (h : ∀ (c : X.Z1) (x : X), (∀ g, c g = X.ρ g x - x) → f c = 0) :
    X.H1 →ₗ[k] M :=
  X.boundaries.liftQ f (by rintro c ⟨x, hx⟩; exact h c x hx)

@[simp] lemma lift_mkH1 (f : X.Z1 →ₗ[k] M) (h) (c) :
    lift f h (X.mkH1 c) = f c := rfl

end H1

namespace Z1

/-- Extension `0 → X → c.extension → 1 → 0` corresponding to `c`. -/
@[instance_reducible]
def extension (c : X.Z1) : FRep k G := of (W := X × k) {
  toFun g :=
    { toFun := fun (x,r) => (X.ρ g x + r • c g, r)
      map_add' := by rintro ⟨x,r⟩ ⟨y,s⟩; simp [add_smul]; abel
      map_smul' := by rintro a ⟨x,r⟩; simp [mul_smul, smul_add] }
  map_one' := by ext <;> simp
  map_mul' := by
    intro g h
    apply LinearMap.ext
    intro z
    simp [map_mul, smul_add]
    abel
}

lemma extension_action (c : X.Z1) (g : G) (v : c.extension) :
    c.extension.ρ g v = ((X.ρ g v.1 + v.2 • c g, v.2) : X × k) := rfl

end Z1

end OAI.NumberTheory.Langlands.FRep
