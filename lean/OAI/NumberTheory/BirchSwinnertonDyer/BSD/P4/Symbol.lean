module
public import OAI.NumberTheory.BirchSwinnertonDyer.Ops

/-!
# Symbol vectors

To unify geometric symbols with elementary loop corrections, use a
space of simultaneous archimedean vectors and finite-prime cochains.
No primary or arithmetic hypotheses on the coefficient system here.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open CategoryTheory Common
open scoped _root_.Matrix
namespace Coeff

variable (V : Coeff)

/-- Rationalized Galois action in the given lattice basis. -/
def actQ (ℓ : Nat.Primes) : GalAbs ℚ →* Matrix V.ι V.ι ℚ_[ℓ] :=
  (V.matRep ℓ).rational.act

lemma actQ_apply (ℓ : Nat.Primes) (g : GalAbs ℚ) :
    V.actQ ℓ g = (V.act ℓ g).map (algebraMap _ _) := rfl


lemma actQ_conj (ℓ : Nat.Primes) : V.actQ ℓ qbarConj = V.conj.castInt _ := by
  rw [actQ_apply, act_conj]; ext; simp

lemma continuous_actQ (ℓ : Nat.Primes) : Continuous (V.actQ ℓ) :=
  (V.matRep ℓ).rational.continuous_act

lemma Hom.actQ {V W : Coeff} (f : V ⟶ W) (ℓ : Nat.Primes) (g : GalAbs ℚ) :
    W.actQ ℓ g * f.matrix.castInt _ = f.matrix.castInt _ * V.actQ ℓ g :=
  (f.isEquivariant.matRep ℓ).rational g

end Coeff

/-- An archimedean vector and finite cochains on a coefficient system,
not subject to any conditions yet. -/
@[ext] structure Symbol (V : Coeff) where
  arch : V.ι → ℂ
  z (ℓ : Nat.Primes) : GalAbs ℚ → V.ι → ℚ_[ℓ]

namespace Symbol

def equiv (V : Coeff) : Symbol V ≃
    ((V.ι → ℂ) × ∀ ℓ : Nat.Primes, GalAbs ℚ → V.ι → ℚ_[ℓ]) where
  toFun s := (s.arch, s.z)
  invFun x := ⟨x.1, x.2⟩

variable {V : Coeff}

instance : AddCommGroup (Symbol V) := (equiv V).addCommGroup

instance : Module ℚ (Symbol V) := (equiv V).addEquiv.module ℚ

variable (s t : Symbol V)

@[simp] lemma arch_zero : (0 : Symbol V).arch = 0 := rfl
@[simp] lemma z_zero : (0 : Symbol V).z = 0 := rfl
@[simp] lemma arch_add : (s+t).arch = s.arch + t.arch := rfl
@[simp] lemma z_add : (s+t).z = s.z + t.z := rfl
@[simp] lemma arch_neg : (-s).arch = -s.arch := rfl
@[simp] lemma z_neg : (-s).z = -s.z := rfl
@[simp] lemma arch_sub : (s-t).arch = s.arch - t.arch := rfl
@[simp] lemma z_sub : (s-t).z = s.z - t.z := rfl
@[simp] lemma arch_smul (c : ℚ) : (c • s).arch = c • s.arch := rfl
@[simp] lemma z_smul (c : ℚ) : (c • s).z = c • s.z := rfl

def archLinear (V : Coeff) : Symbol V →ₗ[ℚ] V.ι → ℂ where
  toFun := arch
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def zLinear (V : Coeff) (ℓ : Nat.Primes) (g : GalAbs ℚ) :
    Symbol V →ₗ[ℚ] V.ι → ℚ_[ℓ] where
  toFun x := x.z ℓ g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Loop vector and coboundary. -/
def loop (V : Coeff) (w : V.ι → ℚ) : Symbol V where
  arch i := w i
  z ℓ g := V.actQ ℓ g *ᵥ (fun i => (w i : ℚ_[ℓ])) - fun i => (w i : ℚ_[ℓ])

lemma arch_loop (V : Coeff) (w : V.ι → ℚ) :
    (loop V w).arch = fun i => (w i : ℂ) := rfl
lemma z_loop (V : Coeff) (w : V.ι → ℚ) (ℓ : Nat.Primes) (g : GalAbs ℚ) :
    (loop V w).z ℓ g = V.actQ ℓ g *ᵥ (fun i => (w i : ℚ_[ℓ])) - fun i => (w i : ℚ_[ℓ]) := rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Symbol
