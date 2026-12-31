module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.Basic

/-!
# Variables of the regular action

On the ESU cylinder (or an open region), in canonical frame components.
Compare ADS `xlocal.1–2` (action and gauges).

* `Phase` groups the variables of the **raw** action:
  * the connection perturbation `a`, a Lie-algebra-valued 1-form,
  * its dual `b`, here encoded as a Lie-algebra-valued 2-form,
  * potential `c` and split field `F`.
* `State`: the normalized coordinates used for variations on spacetime L².
  Instead of a square-root elliptic normalization of the connection
  perturbation, we augment with its covariant gradient. Thus actual
  solutions have the graph form of `v_ph` in the paper.

Actual `a` and `b` take values in the stabilizer of the fixed unit
tractor, a subspace of the full conformal Lie algebra represented here.
On unrestricted inputs of the normalized action there will be projection
onto that subspace, and penalty terms for the excess variables and graph
constraint.

Also: explicit indices `Ix.Phase`, `Ix.State`, and flattening
equivalences. In particular complexified operators on states just
use arrays indexed by `Ix.State` for the fiber variables.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped FastInstances FastInstances.Normed

open CEFE

def Phase := Frm TAlg × Two TAlg × Frm LorAlg × Two LorAlg
cefe_inst Phase as Frm TAlg × Two TAlg × Frm LorAlg × Two LorAlg

namespace Phase
def a (z : Phase) := z.1
def b (z : Phase) := z.2.1
def c (z : Phase) := z.2.2.1
def F (z : Phase) := z.2.2.2
end Phase

def State := Phase × Frm (Frm TAlg)
cefe_inst State as Phase × Frm (Frm TAlg)

def State.vals (z : State) := z.1
def State.grad (z : State) := z.2

namespace Ix

def Lor := Fin 3 ⊕ Fin 3 deriving Fintype, DecidableEq
def Alg := Unit ⊕ Fin 4 ⊕ Fin 4 ⊕ Lor deriving Fintype, DecidableEq

abbrev one (I : Type) := Fin 4 × I
abbrev two (I : Type) := (Fin 3 × I) ⊕ (Fin 3 × I)

abbrev a := one Alg
abbrev b := two Alg
abbrev c := one Lor
abbrev F := two Lor

set_option synthInstance.maxSize 1024
def Phase := a ⊕ b ⊕ c ⊕ F deriving Fintype, DecidableEq
def State := Phase ⊕ one a deriving Fintype, DecidableEq

end Ix

/-! ## Flattening -/

namespace Pack

def scalar : ℝ ≃ₗ[ℝ] (Unit → ℝ) where
  toFun x _ := x
  invFun f := f ()
  left_inv _ := rfl
  right_inv _ := funext fun _ => rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def flat (n : ℕ) : V n ≃ₗ[ℝ] (Fin n → ℝ) :=
  LinearEquiv.refl _ _

variable {E F I J : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [Fintype I] [Fintype J]

def prod (e : E ≃ₗ[ℝ] (I → ℝ)) (f : F ≃ₗ[ℝ] (J → ℝ)) :
    (E × F) ≃ₗ[ℝ] ((I ⊕ J) → ℝ) where
  toFun z := Sum.elim (e z.1) (f z.2)
  invFun a := (e.symm (a ∘ Sum.inl), f.symm (a ∘ Sum.inr))
  left_inv z := Prod.ext (e.symm_apply_apply z.1) (f.symm_apply_apply z.2)
  right_inv a := by
    simp only [LinearEquiv.apply_symm_apply]
    funext i; cases i <;> rfl
  map_add' _ _ := by
    simp only [Prod.fst_add, Prod.snd_add, map_add]
    funext i; cases i <;> rfl
  map_smul' _ _ := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul]
    funext i; cases i <;> rfl

def pi (K : Type) [Fintype K] (e : E ≃ₗ[ℝ] (I → ℝ)) :
    (K → E) ≃ₗ[ℝ] ((K × I) → ℝ) where
  toFun z i := e (z i.1) i.2
  invFun a k := e.symm (fun i => a (k, i))
  left_inv z := funext fun k => e.symm_apply_apply (z k)
  right_inv a := by funext i; simp only [LinearEquiv.apply_symm_apply]
  map_add' _ _ := by funext i; simp only [Pi.add_apply, map_add]
  map_smul' _ _ := by funext i; simp only [Pi.smul_apply, map_smul, RingHom.id_apply]

def one (e : E ≃ₗ[ℝ] (I → ℝ)) : Frm E ≃ₗ[ℝ] (Ix.one I → ℝ) :=
  pi (Fin 4) e
def two (e : E ≃ₗ[ℝ] (I → ℝ)) : Two E ≃ₗ[ℝ] (Ix.two I → ℝ) :=
  prod (pi (Fin 3) e) (pi (Fin 3) e)

def lor : LorAlg ≃ₗ[ℝ] (Ix.Lor → ℝ) :=
  prod (flat 3) (flat 3)

def alg : TAlg ≃ₗ[ℝ] (Ix.Alg → ℝ) :=
  prod scalar (prod (flat 4) (prod (flat 4) lor))

def phase : Phase ≃ₗ[ℝ] (Ix.Phase → ℝ) :=
  prod (one alg) (prod (two alg) (prod (one lor) (two lor)))

def state : State ≃ₗ[ℝ] (Ix.State → ℝ) :=
  prod phase (one (one alg))

end Pack

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action
