module

public import OAI.GeometricTopology.RelativeProduct.Boundary

namespace OAI

@[expose] public section

/-!
Ambient isotopies and their associated cylinder homeomorphisms.
-/

namespace GeometricTopology
open Set Function Topology TopologicalSpace
open scoped unitInterval

set_option autoImplicit false
noncomputable section

variable {M : Type*} [TopologicalSpace M]

/-- Use time last; record both ways continuity. We don't require `AmbientIsotopy` to start at the identity
(this will be a separate condition). -/
structure AmbientIsotopy (M : Type*) [TopologicalSpace M] where
  move (t : I) : M ≃ₜ M
  continuous_forward : Continuous fun z : M × I => move z.2 z.1
  continuous_inverse : Continuous fun z : M × I => (move z.2).symm z.1

namespace AmbientIsotopy

variable (p : AmbientIsotopy M)

def reverse : AmbientIsotopy M where
  move t := p.move (unitInterval.symm t)
  continuous_forward := p.continuous_forward.comp
    (continuous_fst.prodMk (unitInterval.continuous_symm.comp continuous_snd))
  continuous_inverse := p.continuous_inverse.comp
    (continuous_fst.prodMk (unitInterval.continuous_symm.comp continuous_snd))

theorem reverse_move_zero : p.reverse.move 0 = p.move 1 := by rw [reverse]; simp

theorem reverse_move_one : p.reverse.move 1 = p.move 0 := by rw [reverse]; simp

def inverse : AmbientIsotopy M where
  move t := (p.move t).symm
  continuous_forward := p.continuous_inverse
  continuous_inverse := p.continuous_forward

def trans (q : AmbientIsotopy M) : AmbientIsotopy M where
  move t := (p.move t).trans (q.move t)
  continuous_forward := q.continuous_forward.comp (p.continuous_forward.prodMk continuous_snd)
  continuous_inverse := p.continuous_inverse.comp (q.continuous_inverse.prodMk continuous_snd)

def constant (f : M ≃ₜ M) : AmbientIsotopy M where
  move _ := f
  continuous_forward := f.continuous.comp continuous_fst
  continuous_inverse := f.symm.continuous.comp continuous_fst

def cylinderHomeomorph : (M × I) ≃ₜ (M × I) where
  toFun z := (p.move z.2 z.1, z.2)
  invFun z := ((p.move z.2).symm z.1, z.2)
  left_inv z := Prod.ext ((p.move z.2).symm_apply_apply z.1) rfl
  right_inv z := Prod.ext ((p.move z.2).apply_symm_apply z.1) rfl
  continuous_toFun := p.continuous_forward.prodMk continuous_snd
  continuous_invFun := p.continuous_inverse.prodMk continuous_snd

theorem cylinderHomeomorph_apply (x : M) (t : I) : p.cylinderHomeomorph (x, t) =
    (p.move t x, t) := rfl

theorem cylinderHomeomorph_symm_apply (x : M) (t : I) : p.cylinderHomeomorph.symm (x, t) =
    ((p.move t).symm x, t) := rfl

/-- In the compact case joint continuity of the forward direction suffices. -/
def ofForward [T2Space M] [CompactSpace M] (q : I → M ≃ₜ M)
    (h : Continuous fun z : M × I => q z.2 z.1) : AmbientIsotopy M where
  move := q
  continuous_forward := h
  continuous_inverse := by
    let e : (M × I) ≃ (M × I) := {
      toFun := fun z => (q z.2 z.1, z.2)
      invFun := fun z => ((q z.2).symm z.1, z.2)
      left_inv := fun z => Prod.ext ((q z.2).symm_apply_apply z.1) rfl
      right_inv := fun z => Prod.ext ((q z.2).apply_symm_apply z.1) rfl }
    have t : Continuous e := h.prodMk continuous_snd
    exact continuous_fst.comp (e.toHomeomorphOfContinuousClosed t t.isClosedMap).symm.continuous

end AmbientIsotopy

end
end GeometricTopology

end

end OAI
