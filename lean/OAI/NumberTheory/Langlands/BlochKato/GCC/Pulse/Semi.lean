module

public import OAI.NumberTheory.Langlands.FRep.ScalarBasic

/-! # Base change across a coefficient isomorphism -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.GCC.Pulse

namespace Semi
set_option autoImplicit false

variable {k l : Type} [Field k] [Field l] (ι : k ≃+* l)

/-- Meant for distinct coefficient types (Ω and ℂ). -/
scoped instance pair : RingHomInvPair ι.toRingHom ι.symm.toRingHom :=
  RingHomInvPair.of_ringEquiv ι

scoped instance pair' : RingHomInvPair ι.symm.toRingHom ι.toRingHom :=
  RingHomInvPair.of_ringEquiv_symm ι

set_option backward.isDefEq.respectTransparency.types false in
def equiv {M N : Type} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module l N]
    {f : M →ₛₗ[ι.toRingHom] N} (h : IsBC f) : M ≃ₛₗ[ι.toRingHom] N :=
  .ofLinearMap f (h.liftₛₗ ι.symm.toRingHom .id) (h.ext <| by
    intro m
    rw [LinearMap.comp_apply, h.liftₛₗ_apply]
    rfl) (by ext; simp)

variable {G : Type*} [Group G] (X : FRep k G)

def across : X ≃ₛₗ[ι.toRingHom] X.map ι.toRingHom :=
  equiv ι (X.isBC_toMap _)

theorem across_apply (x : X) : across ι X x = X.toMap ι.toRingHom x := rfl

end Semi
end OAI.NumberTheory.Langlands.BlochKato.GCC.Pulse
