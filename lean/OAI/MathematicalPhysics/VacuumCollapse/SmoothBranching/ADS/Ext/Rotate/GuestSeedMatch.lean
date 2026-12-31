module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Lobby
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown.Single

/-!
# Matching seeds for guests

For a single-note guest, it suffices to compare seeds payment by payment, with a
permutation (which should be compatible with the permutation of stamps).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc
open Crown

variable [Zoom]

/-- Seed criterion for a guest. -/
def GuestSeedMatch (φ : Map) (U : Set K4) (flip : Bool) {keys payments : ℕ}
    (pg : Equiv.Perm (Fin payments)) (s t : Single keys payments) : Prop :=
  ∀ j, ProfileMatch φ U (Mirror flip) (s.seed j) (t.seed (pg j))

namespace GuestSeedMatch

variable {φ : Map} {U : Set K4} {σ : Type} {π : Equiv.Perm σ}

section Single

variable {flip : Bool} {keys payments : ℕ} {pg : Equiv.Perm (Fin payments)}
  {s t : Single keys payments}

theorem refl (s : Single keys payments) : GuestSeedMatch .ident U false (Equiv.refl _) s s := by
  intro j θ θ' h x _
  rw [mirror_false.mp h, Map.mat_ident, Map.iso_ident, Iso.pos_ident]
  rfl

theorem mono {U' : Set K4} (h : GuestSeedMatch φ U flip pg s t) (hu : U' ⊆ U) :
    GuestSeedMatch φ U' flip pg s t :=
  fun j _ _ hθ _ hx => h j hθ (hu hx)

theorem play (h : GuestSeedMatch φ U flip pg s t) :
    ProfileMatch φ U (Mirror flip) s.play t.play := by
  rw [Single.play, Single.play, ← Equiv.sum_comp pg t.seed]
  exact AdditiveMatch.sum fun j _ => h j

theorem emit (h : GuestSeedMatch φ U flip pg s t) {g g' : Fin payments → σ}
    (hstamp : ∀ j, g' (pg j) = π (g j)) (n : MI σ) :
    ProfileMatch φ U (Mirror flip) (s.emit g n) (t.emit g' (perm π n)) := by
  rw [Single.emit]
  conv => rhs; rw [Single.emit, ← Equiv.sum_comp pg]
  refine AdditiveMatch.sum fun j _ => ?_
  rw [hstamp, ← perm_basis, perm_inj]
  split
  · exact h j
  · exact AdditiveMatch.zero

end Single

variable [Request] [Design] {p : Plan} {f : Switch p} {pg : Equiv.Perm (Fin p.cameo.colors)}
  {s t : Single p.cameo.keys p.cameo.colors}

theorem thread (h : GuestSeedMatch φ U f.guest pg s t) {g g' : Fin p.cameo.colors → σ}
    (hstamp : ∀ j, g' (pg j) = π (g j)) (v : p.visits) (D : Set (MI σ)) :
    InSync π D (ProfileMatch φ U (Mirrors f.note))
      (s.thread p v g) (t.thread p v g') :=
  fun _ _ _ _ hθ => h.emit hstamp _ (hθ.guest v)

end GuestSeedMatch

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate
