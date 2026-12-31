module

public import OAI.MathematicalPhysics.VacuumCollapse.VIPhysicalArrivals
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.PhysicalSignal

/-!
# Inputs for canonicity of Scri

As in Paper VI §JG8, we split on whether the last cut is finite. In that case
we need to control escape of complete light rays in the closure of visibility.
Rather than doing affine-length estimates at the tip, we actually allow another
kind of escape ("thin"): any competing collaring there would give timelike
paths of unbounded lengths in relatively thin diamonds.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Attachment

set_option autoImplicit false

@[expose] public section

open SmoothBranching
open Set Filter Topology SmoothBranching.Cau.Plus
open scoped Matrix

variable {M N : Mfd 4} (a : Attachment M N)

/-- A compact barrier away from whose future rays arrive at the boundary. -/
def Shield (g : Lor M) (R : Set M) : Prop :=
  ∃ K ⊆ R, IsCompact K ∧ R \ (a.map '' a.P) ⊆ g.future R K ∧
    ∀ γ, a.h.Ray a.P γ → (∀ t, 0 ≤ t → a.map (γ t) ∉ g.future R K) →
      ∃ y ∈ a.scri, Tendsto γ atTop (𝓝 y)

/-- Uniform access to late Scri. -/
def Full : Prop :=
  a.Complete ∧ ∀ x ∈ a.visible, ∀ᶠ t in atTop, ∀ θ, a.sendsChron x (t,θ)

/-- Short timelike lengths in diamonds, certified by a bounded-above steep function. -/
def Thin (γ : ℝ → N) : Prop :=
  ∃ x ∈ a.P, (∀ᶠ t in atTop, a.h.Chron a.P x (γ t)) ∧
    ∃ f : N → ℝ, ∀ᶠ t in atTop, ∀ z, a.h.Causal a.P x z → a.h.Causal a.P z (γ t) →
      f z ≤ 0 ∧ CdAt N line 1 f z ∧ ∀ v, a.g.causal z v →
        Real.sqrt (-bil (a.g.mat z) v v) ≤ (jac N line f z *ᵥ v) 0

/-- Complete light rays in the closure of visibility: either thin behavior
or arrival at auxiliary Scri. -/
def Account (F : Set N) : Prop :=
  ∀ p : Tangent N, Light a.g p → Ici 0 ⊆ a.g.life a.P p →
    let γ := a.g.pos a.P p
    MapsTo γ (Ici 0) (closure a.seen) →
    a.Thin γ ∨ ∃ y ∈ F, Tendsto γ atTop (𝓝 y)

/-- Auxiliary collar (reaching past the cut). Every deleted point on its face is
approached by points on the face which are nowhere near the retained interior. A physical
point trying to cross to the deleted side necessarily escapes. -/
structure Extra (R : Set M) (A W : Set N) : Prop where
  sound : Collar.Sound ⟨a.g, a.h, a.Ω, W, A⟩
  subset : a.P ⊆ W
  escape : ∀ x ∈ R, ∀ y ∈ W \ a.P, ∃ U ∈ 𝓝 x, ∀ᶠ z in 𝓝[a.P] y, a.map z ∉ U
  beyond : ∀ y ∈ (A \ W) \ a.scri, y ∈ closure ((A \ W) \ closure a.P)
  account : a.Account (A \ W)

class CanonicalAPI : Prop where
  valid {M N : Mfd 4} {g : Lor M} {R : Set M} {a : Attachment M N} {short : Prop} :
    a.Signal g R → a.Separated R → a.Sound → a.Shield g R →
    (¬ short ∧ a.Full ∨ ∃ A W, a.Extra R A W) →
    a.Valid g R short

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Attachment
