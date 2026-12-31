module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.ShellTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Unary.Fee
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Octave.TensorLow

/-!
# Transition waves: coupons for effective kernels

Each color has geometry coefficients needed by the palette edges of
the effective-kernel grammar, e.g. phases in the slope variable.
We also need multipliers for the unary insertion, e.g. derivatives
of gear phases, and to pay for oscillator geometry on patches.
This file gives the guarantee with static ground-field criteria.
In particular it applies in the long band under the Wax criterion;
there we also supply geometry for chirp pairing.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc Geo T.Glide

open DSL Octave Lyre Head

variable [Request] [Design] [Forecast] [Flute] [E.Size]

namespace Issue
variable [Zoom]

/-- Coupons for use in effective kernels.
`Wx.extra` serves as probe bandwidth for the installed palette. -/
structure Vault (i : Issue) (o : Option EChi) {β ρ : Type}
    (A : Ground β ρ → Prop) : Prop where
  quality (h H) : 0 ≤ H →
    ((Unary.pump (i.skin o) h 0).palette (β := β) (ρ := ρ) H).Quality
      (2.01 * (i.y.f * h.band.scale)) (1000 * i.cost) 0
  installed (h H) : (i.skin o).enjoys h →
    ((Unary.pump (i.skin o) h 0).palette H).Installed (Wx.extra i.y) A
  coffers (h) : (i.skin o).enjoys h → Unary.Coffers (i.skin o) h A
  framed (b) : i.Usage o → BasisSet A → Console.Framed ⟨i.skin o, A, b⟩
  ready (h : Hue i.menu) (U H : ℝ) : h.band = 0 →
    0 ≤ U → U ≤ H → H ≤ Wx.extra i.y → BasisSet A →
    let p := Unary.pump (i.skin o) h U
    (p.palette H).Ready A p.leg
      (2.01 * (i.y.f * h.band.scale)) (1000 * i.cost) 0
      (Wx.extra i.y) p.gap p.gap U

end Issue

/-- The coupon guarantee. -/
class Agate : Prop where
  vault [Zoom] {i : Issue} : i.Credible → ∀ o : Option EChi,
    ∀ {β ρ : Type} [Finite ρ] {A : Ground β ρ → Prop},
      i.Buys o.isSome A → i.Vault o A

theorem Issue.Credible.vault [Agate] [Zoom] {i : Issue} (hi : i.Credible)
    (o : Option EChi) {β ρ : Type} [Finite ρ] {A : Ground β ρ → Prop}
    (h : i.Buys o.isSome A) : i.Vault o A :=
  Agate.vault hi o h

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G
