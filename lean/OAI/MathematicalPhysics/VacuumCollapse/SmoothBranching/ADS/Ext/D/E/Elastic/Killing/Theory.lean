module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Zeal.Bill
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.ElasticZealPetal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.ClaspCodec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Mac
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineVoucherStub

/-!
# Looming stress targets; Killing prolongation

F.D5b and D8. We decompose a mean stress target into compactly
supported ones for the individual loom sessions. These individual
targets are divergence-free at the nominal metric. The decomposition
identity is modulo a controlled additive group of slack terms
(`posterior`: estimated by their divergence up to a small fee).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Killing

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc Place Engine Engine.Kiln Zeal
open scoped ZoomCalc.Tablet

variable [Request] [Design] [Forecast] [E.Size] [Place.Socket]

section
variable [Zoom] {b : Book}

abbrev fee (b : Book) : ℝ := b.f * b.page.v 222.25

structure Loom (o : Office b) (n : Node b.page) (S : AddSubgroup (Packet b.page)) : Prop where
  posterior {h} (p : ℝ) : h ∈ S → Price p (divNom o.rig h) → Price (p - fee b) h
  split {f q} : Bill o n.date.val f → center f = f → Price q f →
    ∃ U, ∃ g : Session o.a → Packet b.page,
      Basket o.g n U ∧
      LiftsPacket g ∧ (∀ s ∉ U, g s = 0) ∧
      (∀ s ∈ U, Packs o (s.pod n) 0 (g s) ∧ divNom o.rig (g s) = 0) ∧
      Price (q - fee b) g ∧
      center (collected g) - f ∈ S

end

class Theory [Charter] : Prop where
  loom [Zoom] {i z o} : Office.Honest i z o →
    ∀ n, 0 < n.date.val → n.kind = .loom → ∃ S, Loom o n S

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Killing
