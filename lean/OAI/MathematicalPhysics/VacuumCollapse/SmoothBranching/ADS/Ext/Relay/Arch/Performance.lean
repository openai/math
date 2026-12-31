module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.Show
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Heng
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastEra

/-!
# Contributions to the stage and pair criteria

For layer `.arc`. See `Stagecast.Era`.

We include peg and symbol estimates for use also in the interfaces
with other layers. Along each visible arch we know the beam velocity,
and its direction relative to both the other copies and the scanner.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set ZoomCalc Silo
open scoped Matrix

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell] [Rider] [PiecerAll]

class Single : Prop where
  score [AlmanacTables] [Zoom] [Desk] [Calendar] : Role.arc.Score
  years [AlmanacTables] [Zoom] [Desk] [Calendar] : Role.arc.Years

class Scope : Prop where
  ray [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {a : Take} :
    p.OK → a.role = .arc → a.Valid p → ∀ v e b,
      let F := a.half e v
      F.Visible b ∨ F.Shows b →
      let u := F.guide.heading b
      let x := F.win.pos b
      let g := a.b.nom v x
      Heng.Frame a.b.hall.s x g ∧ Heng.Ray g u ∧ |u 0| ∈ Icc 2 4 ∧
        Heng.peg x g u ∈ Icc 0.41 0.42 ∧
        ∃ c : K, |c| ∈ Icc 0.1 1 ∧
          Cart.size (c • F.grad b - g *ᵥ Heng.dir u) ≤ a.b.hall.d ^ s 623.9
  skew [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {a b : Take} :
    p.OK → a.role = .arc → a.Valid p → b.role = .arc → b.Valid p →
    copy a.color ≠ copy b.color → ∀ v e i α β,
      let F := a.half e v
      let G := b.half i v
      F.Visible α → G.Visible β → F.win.pos α = G.win.pos β →
        p.hall.d ^ s 623 ≤
          Cart.size (Heng.dir (F.guide.heading α) - Heng.dir (G.guide.heading β))

class Hip : Prop where
  duets [AlmanacTables] [Zoom] [Desk] [Calendar] : Role.arc.Duets

class Joint : Prop where
  mixed [AlmanacTables] [Zoom] [Desk] [Calendar] : Role.arc.Mixed .rim

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch
