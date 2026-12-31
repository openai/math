module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastReprise

/-!
# Matching at visible points

The criterion used for local lenses in relay symmetry is useful even
without comparing whole crops. Cf. ADS rgeo, rattach.

Match launch data near the label (the ambient position may be changed
by an isometry), and match metric up to the point (through the **first**
pencil's ruling). The shots exhibit locality there.

Proof together with `Film` and `MatchedTheory` in `Geometry.Film.Proofs`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Stage Silo DSL Rotate
open scoped Matrix

class TapTheory [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell] [Rider]
    [PiecerAll] : Prop where
  tap [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {a : Take} :
    p.OK → a.Valid p → ∀ (v w : K) (i : Iso) (e h : Bool)
      (c : Coord K) (Δ : Launch K),
      let f := a.half e v
      let g := a.half h w
      let d := (c.1+Δ, c.2)
      f.Visible c → g.Visible d →
      (∀ᶠ l in nhdsZ c.1, f.bare.EchoLaunch i g.bare l (l+Δ)) →
      (∀ s ∈ Set.uIcc 0 c.2, ∀ᶠ x in nhdsZ (f.guide.Z (c.1, s)),
         a.b.nom w (i.pos x) = i.m * a.b.nom v x * i.mᵀ) →
      Lens.Shot.Local i.m i.a f.shot g.shot c d

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay
