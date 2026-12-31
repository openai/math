module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Pouch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Bare.StressBare
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.StudioCore

/-!
# WKB density in the pocket chart

For bare vertices in the emission calculation (ADS demit), we need the same
coordinate-change law in the truncated polynomial algebras. In particular
this lets us write out the part of the studio equation on degrees without any
wave receipts as just a bare equation **in pocket coordinates**.

The formal density takes the full series because we don't truncate its inputs
(no nice assumptions needed outside the read degree range).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Pouch

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide

def jet [Zoom] (g : MF) (u : K4) : Bare.Jet :=
  (g u, EE.Spot.dm g u, EE.Spot.ddm g u)

def series [Zoom] (b : Ann K) (u : K4) {σ : Type} (g : Series σ MF) :
    Series σ Bare.Jet :=
  g.map (fun f => jet (pull b f) u)

class BareTheory : Prop where
  pocket_bare [Zoom] {σ : Type} [Finite σ] {s : Studio} {t : s.Take σ}
    {b : Ann K} {w : ℝ} {u : K4} :
    s.Specs → t.Fine → s.Symm t.g → b.Regular w → u ∈ b.pocketBand →
    ∀ ⦃d⦄, d.size ≤ s.cap →
      pullDen b (t.bare d) u =
      Bare.density (cosm b s.Λ) (Raw.vol (pull b (t.g 0)) u) (series b u t.g) d

export BareTheory (pocket_bare)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Pouch
