module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Diag.Net
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APIBlocks
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Yard
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Ray.Core

/-!
# Density as a net

Contract on the entry net used for diagonal estimation:

* it computes a time integral of density,
* for players it has credit at most the band radius (up to faint losses),
* we also get dispersion under the input dispersion condition,
  in a session.

The scale in these estimates just has to be in frame range.
We also give a variant for lively slots, only when
the band is sufficiently hard.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Diag

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra RM Years Action Front MeasureTheory WGeo

variable [Request] [Design] [Scene] [Kit] [Stage] [Yard] [RakeData]

structure EntryShape (e : Hy Event) (p q : Hy ℝ) : Prop where
  scale : RakeScale p e.tile.R
  pos : Ev (0 < q)

class EntryAPI [Pace] : Prop where
  integral :
    Ev (∀ (e : Event) (p q : ℝ) (ψ θ : Wave) (K : ESU → S2 → ℂ),
      let s := patch e
      (entry e p q ψ θ).integral K = Micro.hintegral volume fun t =>
        s.cutoff t ^ 2 • densityPair (s.frame p) p q ψ θ t (fun ya => K (t, ya.1) ya.2))
  credit {i : HPane} {e : Hy Event} {p q : Hy ℝ} (h : EntryShape e p q)
      {x y : Hy RunField} (hx : Player i x) (hy : Player i y) :
    let n : Hy Net := entry e p q (wavePart x) (wavePart y)
    Ev (n.Good e (Ray.flow Yard.dome)) ∧ n.credit e ≲[faint] p
  spread [Span] {i : HPane} {e : Hy Event} {p q : Hy ℝ}
      (h : EntryShape e p q) (hs : Session i (patch e) p)
      {x y : Hy RunField} (hx : Player i x) (hy : Player i y)
      (hg : Dispersed i (wavePart x) ∨ Dispersed i (wavePart y)) :
    Spread e (entry e p q (wavePart x) (wavePart y)) p
  lively [Span] {i : HPane} {e : Hy Event} {p q : Hy ℝ}
      (h : EntryShape e p q) (hs : Session i (patch e) p)
      (hard : N ^ (4 * zed) ≲[faint] p)
      {x y : Hy RunField} (hx : Player i x) (hy : Player i y)
      (hg : Lively i x ∨ Lively i y) :
    Spread e (entry e p q (wavePart x) (wavePart y)) p

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Diag
