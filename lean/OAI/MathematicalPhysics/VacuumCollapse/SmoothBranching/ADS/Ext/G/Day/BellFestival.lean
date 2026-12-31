module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.BellCatalog
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.BellSingles
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Profile.Resolve

/-!
# Phase dictionary certificates

Applicability of linear resolvers (the analytic tools for the
implicit solution of the wave equations in angular profiles).

For the collar, combine with `Profile.ResolveTheory.collar` (using
our mirror and canon; possibly also `Profile.Canon.congr_g`).
For the bulk, here we give the corollaries explicitly.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Day

set_option autoImplicit false
set_option genSizeOf false

@[expose] public section
noncomputable section

open ZoomCalc Bell Profile Mono

variable [Zoom] {I I₀ : Type} [Reps I I₀]

variable (d : Day) (c : Concert) (P : Pad I) (l : I → Label K)

abbrev venueSea (e : K) : Exterior :=
  ⟨d.booth, d.g, d.fleet, d.ret, e, c.rate⟩

structure Festival : Prop extends d.Orchestra c P l where
  canon : Canon P c.rate (fun i => d.stagePrism c (l i)) d.soloG
  ready {e} : e ∈ Set.Icc d.ret 1 → (d.venueSea c e).Ready
  stem {e} : e ∈ Set.Icc d.ret 1 → ∀ s, Fringe (d.venueSea c e).sea.pad 0 (d.stem s)
  resounds {e} : e ∈ Set.Icc d.ret 1 → ∀ {s}, s ≠ Signal.low →
    Resounds P (d.venueSea c e) (fun i => d.stagePrism c (l i)) s (d.stem s)
  velocity {e} : e ∈ Set.Icc d.ret 1 →
    Fringe (Mesh.disc c.rate (d.booth.Reel e)).pad 0 d.soloV
  rings {e} : e ∈ Set.Icc d.ret 1 → ∀ {s}, s ≠ Signal.low →
    Rings P (Mesh.disc c.rate (d.booth.Reel e)) (fun i => d.optPrism c (l i)) s d.soloV

namespace Festival
open scoped RealArith

variable {d c P l} [ResolveTheory] (h : d.Festival c P l) {e} (he : e ∈ Set.Icc d.ret 1)
  {s} (hs : s ≠ Signal.low)
include h he hs

theorem rack :
    BulkKey P (Mesh.wall c.rate (d.booth.Sea e)) (fun i => d.stagePrism c (l i)) s ∅
      (Waves.Rack (d.venueSea c e).physical (colorV (d.stem s))) :=
  ResolveTheory.rack (E := d.venueSea c e) (T := d.stem s) (h.ready he) (h.sea he)
    ((h.stem he s).mono (by rarith)) (h.resounds he hs)

theorem aug {r} (hr : r ∈ Set.Icc (0.2:K) 2) :
    BulkKey P (Mesh.wall c.rate (d.booth.Sea e)) (fun i => d.stagePrism c (l i)) s (Foam r)
      (Waves.Aug (d.venueSea c e).physical (colorV (d.stem s))) :=
  ResolveTheory.aug (E := d.venueSea c e) (T := d.stem s) (h.ready he) (h.sea he)
    ((h.stem he s).mono (by rarith)) (h.resounds he hs) hr

theorem opt :
    BulkKey P (Mesh.disc c.rate (d.booth.Reel e)) (fun i => d.optPrism c (l i)) s ∅
      (Opt d.soloV) :=
  ResolveTheory.opt (h.reel he)
    ((h.ready he).rate.2.trans (by unfold wallFee; rarith))
    ((h.velocity he).mono (by rarith)) (h.rings he hs)

end Festival

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Day
