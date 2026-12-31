module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Lens.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair

/-!
# Internal charges and exact locality

Some estimates for calculations in filled corridors which do not
pass directly to wing formulas. They also don't require any cost
for reading displaced rulings by offsets on the period circle.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Lens

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section

open DSL Stave Wing ZoomCalc

namespace Shot
variable [Zoom] {ρ : Type}
local notation "V" => (ρ → K)

/-- A common corridor fee for joint estimates. -/
structure Charges (h : ℝ) (f : V → Shot K) (v : V) (a : Coord K) : Prop where
  core : FairZ (10^40*h) (v,a) (fun x => (f x.1).core x.2)
  ratio : FairZ (10^40*h) (v,a) (fun x => (f x.1).ratio x.2)
  correction : FairZ (10^40*h) (v,a) (fun x => (f x.1).correction x.2)
  mismatch : FairZ (10^40*h) (v,a) (fun x => (f x.1).mismatch x.2)
  charge : FairZ (10^40*h) (v,a) (fun x => (f x.1).charge x.2)
  rate : FairZ (10^40*h) (v,a) (fun x => (f x.1).rate x.2)
  tilt : FairZ (10^40*h) (v,a) (fun x => (f x.1).tilt x.2)
  gain : FairZ (10^40*h) (v,a) (fun x => (f x.1).gain x.2)
  separation : FairZ (10^40*h) (v,a) (fun x => (f x.1).separation x.2)

  jac : FairZ (10^40*h) ((0:K),v,a) (fun x => (f x.2.1).jac x.1 x.2.2)
  head : FairZ (10^40*h) ((0:K),v,a) (fun x => (f x.2.1).head x.1 x.2.2)
  opt : FairZ (10^40*h) ((0:K),v,a) (fun x => (f x.2.1).opt x.1 x.2.2)
  frame : FairZ (10^40*h) ((0:K),v,a) (fun x => (f x.2.1).frame x.1 x.2.2)
  screen : FairZ (10^40*h) ((0:K),v,a) (fun x => (f x.2.1).screen x.1 x.2.2)
  inv : FairZ (10^40*h) ((0:K),v,a) (fun x => ((f x.2.1).screen x.1 x.2.2)⁻¹)
  root : FairZ (10^40*h) ((0:K),v,a) (fun x => Lens.root ((f x.2.1).screen x.1 x.2.2))
  spin : FairZ (10^40*h) ((0:K),v,a) (fun x => (f x.2.1).spin x.1 x.2.2)
  angle : FairZ (10^40*h) ((0:K),v,a) (fun x => (f x.2.1).angle x.1 x.2.2)

  core_low : Low (10^40*h) ((f v).core a).det
  jac_low : Low (10^40*h) ((f v).jac 0 a).det
  screen_low : Low (10^40*h) ((f v).screen 0 a).det
  diag_low : Low (10^40*h) ((f v).screen 0 a 0 0)
  ratio_low : Low (10^40*h) ((f v).ratio a)
  root_det_low : Low (10^40*h) (Lens.root ((f v).screen 0 a)).det

/-- Equality on the corridor. -/
structure Clear (r : Gear) (f g : Shot K) (a b : Coord K) : Prop where
  tile {d} : High (r.pitch/3) d →
    f.tile (a.1+d) - f.tile a.1 = g.tile (b.1+d) - g.tile b.1
  u {d μ} : High (r.pitch/3) d → High (r.pitch/3) μ →
    f.u μ (a.1+d) - f.u 0 a.1 = g.u μ (b.1+d) - g.u 0 b.1
  hit {s} : s ∈ Set.uIcc 0 a.2 → ∀ ⦃d μ⦄, High (r.pitch/3) d → High (r.pitch/3) μ →
    f.hit μ ((a.1,s)+d) = g.hit μ ((b.1,s)+d)
  metric {s} : s ∈ Set.uIcc 0 a.2 → ∀ ⦃d μ⦄, High (r.pitch/3) d → High (r.pitch/3) μ →
    f.g (f.hit μ ((a.1,s)+d)) = g.g (g.hit μ ((b.1,s)+d))
  screen_segment {s} : s ∈ Set.uIcc 0 a.2 → f.screen 0 (a.1,s) = g.screen 0 (b.1,s)
  core_segment {s} : s ∈ Set.uIcc 0 a.2 → f.core (a.1,s) = g.core (b.1,s)

  core : f.core a = g.core b
  ratio : f.ratio a = g.ratio b
  correction : f.correction a = g.correction b
  mismatch : f.mismatch a = g.mismatch b
  charge : f.charge a = g.charge b
  tilt : f.tilt a = g.tilt b
  gain : f.gain a = g.gain b
  rate : f.rate a = g.rate b
  separation : f.separation a = g.separation b
  jac : f.jac 0 a = g.jac 0 b
  head : f.head 0 a = g.head 0 b
  opt : f.opt 0 a = g.opt 0 b
  angle : f.angle 0 a = g.angle 0 b
  screen : f.screen 0 a = g.screen 0 b

end Shot

class ChargesTheory : Prop where
  charges [Zoom] {ρ : Type} [Finite ρ] {h : ℝ} {r : Gear} {f : (ρ → K) → Shot K}
      (hf : Shot.Quality h r f) {v a} :
    (f v).Filled a → Shot.Charges h f v a
  clear [Zoom] {h : ℝ} {r : Gear} {f g : Shot K} {a b} :
    Shot.Local 1 0 f g a b → Shot.Solo h r f → Shot.Solo h r g →
    Shot.Clear r f g a b

namespace Shot.Quality
export ChargesTheory (charges)
end Shot.Quality

namespace Shot.Local
export ChargesTheory (clear)
end Shot.Local

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Lens
