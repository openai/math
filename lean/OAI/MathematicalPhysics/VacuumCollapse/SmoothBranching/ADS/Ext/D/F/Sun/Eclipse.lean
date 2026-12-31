module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Sun.Hour
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Pict.House
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Hall.RSiloBinderForm

/-!
# Seam of optical plates

What is required of an interior solution of the optical cohomology
problem for a given surrogate. It has been solved on a strip, with
conic and spectral data that allow guarding away from the center.
`Surgery` (contract): earnings on a mixed overlap and continuation
as an ordinary plate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Sun

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide

variable [Request] [Design] [Forecast] [Zoom]

/-- Invariance under a merged period increment. -/
def Cyclic (c : Chance) (f : Film) : Prop :=
  ∀ ⦃a⦄, Beat .merged c.y.time c.mz a → ∀ τ, ∀ z ∈ ribbon c, f (act a τ) z = f τ z

/-- Additional properties of the film stock. -/
structure Casts (c : Chance) (b : Box) : Prop extends Basket c b where
  lifts {n f} : n ≤ quota c → b.has n f → ∀ τ, LiftsOn (f τ) (ribbon c)
  cyclic {n f} : n ≤ quota c → b.has n f → Cyclic c f
  shadow {f} : b.retains f → Pose c f → ∀ z ∈ ribbon c,
    ¬Here c (depth c z.1) → Plate.AxialAt (f 0) z

abbrev slipway (c : Chance) := mon (c.ω * 0.3)

structure Setting (r : Pict.House) : Prop extends Clock r.c where
  lawful : r.Lawful
  margin : r.h.Margin r.y.X r.y.x
  s_le : r.h.s ≤ 1
  reef : ∀ X, r.h.ann.Quiet (r.h.ann.pitch X) → Plate.Reef r.h X

/-- Two solutions on the interior, matching old rear earnings.
`horizon` is agreement with the new energy. Only `s` has to fit at
the rear: we didn't have to start with an expensive reconstruction
of the old Hamiltonian from its unsampled values. -/
structure Project (r : Pict.House) (w : Wind r.active) (p : Plate K) (b : Box) (e s : Film) :
    Prop where
  casts : Casts r.c b
  lee : r.Lee (3 * brim r.c) 0.65 (r.width 75) w p
  axis : r.Axis r.wall p
  energy : Asset r.c b 1 (seedBonus r.c) e
  veil : Asset r.c b 1 (seedBonus r.c) s
  solved : Solved r.c b e s
  dark : DarkZero r.c s
  horizon (z) : z ∈ ribbon r.c → z.2 ⬝ᵥ z.2 = 1 →
    Price (payday r.c) ((pilotFilm r.c + e) 0 z - r.graph .surrogate w z)
  fit (z) : z ∈ ribbon r.c → 3 * brim r.c ≤ depth r.c z.1 → z.2 ⬝ᵥ z.2 = 1 →
    r.h.Cone (r.port 0.65) z.1 z.2 →
    Price (r.tier 0.65 z.1) (s 0 z - p.S z)

structure Landing (r : Pict.House) (w : Wind r.active) (p : Plate K) (b : Box)
    (f : Film) (q : Plate K) : Prop where
  signal : Asset r.c b (quota r.c) 0 f
  retained : b.retains f
  center (z) : z ∈ ribbon r.c → Here r.c (depth r.c z.1) →
    q.H z = (pilotFilm r.c + f) 0 z
  lee : r.Lee r.goal 0.47 (r.width 76) w q
  calm : r.Calm (slipway r.c) q
  patch : r.Patch r.wall p q
  axis (z) : z ∈ Plate.slit → z.1 ∈ r.box r.wall → ¬Here r.c (depth r.c z.1) →
    Plate.AxialAt q.H z

class Surgery : Prop where
  stitch [Zoom] {r : Pict.House} (ok : Setting r)
    {w p b e s} (work : Project r w p b e s) : ∃ f q, Landing r w p b f q

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Sun
