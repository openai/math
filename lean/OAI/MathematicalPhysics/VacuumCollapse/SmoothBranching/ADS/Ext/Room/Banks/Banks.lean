module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Canals.RRoomCanals
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Station.Screen

/-!
# Banks of the waste canals

How to supply terrain and reservation ribbons for the station sessions
(ADS rgeo, rell). We abstract the geometric footprints and their
clearance conditions.

* Dawn: a ladder of raw waste reservoirs through ranks 0 to 9.
  Anything with a clear trail must be writable as waste;
  outside each reservoir we continue enforcing all equations.
* Return: in a moving band we allow waste on one side of a score.
  Potentially very sharp motion; routing clearance nevertheless
  maintained via cones.
* A polar pipe for the reservation valve.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Banks

set_option autoImplicit false

@[expose] public section
noncomputable section

set_option genSizeOf false
set_option genInjectivity false

open Ultra ZoomCalc Ell Canals Station Stage

section

/-! ## Dawn -/

variable [Request] [Design] [Forecast] [Block]

structure Dawn where
  S : Year.Rank → Hy (Set (V 4))
  B : Hy (Set (V 4))

namespace Dawn

variable (d : Dawn)

/-- Clear trail to terminus in the reservoir at this rank. -/
def route (j : Year.Rank) : Set (KV 4) :=
  {x | RouteOK (K.of h) (K.of clearance) (d.S j) d.B x}

variable [Backdrop] [Silo.Vista]

structure Sound (p : ℕ → Probes) : Prop where
  region : ∀ j ≤ 9, Ev (Region (d.S j))
  shell : ∀ j ≤ 9, Ev (d.S j ⊆ rawShell 0.34)
  grows : ∀ {j k}, j ≤ k → k ≤ 9 → Ev (d.S j ⊆ d.S k)
  terminal : Ev (Symm d.B)
  diskRegion : Ev (Region (Function.support dawnGround.SD))
  disk : ∀ x ∈ hull (Function.support dawnGround.SD), |x 3| < 1/2 ∧
    stack x ⊆ kernel d.B ∩ d.route 0
  probes : ∀ i ≤ opening.N, p (i+1) ⊆ p i
  track : ∀ i ≤ opening.N + 1,
    TrackBasin dawnGroundK.h (p i) (tieLoss * clearanceFee) (hull (d.S 9)) (hull d.B)

structure Ticket (a : Arena) : Prop where
  terrain : Terrain opening a dawnGroundK.h dawnGround clearance clearanceFee
  inner : ∀ i ≤ opening.N, (hull (d.S (opening.stage i)))ᶜ ⊆ a.deep i
  outer : ∀ i ≤ opening.N, a.deep i ⊆ (d.route (opening.stage i))ᶜ

def deep : ℕ → Set (KV 4) :=
  Classical.epsilon fun z =>
    ∀ [Backdrop] [Silo.Vista] (p : ℕ → Probes), Sound d p → Ticket d ⟨p, z⟩

def arena (p : ℕ → Probes) : Arena := ⟨p, d.deep⟩

end Dawn

/-! ## Moving bands on renewal -/

structure Bands [Zoom] where
  lo : ℝ
  hi : ℝ
  X : ℝ → Set (KV 4)
  S : ℝ → Hy (Set (V 4))

namespace Bands

open Stage.Scenario

variable [Backdrop] [Silo.Vista] [Script] [Bell] [AlmanacTables] [Zoom]
  [Desk] [Desk.Compact] [Scenario]
variable (d : Bands)

/-- Conditions in running renewal. `S` is the waste reservoir;
`X` is the band to cover with the equation solver. The level varies
in a standard interval. -/
structure Sound (p : ℕ → Probes) : Prop where
  main : lane = Lane.main
  interval : d.lo < d.hi
  gap : ∀ a b, d.lo ≤ a → a < b → b ≤ d.hi →
    d.X a ⊆ (hull (d.S b))ᶜ ∧ (kernel (d.S a))ᶜ ⊆ d.X b ∧
    ∀ x ∈ d.X a, disc renewal.first x ⊆ d.X b
  region : ∀ a ∈ Set.Icc d.lo d.hi, Ev (Region (d.S a))
  shell : ∀ a ∈ Set.Icc d.lo d.hi, Ev (d.S a ⊆ rawShell 0.335)
  cone : ∀ a ∈ Set.Icc d.lo d.hi, Canals.Cone ground.h (K.of worldClearance) (d.S a) Set.univ
  diskRegion : Ev (Region (Function.support point.ground.SD))
  disk : ∀ x ∈ hull (Function.support point.ground.SD), |x 3| < 1/2 ∧ stack x ⊆ (d.X d.hi)ᶜ
  probes : ∀ i ≤ renewal.N, p (i+1) ⊆ p i
  track : ∀ i ≤ renewal.N + 1, ∀ a ∈ p i, ∃ w g,
    Extension ground.h (p i) a w g ∧ disc w (a 0).2 ⊆ d.X d.lo

structure Ticket (a : Arena) : Prop where
  terrain : Terrain renewal a ground.h point.ground worldClearance worldFee
  inner : ∀ i ≤ renewal.N, d.X d.lo ⊆ a.deep i
  outer : ∀ i ≤ renewal.N, a.deep i ⊆ d.X d.hi

def level (i : ℕ) : ℝ :=
  d.lo + (d.hi - d.lo) * (0.75 - renewal.progress i / 2)

def deep (i : ℕ) : Set (KV 4) :=
  ⋃ a ∈ Set.Ico d.lo (d.level i), d.X a

def arena (p : ℕ → Probes) : Arena := ⟨p, d.deep⟩

end Bands

/-! ## Polar pipe at dawn -/

/-- Tube parameters (radial scale, radial width parameter, polar cap angle parameter). -/
structure Pipe where
  s : K
  ep : K
  p : K

namespace Pipe

variable (d : Pipe)

structure Sound : Prop where
  s_pos : 0 < d.s
  p_pos : 0 < d.p
  ep_pos : 0 < d.ep
  s_le : d.s ≤ 0.001
  p_le : d.p ≤ 0.001
  ep_le : d.ep ≤ 0.1
  radial : Low opening.first (d.s * d.ep)
  angular : Low opening.first d.p

open AxK

def rect (a b : K) : Set (KV 4) :=
  {x | |(srad x - 3) / d.s - 0.116| ≤ a * d.ep ∧ cylrad x ≤ b * d.p * srad x}

/-- Growing ribbon (fattened rectangles). -/
def ribbon (i : ℕ) : Set (KV 4) :=
  let u := K.real (opening.progress i) / 2000
  ⋃ x ∈ d.rect (0.220 + u) (0.660 + u), disc opening.first x

def Exit (deep : Set (KV 4)) : Prop :=
  deep ∩ d.rect 0.221 0.662 ⊆ d.rect 0.221 0.644

def Track (r : Probes) : Prop :=
  ∀ a ∈ r, (∃ t ∈ delta, (a t).2 ∈ d.rect 0.221 0.662) →
    Arc (fun t => (a t).2) ∧
    (∀ t ∈ delta, High 0 ((srad (a t).2 - srad (a 0).2) / (d.s * d.ep)) ∧
      High 0 (d.p⁻¹ • ((a t).2 - (a 0).2))) ∧
    (∀ u ∈ Set.Icc (0 : K) 1, ∃ b ∈ r, ∀ t ∈ delta, (b t).2 = contract u (a t).2)

structure Ticket : Prop where
  stable : ∀ i ≤ opening.N, Stable (opening.width i) (d.ribbon i)
  shell : ∀ i ≤ opening.N, d.ribbon i ⊆ Station.shell 0.30
  expands : ∀ i < opening.N, d.ribbon i ⊆ d.ribbon (i+1)
  inner : ∀ i ≤ opening.N, d.rect 0.220 0.660 ⊆ d.ribbon i
  outer : ∀ i ≤ opening.N, d.ribbon i ⊆ d.rect 0.221 0.662
  valve : ∀ i < opening.N, ∀ {deep : Set (KV 4)} {r : Probes}, d.Exit deep → d.Track r →
    Nonempty (Valve (opening.width (i+1)) r deep (d.ribbon i) (d.ribbon (i+1)))

end Pipe

end

class Theory : Prop where
  at_dawn [Request] [Design] [Forecast] [Block] [Backdrop] [Silo.Vista]
      {d : Dawn} {p : ℕ → Probes} :
    d.Sound p → d.Ticket (d.arena p)
  on_bands [Request] [Design] [Forecast] [Block] [Backdrop] [Silo.Vista]
      [Script] [Bell] [AlmanacTables] [Zoom] [Desk] [Desk.Compact] [Scenario]
      {d : Bands} {p : ℕ → Probes} :
    d.Sound p → d.Ticket (d.arena p)
  at_pipe [Request] [Design] [Forecast] [Block] {d : Pipe} :
    d.Sound → d.Ticket

export Banks.Theory (at_dawn on_bands at_pipe)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Banks
