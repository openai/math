module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RRoomStationDial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RRoomStationLow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Nominal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Slide
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BRawCore

/-!
# One session of the stationary solve: local contracts

This is used both at dawn (with stages and an eventual reservation) and
for renewal (simpler). See ADS `rell`. All prices, equations and corrections
of the iteration itself are over the zoom field.

* `Dial`: fixes the prices. Many iterations; each time a modest gain.
* `Arena`: where to enforce the equation, which conormal estimates
  to maintain. The `deep` sets shrink as we go; but we'll keep the price
  already achieved even after a point leaves the region.
* `Rules`: asks of the wave load, a contravariant density depending on
  the stationary metric.
* `Terrain`: here we ask for paths and cutoffs in the waste (outside
  `deep`) for the elliptic corrections. A family of motion tests (for
  conormal estimates) must allow extension over neighborhoods; near
  the waste we ask for a margin.
* `Reservation`: a *nominal* extra load in a polar ribbon. Once we've
  effectively reached its price we still need to go much higher.
  We then allow extra stress *in the ribbon itself* while keeping the
  deviation from nominal well within the price of that first purchase.
  `Valve` in effect allows the ribbon stress to help in maintaining
  the constraint when we go higher. During renewal we just use an empty
  ribbon, no relief needed.
* `Session`: endpoint.

The other side of the interface is storage (of the compact sources,
with quantitative constraints to maintain across years). See later
files.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Station

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Ultra ZoomCalc Ell EE.Spot

variable [Zoom]

def shell (c : K) : Set (KV 4) := {x | |AxK.srad x - 3| ≤ c}

def rawShell (c : ℝ) : Set (V 4) := {x | |Ax.srad x - 3| ≤ c}

/-! ### Regularity -/

/-- Extra conormal tests. First coordinate (spectator) ignored here. -/
abbrev Probes := Set (K → K × KV 4)

structure Regular {E R : Type} [Reps E R] [Arcs E] (w : ℝ) (r : Probes)
    (f : KV 4 → E) : Prop extends UniformZ w f where
  watches : ∀ a ∈ r, Arc (fun t => f (a t).2)

structure Warm (w : ℝ) (r : Probes) (g : Cloth K) : Prop
    extends Regular w r g, KSymM g where
  bound : Price 0 g
  dm_bound : Price 0 (dm g)
  det_neg : ∀ x, (g x).det < 0
  det_price : ∀ x, ExactPrice 0 (g x).det

structure Arena where
  probe : ℕ → Probes
  deep : ℕ → Set (KV 4)

/-! ### Requests of the wave load -/

abbrev ein (Λ : K) (g : Cloth K) : Cloth K := density Λ (vol g) g

section

variable [Request] [Design] [Forecast]

/-- Eligible for the wave program: regular and close to seed metric. -/
structure Eligible (d : Dial) (A : Arena) (seed : Cloth K) (i : ℕ)
    (g : Cloth K) : Prop extends Warm (d.width i) (A.probe i) g where
  close : Price (d.start - d.gain) (g - seed)

/-- We need the load itself symmetric and compactly supported.
`recovers` says locally the divergence of the load is cheaper than
the actual residual, which is key to the correction step. -/
structure RuleAt (d : Dial) (A : Arena) (seed : Cloth K) (Λ : K)
    (load : Cloth K → Cloth K) (i : ℕ) (g : Cloth K) : Prop
    extends Regular (d.width (i+1)) (A.probe (i+1)) (load g), KSymM (load g) where
  bound : Price (20 * d.gain) (load g)
  support : Function.support (load g) ⊆ shell 0.30
  lip : ∀ g', Eligible d A seed i g' →
    ∀ q ∈ Set.Icc (d.start - d.gain) (d.ask i), Price q (g - g') →
      Price (q + 3 * d.gain) (load g - load g')
  recovers : ∀ x ∈ A.deep i, x ∈ shell 0.30 →
    ∀ q ∈ Set.Icc (d.start - d.gain) (d.ask i),
      (∀ y ∈ disc (d.width (i+1)) x, Price q (ein Λ g y + load g y)) →
      Price (q + 20 * d.gain) (divDen g (load g) x)

def Rules (d : Dial) (A : Arena) (seed : Cloth K) (Λ : K)
    (load : Cloth K → Cloth K) : Prop :=
  ∀ i ≤ d.N, ∀ g, Eligible d A seed i g → RuleAt d A seed Λ load i g

end

/-! ### Motion neighborhoods -/

structure Extension (h : K) (r : Probes) (a : K → K × KV 4)
    (p : ℝ) (V : K → KV 4 → KV 4) : Prop
    extends Slide p (a 0).2 V where
  nonneg : 0 ≤ p
  patch : (a 0).2 ∈ kBelt → Patch h p (a 0).2
  center : ∀ t ∈ delta, (a t).2 = (a 0).2 + V t (a 0).2
  extend : ∀ y ∈ disc p (a 0).2, ∃ b ∈ r, ∀ t ∈ delta, (b t).2 = y + V t y

def Trackable (h : K) (r : Probes) : Prop :=
  ∀ a ∈ r, ∃ p V, Extension h r a p V

/-- Tracks even with the motion margin required if near the waste. -/
def TrackBasin (h : K) (r : Probes) (margin : ℝ)
    (W D : Set (KV 4)) : Prop :=
  ∀ a ∈ r, ∃ p V, Extension h r a p V ∧
    (Disjoint (disc p (a 0).2) W ∨
      margin ≤ p ∧ Disjoint (disc p (a 0).2) D ∧
        ∀ t ∈ delta, ∀ y ∈ disc p (a 0).2, Price (p + margin) (V t y))

/-! ### Terrain and channels -/

structure Mask (w : ℝ) (r : Probes) (c : KV 4 → K) : Prop
    extends Regular w r c where
  bound : Price 0 c
  time : ∀ t x, c (AxK.shiftT t x) = c x
  axial : ∀ z x, c (AxK.rot z x) = c x
  rev : ∀ x, c (AxK.rev x) = c x

def Stable (w : ℝ) (Z : Set (KV 4)) : Prop :=
  ∀ x ∈ Z, disc w x ⊆ Z

def shadowSet (W : Hy (Set (V 4))) : Set (KV 4) :=
  {x | ∃ y : Hy (V 4), Reads x y ∧ Ev (y ∈ W)}

section
variable [Request] [Design] [Forecast]

/-- A channel through the waste at step `i`. Its masks cut off toward
the waste; 1 in deeper regions. The outermost mask `c₀` is for use in
the reservation correction and the inner `c` for the actual source
correction. -/
structure Channel (d : Dial) (A : Arena) (h : K) (ground : Hy (Ground ℝ))
    (θ : Hy ℝ) (e : ℝ) (i : ℕ) where
  W : Hy (Set (V 4))
  D : Hy (Set (V 4))
  c₀ : KV 4 → K
  c : KV 4 → K
  basin : Ev (Basin ground.h θ W D)
  compact : Ev (W ⊆ rawShell 0.34)
  disk : Ev (Function.support ground.SD ⊆ D)
  disjoint : Disjoint (shadowSet W) (A.deep (i+1))
  outer : Mask (d.width (i+1)) (A.probe (i+1)) c₀
  inner : Mask (d.width (i+1)) (A.probe (i+1)) c
  vanishes : Function.support c₀ ⊆ A.deep i
  order : ∀ x, c x ≠ 0 → c₀ x = 1
  reaches : ∀ x ∈ shadowSet (fun [_] => (W : Set (V 4))ᶜ),
    ∀ y ∈ disc (d.width (i+1)) x, c y = 1
  track : TrackBasin h (A.probe (i+1)) (tieLoss * e) (shadowSet W) (shadowSet D)

/-- Here `h` is the zoom version of the thickness parameter in the
ground solution. `θ` is the clearance parameter (world scale; `e` its
price). -/
structure Terrain (d : Dial) (A : Arena) (h : K) (ground : Hy (Ground ℝ))
    (θ : Hy ℝ) (e : ℝ) : Prop where
  probes : ∀ i ≤ d.N, A.probe (i+1) ⊆ A.probe i
  track : ∀ i ≤ d.N + 1, Trackable h (A.probe i)
  stable : ∀ i ≤ d.N, Stable (d.width i) (A.deep i)
  channel : ∀ i < d.N, Nonempty (Channel d A h ground θ e i)

end

/-! ### Reservation -/

structure Reservation where
  fee : ℝ
  nominal : Cloth K
  ribbon : ℕ → Set (KV 4)

def Reservation.blank (fee : ℝ) : Reservation := ⟨fee, 0, fun _ => ∅⟩

/-- Spherical contraction toward the pole (we only use it within a cap). -/
def contract (u : K) (x : KV 4) : KV 4 :=
  let z := K.sqrt ((x 3)^2 + (1-u^2)*((x 1)^2 + (x 2)^2))
  ![x 0, u*x 1, u*x 2, if x 3 < 0 then -z else z]

/-- Where a relief valve is required: can cut off within the polar
cap, tapering only radially in the deep region. Motion tests through
the cap have to be compatible with radial contraction (in polar
coordinates). -/
structure Valve (w : ℝ) (r : Probes) (deep ribbon larger : Set (KV 4)) where
  c : KV 4 → K
  mask : Mask w r c
  support : Function.support c ⊆ larger
  cap : ∀ x, c x ≠ 0 → (2 : K) ≤ |x 3|
  full : ∀ x ∈ deep, x ∈ ribbon → c x = 1
  radial : ∀ x ∈ deep, ∃ z : K, ∀ j : Fin 3, Cal.D j.succ c x = z * x j.succ
  track : ∀ a ∈ r, (∃ t ∈ delta, c (a t).2 ≠ 0) →
    ∀ u ∈ Set.Icc (0 : K) 1, ∃ b ∈ r, ∀ t ∈ delta, (b t).2 = contract u (a t).2

variable [Request] [Design] [Forecast]

structure Reserved (d : Dial) (A : Arena) (seed : Cloth K)
    (R : Reservation) : Prop
    extends Regular (d.width 0) (A.probe 0) R.nominal, KSymM R.nominal where
  fee : d.start ≤ R.fee
  stable : ∀ i ≤ d.N, Stable (d.width i) (R.ribbon i)
  ribbon : ∀ i ≤ d.N, R.ribbon i ⊆ shell 0.30
  expands : ∀ i < d.N, R.ribbon i ⊆ R.ribbon (i+1)
  bound : Price R.fee R.nominal
  support : Function.support R.nominal ⊆ R.ribbon 0
  div : ∀ i < d.N, R.fee ≤ d.ask i + 2*d.gain →
    ∀ x ∈ A.deep i, Price (R.fee + 16*d.gain) (divDen seed R.nominal x)
  valve : ∀ i < d.N, R.fee + 10*d.gain < d.ask i →
    Nonempty (Valve (d.width (i+1)) (A.probe (i+1)) (A.deep i) (R.ribbon i) (R.ribbon (i+1)))

/-! ### Endpoint -/

structure Clear (G : Ground K) (Λ : K) (S g : Cloth K) (p : ℝ) : Prop where
  div : Price p (divDen g S)
  gauge : ∀ x ∈ shell 0.36, Price p (DeT.w g (KerrK.bl G.a) x - G.H x)
  ein_sub : ∀ x ∈ shell 0.36, Price p (ein Λ g x - S x)

/-- The conclusions read using the new source and its metric. `Clear`
and `ledger` together give the corresponding price through the belt
for Einstein density plus loads (lower the price to `goal` if needed).
-/
structure Session (d : Dial) (A : Arena) (seed : Cloth K)
    (G : Ground K) (Λ : K) (load : Cloth K → Cloth K)
    (R : Reservation) (S g : Cloth K) : Prop
    extends Eligible d A seed d.N g, Clear G Λ S g d.goal where
  source : Regular (d.width d.N) (A.probe d.N) S
  ledger : ∀ i ≤ d.N, ∀ x ∈ A.deep i, ∀ p ≤ d.ask i - 2*d.gain,
    (x ∈ R.ribbon d.N → p ≤ R.fee + 8*d.gain) →
      Price p (S x + load g x + R.nominal x)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Station
