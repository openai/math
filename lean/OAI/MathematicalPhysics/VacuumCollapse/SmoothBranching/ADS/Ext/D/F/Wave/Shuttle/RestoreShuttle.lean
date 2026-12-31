module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.WavePacket

/-!
# Shuttling between the station and the WKB studio

Here is the interface for collecting the nonempty Fourier slots of
a density from the Cartesian calculation, posing lane problems on
the cylinder, and reassembling into Cartesian packets. Cf. ADS demit.
`gather` reads all the bands and applies a taper backwards (no taper
where the equations are needed); `play` writes solutions or density
packets on these slots.

Key requirements are the two sorts of widths: exponential-scale
analytic dependence for the whole packet in Cartesian coordinates,
and much stronger analyticity of its frequency envelopes after phase
removal. Also liftability jointly in the label and/or control angles.
The interface includes geometric comparison of Fourier projections on
the cylinder and in the sky.

See `Stock` (all nonempty lanes), `Packet` (Cartesian).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Wave.Shuttle

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide Spool Pict
open scoped Matrix ComplexConjugate FastAdd

variable [Request] [Design] [Forecast] [Zoom]

open Classical

inductive Side where | cov | den

def fwd (s : Side) (b : Ann K) : K4 → KM → KM :=
  match s with
  | .cov => Pouch.cov b
  | .den => Pouch.den b

def pull (s : Side) (b : Ann K) : MF → MF :=
  match s with
  | .cov => Pouch.pull b
  | .den => Pouch.pullDen b

def read (s : Side) (f : Gateway) : TLine → K → Cyl → KM :=
  match s with
  | .cov => Wave.cov f
  | .den => Wave.den f

abbrev Car := K → Glider.GLine
abbrev Fleet (f : Gateway) := f.register.Label → Car

variable (f : Gateway)

def proj (F : TLine) (ℓ : f.register.Label) (t θ : K) (a : Sky) : MF :=
  fun X => Matrix.of fun i j =>
    f.road.proj (Sweep.slice (component F i j) t) ℓ (θ, a, X)

/-- Nonempty slots. -/
def slots : Set f.register.Label := {ℓ | f.road.Tickets ℓ ∧ ℓ ≠ 0}

/-- Gather from a packet to a lane family (density). -/
def gather (F : TLine) : Fleet f :=
  fun ℓ t p => if mid p ∈ f.c.box then
    let a := f.c.emit.neg p.2.2
    Frame.switch (-a) (-(a / 2)) p.2.1 • f.road.band ℓ (den f F t) p
  else 0

def convoy (G : Fleet f) (t : K) (z : Cyl) : KM :=
  ∑ ℓ ∈ (f.road.roll z.2.2).erase 0, f.road.stage ℓ (G ℓ t) z

/-- Write a packet from a lane family (metric or density).
Choose to realize the pullback everywhere on the pocket band.
On the stated data this is possible; see the `played` guarantee. -/
def play (s : Side) (G : Fleet f) : TLine :=
  fun k X => if X ∈ f.c.emit.work then Classical.epsilon fun m =>
    ∀ u ∈ f.c.b.pocketBand, f.c.b.pocketChart u = X →
      fwd s f.c.b u m =
        convoy f G (ctrl k) (Spool.eval f.c (headKey k) (Pict.sky k) u)
  else 0

/-- Fit lane for the chamber calculation. -/
structure Fit (n : ℕ) (ℓ : f.register.Label) (g : Car) : Prop where
  lane (t) : Glider.OnLane f n ℓ (g t)
  dorm (t p) : g t p ≠ 0 → f.road.Dorm ℓ p.2.1
  ctrl (t p) : Hol (fun r => g r p) (disc 0 t)

/-- Lane family over the ticket, excluding the empty slot. -/
structure Stock (n : ℕ) (G : Fleet f) : Prop where
  fit {ℓ} : ℓ ∈ slots f → Fit f n ℓ (G ℓ)
  lifts : LiftsOn (fun x : _ × K × Place => G x.1 x.2.1 x.2.2) (slots f ×ˢ Set.univ)

def Mates (G H : Fleet f) : Prop :=
  ∀ ℓ ∈ slots f, ∀ t, H (-ℓ) t = ED.barLane (G ℓ t)

/-- Guarantee for writing one fleet. -/
structure Played (n : ℕ) (s : Side) (G : Fleet f) : Prop where
  packet : Packet f n (play f s G)
  width : Width f.c.F75 (play f s G)
  pull_eq (t θ a u) : u ∈ f.c.b.pocketBand →
    pull s f.c.b (play f s G (pack t θ a)) u =
      convoy f G t (Spool.eval f.c θ a u)
  read_eq (t z) : mid z.2.2 ∈ f.c.b.pocketBand →
    read s f (play f s G) t z = convoy f G t z
  band {ℓ} : ℓ ∈ slots f → ∀ t p, mid p ∈ f.c.b.pocketBand →
    f.road.band ℓ (read s f (play f s G) t) p = G ℓ t p
  empty (t p) : mid p ∈ f.c.b.pocketBand →
    f.road.band 0 (read s f (play f s G) t) p = 0
  price {r} : (∀ ℓ ∈ slots f, Price r (G ℓ)) → Price (r - f.c.ω) (play f s G)

/-- Guarantee for reading one packet. -/
structure Gathered (n : ℕ) (F : TLine) : Prop extends Stock f n (gather f F) where
  band {ℓ} : ℓ ∈ slots f → ∀ t p, f.c.Bed p.2.1 → 0 ≤ p.2.1 →
    gather f F ℓ t p = f.road.band ℓ (den f F t) p
  price {r} : Price r F → ∀ ℓ ∈ slots f, Price (r - f.c.ω) (gather f F ℓ)

structure Whole : Prop where
  eval {F} : Sync f.c.emit F → ∀ s t θ a u, u ∈ f.c.b.pocketBand →
    pull s f.c.b (F (pack t θ a)) u = read s f F t (Spool.eval f.c θ a u)
  band {n F} : Sync f.c.emit F → (∀ i j, Weft f n (component F i j)) →
    ∀ s t θ a u, u ∈ f.c.box → ∀ ℓ,
    pull s f.c.b (proj f F ℓ t θ a) u =
      f.road.stage ℓ (f.road.band ℓ (read s f F t)) (Spool.eval f.c θ a u)
  bench {n F} : Sync f.c.emit F → (∀ i j, Weft f n (component F i j)) →
    n ≤ f.c.wall → ∀ s t, f.Tunes n (read s f F t)
  gathered {n F} : n ≤ f.c.wall → Packet f n F → Gathered f n F
  gather_mates {n F G} : n ≤ f.c.wall → Packet f n F → Packet f n G →
    Pict.Pair F G → Mates f (gather f F) (gather f G)
  played {n G} : n ≤ f.c.wall → Stock f n G → ∀ s, Played f n s G
  play_pair {n G H} : n ≤ f.c.wall → Stock f n G → Stock f n H → Mates f G H →
    ∀ s, Pict.Pair (play f s G) (play f s H)

class Theory [Request] [Design] [Forecast] [Zoom] : Prop where
  whole {f : Gateway} : f.Usable → Whole f

export Theory (whole)

/-! ## Locality in the control parameter -/

theorem gather_congr {F F' : TLine} {t t' : K}
    (h : ∀ θ a, F (pack t θ a) = F' (pack t' θ a)) (ℓ : f.register.Label) :
    gather f F ℓ t = gather f F' ℓ t' := by
  have e : den f F t = den f F' t' := by funext z; rw [den, den, h]
  unfold gather
  rw [e]

theorem play_congr {G G' : Fleet f} {t t' : K} (h : ∀ ℓ, G ℓ t = G' ℓ t') (s θ a) :
    play f s G (pack t θ a) = play f s G' (pack t' θ a) := by
  have e : convoy f G (ctrl (pack t θ a)) = convoy f G' (ctrl (pack t' θ a)) := by
    change convoy f G t = convoy f G' t'
    funext z; simp only [convoy, h]
  unfold play
  rw [e]; rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Wave.Shuttle
