module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastAdd
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.GliderBook
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.TallChance
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.WaveSpool

/-!
# The momentum table of an emission layout

Kinematic input to the wave solver. Records background, momentum and square
estimates on the relevant analytic hoods. In particular:

* for D-bearing labels, the frequency is enormous and the momentum very
  close (relatively) to the D direction, even allowing some cancellation
  among the D legs. If genuinely composite in D, it is uniformly virtual:
  relative square bounded away from zero on a scale much larger than
  inverse frequency.
* for E-bearing (no D), a single E carrier dominates due to disjointness
  and frequency size.
* mixed D with E or G, or E with G, are also virtual, via the cross
  term (unless composite in D, already handled). This mechanism also
  works for D with an independent glider-like momentum (`Mira`).

`Gateway.Usable` bundles layout and these kinematic facts.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide Spool
open scoped Matrix FastAdd

variable [Request] [Design] [Forecast] [Zoom]

namespace Chance
variable (c : Chance)

abbrev rock : Set Place := {z | Price c.flagFee z.2.1}

structure Stratum {V U : Type} [Reps V U] [Arcs V] [Prices V]
    (f : Place → V) : Prop where
  price {z} : z ∈ c.rock → Price 0 (f z)
  wide {z} : z ∈ c.rock → Hol f (Set.univ ×ˢ disc c.flagFee z.2)
  lifts : LiftsOn f c.rock
  deck {z y} : z ∈ c.rock → c.DeckY y → f (z + (0, 0, y)) = f z

structure Rock : Prop where
  gp : c.Stratum c.gp
  gp_inv : c.Stratum (fun z => (c.gp z)⁻¹)
  met : c.Stratum c.met
  met_inv : c.Stratum (fun z => (c.met z)⁻¹)
  vol : c.Stratum c.volume
  vol_inv : c.Stratum (fun z => (c.volume z)⁻¹)
  frame (d) : c.Stratum (fun z => Geo.frame (c.gp z) d)
  frame_inv (d) : c.Stratum (fun z => (Geo.frame (c.gp z) d)⁻¹)
  close {z} : z ∈ c.rock → Geo.Meridian.Close (c.gp z)
  det {z} : z ∈ c.rock → (c.gp z).det < 0
  pocket {z u} : z ∈ c.rock → tailXY u = z.2 → c.gp z = c.b.gPocket u

def square (P : Covector) (z : Place) : K :=
  P z ⬝ᵥ ((c.gp z)⁻¹ *ᵥ P z)

def gain (d : Bool) (P : Covector) (z : Place) : K :=
  P z ⬝ᵥ Geo.Meridian.counter (c.gp z) d

structure RigBase (d : Bool) (P : Covector) (q : ℝ) (z : Place) : Prop where
  gain : ExactPrice q (c.gain d P z)
  price : Price q (P z)
  headed : Price (0.3 * c.db)
    ((c.gain d P z)⁻¹ • P z - Geo.heading (c.gp z) d 0)
  dp (i) : Price (q - (if d then 0.098 else 0.03) * c.ω) (c.dp i P z)

abbrev Hfreq : ℝ := c.ω * ADS.c 25

/-- Price windows for D and E respectively. -/
abbrev dKeys := Set.Icc (-c.Hfreq) (-c.Hfreq + 0.075 * c.ω)
abbrev eKeys := Set.Icc (-c.ω - 0.41 * c.db) (-c.ω - 0.39 * c.db)

/-- Primary beam (or harmonic). -/
structure TrueBeam (P : Covector) (z : Place) : Prop extends
    c.RigBase true P (-c.Hfreq) z where
  null : c.square P z = 0
  fine (i) : Price (-c.Hfreq - 0.03 * c.ω) (c.dp i P z)

/-- Primary carrier (or harmonic). -/
structure TrueNote (P : Covector) (q : ℝ) (z : Place) : Prop extends
    c.RigBase false P q z where
  defect : Price (-1.0011 * c.ω) (c.square P z)
  axial : ExactPrice (q + 0.4 * c.db) (P z 1)
  radial : ExactPrice (q + c.db) (((c.gp z)⁻¹ *ᵥ P z) 2)

end Chance

namespace Kiosk
variable (k : Kiosk)

/-- Variant of the leading behavior of a glider momentum at a station. -/
structure Mira (i : k.Stop) (P : Pair → K4) : Prop where
  deck {y} : k.c.DeckY y → ∀ z, P (z + (0, y)) = P z
  wide (z) : Price (0.01 * k.c.ω) z.1 → Hol P (disc (0.02 * k.c.ω) z)
  price (z) : Price (0.01 * k.c.ω) z.1 → Price (-k.c.gleamFee) (mon k.c.ω • P z)
  focus {u} : k.c.Halo (k.xSlot i) (u 2) →
    ∃ q : K, ExactPrice 0 q ∧ Price (0.39 * k.c.ω)
      (mon k.c.ω • P (tailXY u) - q • k.c.apex u)

end Kiosk

def Register.Label.OneLeaf {r : Register} (ℓ : r.Label) : Prop :=
  ∃ l n, ℓ.D = Finsupp.single l n

namespace Gateway
variable (f : Gateway)

abbrev BeamStage (l : f.Leaf) (z : Place) : Prop :=
  f.road.tube l f.c.wall z.2
abbrev NoteStage (i : f.Carrier) (z : Place) : Prop :=
  (f.front i).Footprint f.c z.2
abbrev GlowStage (z : Place) : Prop := Price (0.01 * f.c.ω) z.2.1

/-- Stage for the mixed momentum estimates. -/
structure RigStage (ℓ : f.register.Label) (z : Place) : Prop where
  radial : Price (0.270 * f.c.ω) z.2.1
  live : f.road.LiveAt f.c.wall ℓ z.1.1 z.2.1 z.2.2

structure Solo (χ : Chirp) (ℓ : ℤ → f.register.Label)
    (z : Place) (S : Set Place) : Prop where
  bridge (n : ℤ) {u} : tailXY u = z.2 →
    f.road.momentum (ℓ n) z = n • χ.momentum f.c u
  wide (n) : Hol (f.road.momentum (ℓ n)) S
  deck (n) {y} : f.c.DeckY y →
    f.road.momentum (ℓ n) (z + (0, 0, y)) = f.road.momentum (ℓ n) z

structure RailsD (l : f.Leaf) (z : Place) : Prop extends
    f.Solo (f.arrow l).chirp (.beam l) z (f.road.hood .glow z) where
  beam {n} : n ≠ 0 → f.c.TrueBeam (f.road.momentum (.beam l n)) z
  ray (n) {u} : tailXY u = z.2 →
    f.road.momentum (.beam l n) z =
      f.road.tempo (.beam l n) • (f.arrow l).p f.c u

structure RailsE (i : f.Carrier) (q : ℝ) (z : Place) : Prop extends
    f.Solo (f.front i).chirp (.note i) z (Set.univ ×ˢ disc f.c.flagFee z.2) where
  note {n} : n ≠ 0 → f.c.TrueNote (f.road.momentum (.note i n)) q z
  ray (n) {u} : tailXY u = z.2 →
    f.road.momentum (.note i n) z =
      f.road.tempo (.note i n) • (f.front i).cone f.c u

structure RigSolo : Prop where
  beam {l z} : f.BeamStage l z → f.RailsD l z
  note (i) : ∃ q ∈ f.c.eKeys, ∀ z, f.NoteStage i z → f.RailsE i q z
  primary {z} : f.GlowStage z → ∀ j,
    f.Solo (f.g j) (.primary j) z (Set.univ ×ˢ disc (0.02 * f.c.ω) z.2)
  cross {τ z} : f.Cross τ z.2 →
    Price (-100 * f.c.ω)
      (∑ i : f.Leg, f.road.momentum (.beam (τ, i) 1) z)
  beam_lift : LiftsOn (fun p => f.road.momentum (.beam p.1 1) p.2)
    {p : f.Leaf × Place | f.BeamStage p.1 p.2}
  note_lift : LiftsOn (fun p => f.road.momentum (.note p.1 1) p.2)
    {p : f.Carrier × Place | f.NoteStage p.1 p.2}
  primary_lift : LiftsOn (fun p => f.road.momentum (.primary p.1 1) p.2)
    {p : f.Glider × Place | f.GlowStage p.2}

/-- Joint D estimates, also allowing families with variable lower momentum. -/
structure RigD (ℓ : f.register.Label) (z : Place)
    (C : Set Chance.Covector) (mixed : Prop) : Prop where
  base : ∃ q ∈ f.c.dKeys, (ℓ.OneLeaf → q = -f.c.Hfreq) ∧
    ∀ P ∈ C, ∀ x ∈ f.road.hood .glow z, f.c.RigBase true P q x
  virtual : ¬ ℓ.OneLeaf →
    ∃ s ≤ -2 * f.c.Hfreq + 0.402 * f.c.ω,
      ∀ P ∈ C, ∀ x ∈ f.road.hood .glow z, ExactPrice s (f.c.square P x)
  gap : mixed →
    ∃ s ≤ -f.c.Hfreq - 0.99 * f.c.ω,
      ∀ P ∈ C, ∀ x ∈ f.road.hood .glow z, ExactPrice s (f.c.square P x)
  diff {l n} : ℓ.D = Finsupp.single l n →
    ∀ P ∈ C, ∀ x ∈ f.road.hood .glow z,
      Price (-1.01 * f.c.ω) (P x - f.road.momentum (.beam l n) x)

def mirrors (ℓ : f.register.Label) (i : f.Stop) : Set Chance.Covector :=
  {P | ∃ A : Pair → K4, f.Mira i A ∧ P = f.road.momentum ℓ + A ∘ Prod.snd}

structure RigAt (ℓ : f.register.Label) (z : Place) : Prop where
  space : Hol (f.road.space ℓ) (f.road.cellXY .glow z.2)
  hol : Hol (f.road.momentum ℓ) (f.road.hood .glow z)
  deck {y} : f.c.DeckY y →
    f.road.momentum ℓ (z + (0, 0, y)) = f.road.momentum ℓ z
  diff : Price (-1.01 * f.c.ω)
    (f.road.momentum ℓ z - ℓ.D.dot (fun l => f.road.momentum (.beam l 1) z))
  d : ℓ.D ≠ 0 → f.RigD ℓ z {f.road.momentum ℓ} (ℓ.E ≠ 0 ∨ ℓ.G ≠ 0)
  mira : ℓ.D ≠ 0 → ℓ.E = 0 → ℓ.G = 0 → ∀ i, f.c.Halo (f.xSlot i) z.2.1 →
    f.RigD ℓ z (f.mirrors ℓ i) True
  e : ℓ.D = 0 → ℓ.E ≠ 0 →
    ∃ q ∈ f.c.eKeys, ∀ x ∈ f.road.hood .glow z,
      f.c.RigBase false (f.road.momentum ℓ) q x
  eg : ℓ.D = 0 → ℓ.E ≠ 0 → ℓ.G ≠ 0 →
    ∃ s ≤ -1.99 * f.c.ω, ∀ x ∈ f.road.hood .glow z,
      ExactPrice s (f.c.square (f.road.momentum ℓ) x)

structure Rig : Prop where
  rock : f.c.Rock
  solo : f.RigSolo
  here {ℓ z} : f.RigStage ℓ z → f.RigAt ℓ z
  lift : LiftsOn (Function.uncurry f.road.momentum) {p | f.RigStage p.1 p.2}

structure Usable : Prop where
  valid : f.c.Valid
  won : f.Won
  geometry : Glider.Geometry f
  rig : f.Rig

end Gateway

/-- Kinematic theory. -/
class Wave.Rivet [Request] [Design] [Forecast] [Zoom] : Prop where
  rig {f : Gateway} : f.c.Valid → f.Won → Glider.Geometry f → f.Rig

theorem Wave.usable [Wave.Rivet] {f : Gateway} (v : f.c.Valid) (w : f.Won)
    (g : Glider.Geometry f) : f.Usable := ⟨v, w, g, Wave.Rivet.rig v w g⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F
