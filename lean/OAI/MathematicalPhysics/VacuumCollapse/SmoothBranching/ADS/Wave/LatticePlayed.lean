module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeLedger
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeMotifGrid
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineFitTheory

/-!
# Slow chart behavior

Reflecting proof, cf. `ADS`, station mechanics and synthesis chapters.
Interfaces `PlayedAD` for consequences of slowness, including axisymmetry
after summation, and `GatherLaw` for converting desired moment responses into
desired per-motif radiation responses.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

variable [Request] [Design] [Block] [Loom]

section
variable {E : Type} [Arcs E]

/-- Arc reading the samples in a slow window (at the speed used
for the station equations). -/
abbrev Site.clock (i : Site) (f : Site → E) : K → E :=
  playArc slowRate (fun n => f (i.offset n))

variable [Loft] {i : Site} {f : Site → E}

theorem Slow.arc (h : Slow f) (hi : Loft.tilt i ≠ 0) :
    Arc (i.clock f) :=
  (h i hi).arc

theorem Slow.read (h : Slow f) (hi : Loft.tilt i ≠ 0) {n} (hn : IntK n)
    (h' : High (-slowRate) n) :
    i.clock f (mon slowRate * n) = f (i.offset n) :=
  (h i hi).samples _ hn h'

theorem Slow.read_zero (h : Slow f) (hi : Loft.tilt i ≠ 0) : i.clock f 0 = f i := by
  simpa only [mul_zero, Site.offset_zero] using h.read hi .zero .zero

end

open Motif

variable [Loft]

/-- Site canopy in the co-rotating frame. -/
def Site.hood (i : Site) : Canopy :=
  { Loft.tray i with frm := KS3.az (-i.spin) * (Loft.tray i).frm }

section
variable [Script]

namespace Site

/-- Consistency in a neighborhood of a nonvertical site. -/
structure Halo (i j : Site) : Prop where
  tilt_ne : Loft.tilt j ≠ 0
  tilt : Price (0.01 * Jj) (Loft.tilt j / Loft.tilt i - 1)
  ordinary : j ≠ 0
  wind : Loft.wind j = Loft.wind i
  hood : Canopy.Matched j.hood i.hood
  lo : Script.lo j = Script.lo i
  hi : Script.hi j = Script.hi i
  port : Script.port j = Script.port i
  copy : Motif.copy j = Motif.copy i

/-- Slow geometry at a nonvertical site. -/
structure Pane (i : Site) : Prop where
  ordinary : i ≠ 0
  far₁ : mon (-Jj + c 69) ≤ (i : K)
  far₂ : (i : K) + mon (-Jj + c 69) ≤ Loom.N

  tilt : PlaysAt (0.4 * Jj) i Loft.tilt
  beta : PlaysAt (0.4 * Jj) i Loft.beta
  mass : PlaysAt (0.4 * Jj) i Loft.o.σ

  halo {j : Site} : Price (-(0.4 * Jj)) ((j : K) - i) → Halo i j
  offset {n} : IntK n → High (-slowRate) n →
    ((i.offset n : Site) : K) = i + n ∧ Halo i (i.offset n)

  bank_clock {r p X} : r ∈ acres → Price p X →
    Bank.Fits Loft.tray false r X → SpinSlow X →
    ∀ t ∈ delta,
      let Y := i.clock (fun j => j.unturn (X j)) t
      Sheaf.Fits i.hood false r Y ∧ Price (p - c 40) Y

end Site
end

variable [Vapor]

section
variable [Through]

namespace Sh

/-- Consequences of slowness for chart maps. -/
structure Waft (x : Sh) : Prop where
  mass : Slow x.σ
  pot : Slow x.pot
  gap : Slow x.gap
  q : Slow x.q
  u : Slow x.u
  b : Slow x.b
  density : Slow (fun i => x.ρ i ∘ KS2.rotate (KS3.az i.spin))
  density_axial {i} : Loft.tilt i = 0 → KS2.Axial (x.ρ i)

  moment : x.moment.Axial
  copy {j} : j ∈ copyZ.set → KS2.Axial (intraAvgNC x.ρ j)
  angular {g} : KS2.Axial g → ∀ t, KS2.Axial (x.U g t) ∧ KS2.Axial (x.U' g t)
  angular_slow (g) : Slow (fun i => x.U g (x.q i)) ∧ Slow (fun i => x.U' g (x.q i))

  sin {i} : Loft.tilt i ≠ 0 → Low (c 70) (K.sin (x.q i))
  q_clock {i} : Loft.tilt i ≠ 0 →
    ∀ t ∈ delta, Price (0.69 * Jj) (i.clock x.q t - x.q i)
  u_clock {i} : Loft.tilt i ≠ 0 →
    ∀ t ∈ delta, Price (0.05 * Jj) (i.clock x.u t / x.u i - 1)

end Sh

variable [Script]

class PlayedAD : Prop where
  taper (i : Site) :
    PriceTilt (-c 70) (Script.t i) (Loft.tilt i) ∧
    PriceTilt (-c 70) (Loft.tilt i) (Script.t i)

  pane {i} : Loft.tilt i ≠ 0 → Site.Pane i

  q {i} : Loft.tilt i ≠ 0 → PlaysAt (0.4 * Jj) i Loft.o.q
  waft {r x} : Sh.Coast r x → x.Waft
  calm {r x} : Sh.Coast r x → Sh.Coast r x.calm

  copy_dot {r p v j} : r ∈ acres → Sh.Regular r p v → j ∈ copyZ.set →
    KS2.Axial (intraAvgNC v.dotρ j)

variable [PlayedAD]

theorem Sh.Coast.waft {r x} (hx : Sh.Coast r x) : x.Waft := PlayedAD.waft hx

theorem Sh.Coast.calm {r x} (hx : Sh.Coast r x) : Sh.Coast r x.calm := PlayedAD.calm hx

theorem PlayedAD.zones (i : Site) : Loft.tilt i = 0 ↔ Script.t i = 0 := by
  obtain ⟨h,g⟩ := taper i
  constructor
  · intro e
    rwa [e, priceTilt_zero_iff] at g
  · intro e
    rwa [e, priceTilt_zero_iff] at h

end

/-! ## From global to local targets -/

namespace Motif

def rimWidth : K := K.floor (Loom.R * mon (c 64))

/-- Enables staying away from the pole in the cotangent test. -/
def Rim (j : K) : Prop :=
  j < rimWidth ∨ Loom.R - rimWidth ≤ j

/-- Appropriate targets for each individual motif copy. Meeting these
target mean responses is sufficient to hit a desired moment variation,
to positive gain. -/
structure Gather (r : ℝ) (M : MomentVec) (Y : K → KS2 → K) : Prop where
  lifts : LiftsOn (fun p : K × KS2 => Y p.1 p.2) {p | p.1 ∈ copyZ.set}
  price {j} : j ∈ copyZ.set → Price (-10) (Y j)
  evenZ {j} : j ∈ copyZ.set → EvenZ0 r (Y j)
  axial {j} : j ∈ copyZ.set → M.Axial → KS2.Axial (Y j)
  rim {j} : j ∈ copyZ.set → Rim j → Y j = 0
  hit {r' ext v} : r' ∈ acres → Sh.Fits ext r' v → Price (-c 63) v →
    (∀ j ∈ copyZ.set, Price (c 61) (intraAvgNC v.dotρ j - Y j)) →
    let m : MomentVec := difZ (fun x : Sh => x.calm.moment) Loft.o v - M
    Price (2 * (c 60 : ℝ)) m.trig ∧
      ((∀ i : Site, i = 0 ∨ Rim (copy i) → v.X i = 0 ∧ v.lam i = 0) →
        Price (2 * (c 60 : ℝ)) m)

end Motif

class GatherLaw : Prop where
  gather {r M} : r ∈ acres → MomentVec.OK r M → Price 0 M → ∃ Y, Gather r M Y

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave
