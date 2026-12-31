module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerBudgetsAndTransport
public import OAI.Analysis.AsymptoticField.Integer
public import OAI.Analysis.AsymptoticField.SmoothRepresentative.Open
public import OAI.Analysis.AsymptoticField.PlanarIsometry.Basic
import OAI.Analysis.AsymptoticField.Matrix
import OAI.Analysis.AsymptoticField.Derivative

/-!
# Straight material cores

Cf. Paper II A19, Prop. Material cores. `Garden` gives the bands and
profiles on all of Cartesian straight-label space. Mark thresholds:
* `1`, covers leading vorticity;
* `4`, inner core, string weight identically one;
* `6`, covers weight and first variation;
* `8`, recommended outer band;
* `9`, open carrier of motion; formula for tangent valid throughout.

We start with painted material bands at ignition in torus
coordinates. Separately we have an unwrapping into straight labels
(at parking). The aim is to reconcile these: carry the torus
markings to parking, read them off in straight labels, then use the
resulting Garden for the whole motion.

The single global mark lets one insert intermediate collars freely.
For connectivity with margins, we include a smooth map of the
cube covering each open band, staying within the closed band.
We can also exhibit the actual torus-slab
structure (`Layout`).
-/

open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SmoothRepresentative OAI.Analysis.AsymptoticField.Stress
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Material

open Set Analysis.AsymptoticField Metric Filter
open scoped Topology

variable [Scale]

/-! ## Torus coordinates

An embedded torus chart as in A4. We only need the chart
where the tangent field is nonzero, though it should extend well
beyond the support of the stress and of the leading vorticity.
-/

section

/-- Band format shared by a family of charts. -/
structure Thread where
  lo : 𝓡
  hi : 𝓡
  period : 𝓡
  ρ : 𝓡 → 𝓡

namespace Thread

variable (d : Thread)

/-- Slab, unwrapped. -/
def slab : Set AsymptoticVector3 := {q | q 2 ∈ Ioo d.lo d.hi}

def below (s : 𝓡) : Set AsymptoticVector3 := {q ∈ d.slab | d.ρ (q 2) < s}

structure Deck (x : AsymptoticVector3) : Prop where
  meridian : x 0 / d.period ∈ cInt
  angle : x 1 / (2 * cpi) ∈ cInt
  vertical : x 2 = 0

end Thread

variable (A : ℝ) (d : Thread)

/-- `A`: coarse sharp-norm cost. -/
structure Graded : Prop where
  large : 1 ≤ A
  puncture : (d.below 1).Nonempty
  positive : 0 < d.period
  lo : ‖d.lo‖ ≤ A
  hi : ‖d.hi‖ ≤ A
  period : ‖d.period‖ ≤ A
  reg : Regular d.ρ
  jet (z) : JetBound (closedBall 0 A⁻¹) d.ρ z A
  range (z) : d.ρ z ∈ Icc 0 9
  connected (s) : {z | d.ρ z < s}.OrdConnected
  buffer : ∃ a ∈ Ioo d.lo d.hi, ∃ b ∈ Ioo d.lo d.hi,
    ∀ z, d.ρ z < 9 → z ∈ Icc a b

/-- Embedded torus chart. -/
structure Wrap (Z : AsymptoticVector3 → AsymptoticVector3) : Prop extends Graded A d where
  regular : RegularOn Z d.slab
  price : ∀ q ∈ d.slab, JetBound (closedBall 0 A⁻¹) Z q A
  det : ∀ q ∈ d.slab, A⁻¹ ≤ ‖(jacobianWithin univ Z q).det‖
  embedded : ∀ x ∈ d.slab, ∀ y ∈ d.slab, Z x = Z y ↔ d.Deck (x - y)

/-- At ignition (`s`), as also desired on other slices. -/
structure Flash (Z : AsymptoticVector3 → AsymptoticVector3) (L : Vortex) (s : 𝓡) : Prop
    extends Wrap A d Z where
  tangent : ∀ q ∈ d.slab, (L.base s).W (Z q) = dirDerivWithin univ (asymptoticUnitVec 1) Z q
  core : ∀ q ∈ d.below 4, (L.base s).a (Z q) = 1
  a_range (x) : (L.base s).a x ∈ Icc 0 1
  stripes : ∀ q ∈ d.slab, ∀ q' ∈ d.slab, q 2 = q' 2 →
    (L.base s).a (Z q) = (L.base s).a (Z q')
  spark : {x | L.Spark s x} ⊆ Z '' d.below 6
  vorticity : Function.support (L.base s).ω ⊆ Z '' d.below 1

end

/-! ## Parking chart

Pulled back to straight labels, the tangent field and vorticity are
pseudovectors for the orthogonal action (so angular), and orientation
is fixed on the active part of the layer.
-/

section
open scoped Matrix

def pull (Y : AsymptoticVector3 → AsymptoticVector3)
    (f : AsymptoticVector3 → AsymptoticVector3) (x : AsymptoticVector3) : AsymptoticVector3 :=
  (jacobianWithin univ Y x)⁻¹ *ᵥ f (Y x)

def Signed (S : Set AsymptoticVector3) (w : AsymptoticVector3 → AsymptoticVector3) : Prop :=
  ∀ (g : O2), ∀ x ∈ S, w (g.act x) = g.sign • g.act (w x)

structure Straight (A : ℝ) (S : Set AsymptoticVector3)
    (Y : AsymptoticVector3 → AsymptoticVector3) (f : Raw) : Prop where
  region : OpenRep S
  maps (g : O2) : MapsTo g.act S S
  regular : RegularOn Y S
  inj : InjOn Y S
  det : ∀ x ∈ S, (jacobianWithin univ Y x).det = 1
  cover : Function.support f.W ⊆ Y '' S
  tangent : Signed S (pull Y f.W)
  vort : Signed S (pull Y f.ω)
  orient : ∀ x ∈ S, f.a (Y x) ≠ 0 → pull Y f.W x = O2.spin x
  price : ∀ x ∈ S, f.W (Y x) ≠ 0 →
    ‖x‖ ≤ A ∧ JetBound (closedBall 0 A⁻¹) Y x A

end

/-! ## Straight label space and its bands -/

/-- Paint in straight labels. -/
structure Garden where
  mark : AsymptoticVector3 → 𝓡
  /-- Root weight. -/
  a : AsymptoticVector3 → 𝓡
  /-- Coefficient of leading vorticity. -/
  b : AsymptoticVector3 → 𝓡

def Garden.band (G : Garden) (r : 𝓡) : Set AsymptoticVector3 := {x | G.mark x < r}

/-- A scalar profile with the coarse bound `A`. -/
structure Radial (A : ℝ) (f : AsymptoticVector3 → 𝓡) : Prop where
  reg : Regular f
  circular (g : O2) (x) : f (g.act x) = f x
  jet (x) : JetBound (closedBall 0 A⁻¹) f x A

structure GardenLaw (A : ℝ) (G : Garden) : Prop where
  large : 1 ≤ A
  marker : Radial A G.mark
  weight : Radial A G.a
  profile : Radial A G.b
  marks (x) : G.mark x ∈ Icc 0 9
  puncture : (G.band 1).Nonempty
  bounded : ∀ x ∈ G.band 9, ‖x‖ ≤ A
  axis : ∀ x ∈ G.band 9, A⁻¹ ≤ ‖O2.spin x‖
  range (x) : G.a x ∈ Icc 0 1
  core : ∀ x ∈ G.band 4, G.a x = 1
  weight_support : Function.support G.a ⊆ G.band 6
  profile_support : Function.support G.b ⊆ G.band 1
  corridor : ∀ r ∈ Ico 1 9, ∃ f : AsymptoticVector3 → AsymptoticVector3, Regular f ∧
    (∀ x, JetBound (closedBall 0 A⁻¹) f x A) ∧
    G.band r ⊆ f '' Icc (-1) 1 ∧ f '' Icc (-1) 1 ⊆ {x | G.mark x ≤ r}

/-- Torus chart compatible with the marker. -/
structure Layout (A : ℝ) (G : Garden) (d : Thread) (Z : AsymptoticVector3 → AsymptoticVector3) : Prop
    extends Wrap A d Z where
  level : ∀ q ∈ d.slab, G.mark (Z q) = d.ρ (q 2)
  covers : G.band 9 ⊆ Z '' d.slab
  spin : ∀ q ∈ d.slab, dirDerivWithin univ (asymptoticUnitVec 1) Z q = O2.spin (Z q)
  elevation : ∃ f, Radial A f ∧ ∀ q ∈ d.below 8.5, f (Z q) = q 2

lemma Garden.band_mono (G : Garden) {r s} (hr : r ≤ s) : G.band r ⊆ G.band s :=
  fun _ hx => lt_of_lt_of_le hx hr

lemma GardenLaw.open_band {G : Garden} {A} (h : GardenLaw A G) (r) : OpenRep (G.band r) :=
  (OpenRep.Iio r).preimage h.marker.reg.ni

/-! ## Carriage -/

section

/-- Snapshot criterion including spark support for carrying. -/
structure Planted (G : Garden) (L : Vortex) (s : 𝓡)
    (Y : AsymptoticVector3 → AsymptoticVector3) : Prop where
  inj : InjOn Y (G.band 9)
  det : ∀ x ∈ G.band 9, (jacobianWithin univ Y x).det = 1
  live : ∀ x ∈ G.band 9, (L.base s).W (Y x) ≠ 0
  tangent : ∀ x ∈ G.band 9, (L.base s).W (Y x) = dirDerivWithin univ (O2.spin x) Y x
  weight : ∀ x ∈ G.band 9, (L.base s).a (Y x) = G.a x
  vort : ∀ x ∈ G.band 9, (L.base s).ω (Y x) = G.b x • (L.base s).W (Y x)
  spark : {x | L.Spark s x} ⊆ Y '' G.band 6
  vort_support : Function.support (L.base s).ω ⊆ Y '' G.band 1

variable {G : Garden} {L M : Vortex} {s : 𝓡} {Y Z : AsymptoticVector3 → AsymptoticVector3}

lemma Planted.weight_support (h : Planted G L s Y) :
    Function.support (L.base s).a ⊆ Y '' G.band 6 :=
  fun _ hx => h.spark (Vortex.spark_of_a hx)

lemma Planted.var_support (h : Planted G L s Y) :
    Function.support (L.omega1 s) ⊆ Y '' G.band 6 :=
  fun _ hx => h.spark (Vortex.spark_of_omega1 hx)

lemma Planted.congr (h : Planted G M s Y) (o : IsOpen (G.band 9))
    (g : ∀ᶠ σ in 𝓝 0, L (s, σ) = M (s, σ)) (e : EqOn Z Y (G.band 9)) :
    Planted G L s Z := by
  have n {x} (hx : x ∈ G.band 9) : Z =ᶠ[𝓝 x] Y :=
    eventually_of_mem (o.mem_nhds hx) fun _ hx => e hx
  have im {r} (hr : r ≤ 9) := (e.mono (G.band_mono hr)).image_eq
  have b : L.base s = M.base s := g.self_of_nhds
  exact {
    inj := h.inj.congr e.symm
    det _ hx := by rw [jacobianWithin_congr (n hx), h.det _ hx]
    live _ hx := by rw [b, e hx]; exact h.live _ hx
    tangent _ hx := by rw [b, e hx, dirDerivWithin_congr_near (n hx), h.tangent _ hx]
    weight _ hx := by rw [b, e hx, h.weight _ hx]
    vort _ hx := by rw [b, e hx, h.vort _ hx]
    spark := by
      rw [im (by norm_num)]
      exact fun _ hx => h.spark (Vortex.Spark.congr hx g)
    vort_support := by rw [im (by norm_num), b]; exact h.vort_support
  }

end

/-- Motion in straight coordinates. `v` is the incident. -/
structure Motion (G : Garden) (I : Set 𝓡) (L : Vortex)
    (v : 𝓡 → AsymptoticVector3 → AsymptoticVector3)
      (Y : 𝓡 × AsymptoticVector3 → AsymptoticVector3) : Prop where
  reg : RegularOn Y (I ×ˢ G.band 9)
  speed : ∀ s ∈ I, ∀ x ∈ G.band 9,
    dirDerivWithin univ (1, 0) Y (s, x) = (L.base s).vel (v s) 1 (Y (s, x))
  slice : ∀ s ∈ I, Planted G L s (fun x => Y (s, x))

end HarmonicTransfer.Material

end

end OAI.MathematicalPhysics.NavierStokes
