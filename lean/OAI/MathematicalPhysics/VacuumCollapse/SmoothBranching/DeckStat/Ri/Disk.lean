module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Plane.Plane
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStatPlan
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Gamble
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F.Palette
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Hit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Rh.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Halo

/-!
# The disk condition for raw spacetime traces

Interface for the result of Ri (Ri1 trace theorem; Rh1 and Rh2.4).

We work on a particular pair of spacelike disks of the rendered echo
cylinder. For each we record *raw* data: periodic extensions with spatial
Sobolev weight applied to the zeroth-order metric increments. In addition
to the data themselves we need to carry:

* deterministic smooth fields (extensions of the effective data), and
  the prescribed covariance profile;
* a deterministic statistical program (a seed at a yet unspecified setting
  of its parameters);
* the realization condition **for the two disks at once**, given the cylinder
  metric and the noise.

Thus `Disk`: two tables, `Disk.Valid`: program and profile requirements
(including match to the effective data and brightness), and `Disk.Live`:
realizes. All in slab x coordinates.

For our modified geometry with the full bottom disks (including on the
future side), we must handle the auxiliary stress as well, compare Rf1.
So we also report the trace of the densitized auxiliary stress; this doesn't
require an additional profile since it's given by the trace itself up to a
remainder.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open Micro Stat Ultra Stat.Rf

open Bichar

/-! ## Raw states and extensions -/

/-- Slots of the Fourier state. True = weighted value. We keep the
full (redundant) matrix entries. Also padding out the state for later use. -/
abbrev RawIx := (Bool × Fin 4 × Fin 4) ⊕ (Bool × Fin 3 × Fin 3)

abbrev Report := FSeq 3 RawIx

/-- Unweighted value in physical space. -/
def reported (y : Report) (x : V 3) : Mat 4 4 :=
  Matrix.of fun i j => (synth (weightOp (sob (-1)) (pr (.inl (true,i,j)) y)) x).re

/-- Time derivative in physical space. -/
def reportedDt (y : Report) (x : V 3) : Mat 4 4 :=
  Matrix.of fun i j => (synth (pr (.inl (false,i,j)) y) x).re

/-- From a densitized contravariant to a covariant stress. -/
def lower (G S : Mat 4 4) : Mat 4 4 :=
  (Real.sqrt |G.det|)⁻¹ • (G * S * G)

/-- We vouch for exact agreement with the original cut through here. -/
def region (P : Plan) (x : V 3) : Prop :=
  P.ρ x ≤ 4 * P.D

structure Fields where
  /-- Macro metric. -/
  base0 : Rh.Stage (Mat 4 4)
  /-- Its time derivative. -/
  base1 : Rh.Stage (Mat 4 4)
  stress0 : Rh.Stage (Mat 4 4)
  respond : Rh.Stage (Mat 4 4 →L[ℝ] Mat 4 4)

namespace Fields

/-- Macro parts are smooth with sharp bounds, not High-Frequency. -/
structure Good (bkg : Fields) (P : Hy Plan) (ℓ : Hy ℝ)
    (g : Hy Met) (b : Hy Glow) (i : Side) : Prop where
  base0 : Rh.Macro bkg.base0 1
  base1 : Rh.Macro bkg.base1 1
  stress0 : Rh.Macro bkg.stress0 1
  respond : Rh.Macro bkg.respond 1
  sliced : Ev (∀ x, Sliced (bkg.base0 x))
  halo (x : Hy (V 3)) : Halo 2 {G | Sliced G} (bkg.base0 x)
  symm : Ev (∀ x, (bkg.base1 x).IsSymm)
  metric : Ev (∀ x, region P x → P.cutMetric ℓ i g (tx 0 x) = bkg.base0 x)
  dt : Ev (∀ x, region P x → pd 0 (P.cutMetric ℓ i g) (tx 0 x) = bkg.base1 x)
  defect : Ev (∀ x, region P x →
    P.cutMetric ℓ i (cylDefect g b) (tx 0 x) = lower (bkg.base0 x) (bkg.stress0 x))

end Fields

/-! ## Covariance of raw data -/

open Stat.Rf.F

structure Plate extends Fields where
  ink : Hy Ink
  long : Hy F.Long

open CEFE.Wave

/-- Profile per column in internal screen coordinates of the canonical
coframe. `l` specifies the gauge by its longitudinal coframe component.
Value slot includes the spatial weight. Frequency `η` is scaled. -/
def rawMode (G : Mat 4 4) (η : V 3) (l : F.LongValue) (v : Pol) : RawIx → ℂ :=
  let h := Plane.mode G η v (l (tt (Plane.normal (sliceMetric G) η) v))
  fun
    | .inl (val,i,j) =>
      if val then rad η * (h i j : ℂ) else Complex.I * wav G η 0 * h i j
    | .inr _ => 0

def rawLift (G : Mat 4 4) (η : V 3) (l : F.LongValue) :
    Matrix RawIx (Fin 3 × Fin 3) ℂ :=
  Matrix.of fun i j => rawMode G η l (polUnit j) i

def rawDay (N : ℝ) (g : V 3 → Mat 4 4) (l : F.Long) (d : Ink) :
    MSym 3 RawIx RawIx :=
  fun (x,ξ) =>
    let η := N⁻¹ • ξ
    let A := rawLift (g x) η (l (x,η))
    F.price (sliceCoframe (g x)) η (d x η) • (A * Aᴴ)

/-- Both-sign raw symbol at actual spatial frequency. -/
def rawSymbol (N : ℝ) (g : V 3 → Mat 4 4) (l : F.Long) (d : Ink) :
    MSym 3 RawIx RawIx :=
  let q := rawDay N g l d
  fun (x,ξ) => q (x,ξ) + (q (x,-ξ)).map (starRingEnd ℂ)

/-- Brightness of the cylinder in coordinates of the disk. -/
def onDisk (P : Plan) (ℓ : ℝ) (g : Met) (b : Glow) (i : Side) (z : PS 3) : ℝ :=
  b (P.cut ℓ i (tx 0 z.1)) (P.cutCross ℓ i g (tx 0 z.1) z.2)

variable [Freq]
local notation "N" => Freq.N

namespace Plate

def spec (d : Plate) : Hy (MSym 3 RawIx RawIx) :=
  rawSymbol N d.base0 d.long d.ink

/-- Deterministic conditions (no seeds). -/
structure Good (d : Plate) (P : Hy Plan) (ℓ : Hy ℝ)
    (g : Hy Met) (b : Hy Glow) (i : Side) : Prop
    extends fields : d.toFields.Good P ℓ g b i where
  ink : Ink.Good d.ink
  long : F.LongGood d.long
  rapid : RapidSym 0 d.spec
  paint (z : Hy (PS 3)) : Ev (rad z.2 = 1) → Ev (region P z.1) →
    AllJetAt sharp N⁻¹ (fun y => Ink.bright d.ink y - onDisk P ℓ g b i y) z

/-- The charts differ by time reversal. The internal time component is
also reversed. Required only on the overlap region in the common leg. -/
def Common (P : Hy Plan) (d : Side → Plate) : Prop :=
  Ev (∀ x, P.ρ x ∈ Set.Icc P.D P.R → ∀ ξ, ξ ≠ 0 → ∀ v,
    (d .future).long (x,ξ) v = -resize (-1) 1 ((d .past).long (x,-ξ) v))

end Plate

/-! ## Remainder and stress -/

/-- Report the traces of a metric on a disk, and include its stress trace. -/
structure Records (bkg : Fields) (P : Hy Plan) (ℓ : Hy ℝ)
    (g₁ : Hy Met) (i : Side) (y : Hy Report) : Prop where
  pad : Ev (∀ j, pr (.inr j) y = 0)
  symm : Ev (∀ x, (reported y x).IsSymm ∧ (reportedDt y x).IsSymm)
  metric : Ev (∀ x, region P x →
    P.cutMetric ℓ i g₁ (tx 0 x) = bkg.base0 x + reported y x)
  dt : Ev (∀ x, region P x →
    pd 0 (P.cutMetric ℓ i g₁) (tx 0 x) = bkg.base1 x + reportedDt y x)
  stress : ∃ r : Rh.Stage (Mat 4 4),
    Rh.Active r 1 ∧ Rh.Sob subpow.Little 0.505 r N⁻¹ ∧
    Ev (∀ x, region P x →
      P.cutMetric ℓ i (Coord.einstein g₁) (tx 0 x) =
        lower (bkg.base0 x + reported y x)
          (bkg.stress0 x + bkg.respond x (reported y x) + r x))

/-! ## Program and realization -/

/-- The leading and single-slot columns don't touch the fresh noise. -/
def Reserves (ω : Family Dice) (F : Family (Blocks RawIx NoiseSlot)) : Prop :=
  Ev (∀ k : NoiseSlot, k.1 = true → F .a k = 0 ∧ hSingle ω F k = 0)

structure Table extends Plate where
  Param : Hy Type
  test : Testable Param
  seed : Family (Param → Blocks RawIx NoiseSlot)

namespace Table

structure Good (d : Table) (P : Hy Plan) (ℓ : Hy ℝ)
    (g : Hy Met) (b : Hy Glow) (i : Side) : Prop
    extends plate : d.toPlate.Good P ℓ g b i where
  seed : Seed d.seed

def Hit (d : Table) (P : Hy Plan) (ℓ : Hy ℝ)
    (i : Side) (ω : Family Dice) (g₁ : Hy Met) : Prop :=
  ∃ (p : Family d.Param) (y : Hy Report),
    Passed d.spec ω (d.seed p) ∧ Reserves ω (d.seed p) ∧
    Active y ∧ Ev (vflipConj y = y) ∧
    RBall subpow.Little (vsob 0.505) (y - value ω (d.seed p)) N⁻¹ ∧
    Records d.toFields P ℓ g₁ i y

end Table

/-- Both programs before seeing noise. -/
abbrev Disk := Side → Table

namespace Disk

structure Valid (d : Disk) (P : Hy Plan) (ℓ : Hy ℝ) (g : Hy Met) (b : Hy Glow) : Prop where
  clean (n : ℕ) : Ev (P.Clean n ℓ g)
  good (i : Side) : (d i).Good P ℓ g b i
  common : Plate.Common P (fun i => (d i).toPlate)

structure Live (d : Disk) (P : Hy Plan) (ℓ : Hy ℝ) (zone : Hy (Set (V 4)))
    (ω : Family Dice) (g₁ : Hy Met) : Prop where
  clean (n : ℕ) : Ev (P.Clean n ℓ g₁)
  vacuum : Ev (∀ z, z ≠ 0 → z ∈ zone → Coord.einstein g₁ z = 0)
  hit (i : Side) : (d i).Hit P ℓ i ω g₁

end Disk

/-- Ability to find successful raw traces at arbitrarily small
(but still sharp-scale) offsets from the planned disk. -/
def Fork (g : Hy Met) (b : Hy Glow) (h : Family (Dice → Met)) : Prop :=
  ∀ (P : Hy Plan) (τ : Hy ℝ), Std 2 P → Std 2 τ → Ev (0 < τ) →
    Huge 1 P.B → Ev (20 * P.D < P.R) →
    ∃ (ℓ : Hy ℝ) (d : Disk),
      Ev (|ℓ| ≤ τ) ∧ d.Valid P ℓ g b ∧
      ∃ᶠ (ω : Family Dice) in odds, ∀ zone : Hy (Set (V 4)),
        Ev (∀ z, z ≠ 0 → z ∈ zone → Coord.einstein (h ω) z = 0) →
        d.Live P ℓ zone ω (h ω)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri
