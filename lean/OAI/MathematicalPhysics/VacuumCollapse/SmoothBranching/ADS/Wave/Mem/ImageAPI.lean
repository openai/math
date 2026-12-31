module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.CellSolGlass
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Release
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MemToneWhisk
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MemImageForm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Seat
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Angle.MemDensPair

/-!
# Image of a cell

Reflecting proof. Ordinary membranes (ADS hcell, iprice). Compare actual
angular fields to leading portraits in band coordinates. Include the response
to an insertion (possibly activating the satellite), a tilt correction to the
portraits themselves, and analyticity along tuning curves even at scales where
one would not assert analyticity of the physical wave. Read angular momentum
by energy with an error nearly of packet width.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Angle
open scoped Matrix

variable [Request] [Design] [Block] [Loom]

/-- Effective price in an image difference containing a longitude derivative. -/
def Meter.B (M : Meter) : ℝ := min M.L (M.sig + M.r - (1 - a₀))

/-- Error between angular fields and their leading approximations,
and a further precision accessed by a tilt correction. -/
structure ImageEstimate (M : Meter) (a p t : K → K → K) : Prop where
  val : Price (M.D - 40 * M.H) (a - p)
  lip (y φ h) : Price (M.B - 40 * M.H) (((a-p) y (φ+h) - (a-p) y φ) / h)
  tilt : Price (M.R - 40 * M.H) (a - p - t)

def Stem.bodyΩ (s : Stem) : Fin 3 → K :=
  (KS3.rotate s.can.frm)ᵀ *ᵥ s.Ω

/-- Extra longitudinal regularity at a color, with larger width than typical for the cell. -/
structure Vars.Blur (z : Vars) (i : Clr) (p : ℝ) : Prop where
  m (j φ) : Hol (z.m i j) (disc p φ)
  f (j φ) : Hol (z.f i j) (disc p φ)
  u (j y φ) : Hol (fun ψ => z.u i j ψ y) (disc p φ)

namespace Seat

variable (s : Seat) (M : Meter)

/-- Reference axial momentum, energies at fixed satellite occupation zero. -/
def massAxis (e : Word) : K := ∑ i ∈ Finset.univ.erase 0, s.β i * e i

structure Lit : Prop where
  head : s.Head M true
  ord : M.primary = false
  blur (i) : s.base.Blur i (1 - a₀)

/-- A chart insertion `y`, and a principal insertion `b` sufficiently close. -/
structure Inlay (lam : K) (y b : Vars) : Prop where
  price : Price 0 lam
  active : lam ≠ 0 → s.Active 0
  fit : (s.venue M.r M.sat auxTop).Fit y
  b_fit : (s.venue M.r M.sat auxTop).Fit b
  ball : M.Ball (-M.D - M.H / 10000) y
  bright : M.Bright (-M.H / 10000) y
  leading : M.Bright (M.H / 4) (y - b)
  blur (i) : i ≠ 0 → b.Blur i (1 - a₀/2)

local notation "tip" => s.resolvent true (-s.tilt)

/-- Image at one solution. -/
structure Portrait (x : Stem) : Prop where
  support (n : KS2) : x.bodyρ n ≠ 0 ∨ x.bodyImpact n ≠ 0 → Price M.r (n.1 2)
  bandQ : ImageEstimate M (x.bandQ s.ell) (s.paint 0 0) (s.traceQ 0 tip)
  bandU : ImageEstimate M (x.bandU s.ell) (s.paintU 0 0) (s.traceU 0 tip)
  bandL : ImageEstimate M (x.bandL s.ell) (s.paintL 0 0) (s.traceL 0 tip)
  pastiche : Pastiche s.ell (s.paint 0 0) x.bodyρ
  Ω : Price (M.r - 40 * M.H) (x.bodyΩ - Pi.single 2 (s.massAxis x.ears))

variable [Through]

/-- Image of a physical variation. A satellite-scaled reading is included;
activation thus exhibits a narrower profile plus broad feedback. -/
structure Print (x : Stem) (v : Bud) (lam : K) (b : Vars) : Prop where
  pastiche : Pastiche s.ell (s.traceQ lam b) (x.bodyRead (x.dρ v))
  narrow (t : K) : ExactPrice (M.sat - M.r) t →
    Pastiche (t*s.ell) (fun y => t • s.traceQ lam b (t*y)) (x.bodyRead (x.dρ v))
  dΩ : lam = 0 →
    Price (M.r - 40 * M.H)
      ((KS3.rotate x.can.frm)ᵀ *ᵥ x.dΩ v - Pi.single 2 (s.massAxis (x.dEars v)))

end Seat

structure Stem.Film (x : K → Stem) : Prop where
  ρ : Arc fun t => (x t).bodyρ
  impact : Arc fun t => (x t).bodyImpact
  Ω : Arc fun t => (x t).bodyΩ

variable [Through]

class Image : Prop where
  portrait {s : Seat} {M} :
    s.Lit M → s.Portrait M (s.ember false (s.solve M))
  inlay {s : Seat} {M lam y b} :
    s.Lit M → s.Inlay M lam y b →
      s.Print M (s.ember false (s.solve M)) (s.whiff (s.solve M) (lam,y)) lam b
  film {s : K → Seat} {M : K → Meter} :
    (∀ t ∈ delta, (s t).Lit (M t)) →
    (∀ t ∈ delta, (M t).r = (M 0).r ∧ (M t).sat = (M 0).sat) →
    (∀ t ∈ delta, (s t).marks = (s 0).marks ∧ (s t).χ = (s 0).χ) →
    Arc (fun t => (s t).base) →
    Arc (fun t => (s t).solve (M t)) →
    (∀ t ∈ delta, High (100*(auxTop - (M 0).r)) ((s t).base.f - (s 0).base.f)) →
    Stem.Film (fun t => (s t).ember false ((s t).solve (M t)))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
