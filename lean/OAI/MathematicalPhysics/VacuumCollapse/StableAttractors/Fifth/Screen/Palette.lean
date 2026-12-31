module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Screen.Studio
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthScreenDrive
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentTone
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Scope
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.ThirdPacketLimit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotCap
public import Mathlib.Data.Multiset.Fintype
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentFace
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Ret.API

/-!
# Palette (operation definitions)

This file defines all the actual programs and launches in terms of the
ingredients (geometry, gleam, Ret, branch reader, reconstruction).
Spacetime in centered print coordinates unless specified otherwise;
all before restoring price. `k`: outgoing spatial frequency.
`b`: slow payload (use `Glyph` type also for functions of slice
position). `r` indexes song input polarizations (target column).
See `Launch` for facade definitions. Two terms using private imports
are unexposed (`U`, `four`); these get unfolded in `Coat`, `Primer`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Screen

set_option autoImplicit false

public section
noncomputable section

open Ep (K l)
open ER Packet Canon PS
open scoped Matrix Matrix.Norms.Elementwise

variable {c : Tint} [Epoch] [Cur]

@[expose] section

/-! ## Mesh and density -/

/-- Integration cutoff for A in mesh frequency. -/
def window : ContDiffBump (1 : ℝ) := ⟨0.30, 0.45, by norm_num, by norm_num⟩

def count : ℕ := ⌈K.val⌉₊

def mesh := Finset.range count

def rho (j : ℕ) : ℝ := 0.5 + j / (count : ℝ)

namespace Seat

variable (q : Seat c) (k : X 3) (b : Glyph)

/-- Pixel at the mesh point. -/
def sample (σ : Bool) (j : ℕ) : Pixel :=
  q.pix k b σ (sign σ * rho j / q.lam k)

/-- Real mesh weight for A. -/
def weight (j : ℕ) : ℝ :=
  q.aim.L * (count : ℝ)⁻¹ * window (rho j)

/-- Signed A frequency at given (event, η), in units of ℓ. -/
def nu (p : X 4 × ℝ) := q.mu (Aim.dir k, p.1) - p.2

/-- Corresponding mesh coordinate ρ. -/
def slider (σ : Bool) (p : X 4 × ℝ) : ℝ :=
  sign σ * q.lam k * q.nu k p

/-- Positive sign pixel in density coordinates (the one surviving near η = 0). -/
def resonant (p : X 4 × ℝ) : Pixel :=
  q.pix k b true (q.nu k p)

end Seat

/-- Either actual forces or certified ones. -/
abbrev Forces (ι : Type) := Pixel → X 4 → ι → ℂ

/-- Stripped force, rescaled for cost zero at calibration in the actual channel. -/
def kernel {ι : Type} (f : Forces ι) (m : Pixel) (x : X 4) : ι → ℂ :=
  m.L ^ 2 • m.polar.strip (f m) x

namespace Seat

variable {ι : Type} (q : Seat c) (k : X 3) (b : Glyph) (f : Forces ι)

/-- One sign before smoothing. -/
def seed (σ : Bool) (p : X 4 × ℝ) : ι → ℂ :=
  window (q.slider k σ p) • kernel f (q.pix k b σ (q.nu k p)) p.1

variable [Fintype ι]

def strip (σ : Bool) : Ret.WaveDensity ι :=
  K.recon (q.seed k b f σ)

/-- Conormal density. -/
def density : Ret.WaveDensity ι :=
  fun y => ∑ σ, q.strip k b f σ y

end Seat

/-! ## Actual waves -/

/-- Nominal drive scene. -/
def scene (c : Tint) : Low := (0, if c.sender then Ep.tplDrive else 0)

/-- Actual force. -/
def actual (c : Tint) (v : Low) (i : ℤ) : Forces IdS :=
  fun m => Ep.tone c.sender i v m.spot m.sign

/-- Displacement normalization, for B program multiplier ℓ^(5/2). -/
def factor (k : X 3) := (Real.sqrt (ell k))⁻¹

end

/-- One-mode wave (factor not included). -/
def Seat.U (q : Seat c) (k : X 3) (b : Glyph) (v : Low) (i : ℤ) : CT :=
  Ret.launch (Ep.printBase c.sender i v.lf).p (q.front k) (q.density k b (actual c v i))

@[expose] section

/-- Centered stencil, branch read on slice. -/
def reader (c : Tint) (v : Low) (i : ℤ) (z : Z3) : Matrix BIndex IdS ℂ :=
  (scope c).read (Ep.printGlass c.sender i v.lf) 1 (slice z)

abbrev Pair := Fin 2 → ℂ

/-- Physical projection. -/
def physical (u : BIndex → ℂ) : Pair := fun i => u (.y i)

namespace Seat

variable (q : Seat c) (k : X 3) (b : Glyph) (v : Low) (i : ℤ)

/-- Outgoing demodulation. -/
def H : CT :=
  Ret.demod (q.front k) (q.U k b v i)

/-- Raw branch coordinates of the outgoing data, with factor. -/
def out (z : X 3) : BIndex → ℂ :=
  factor k • (scope c).plan.prod 1 (reader c v i)
    (fun p => q.H k b v i (X.cons 0 p.1)) (z, k)

end Seat
end

/-! ## Calibration -/

/-- Product of the four face multipliers (fast slots positive, bias conjugated). -/
def Seat.four (q : Seat c) (x : X 4) : ℂ :=
  ∏ i : Slot, turn i.2 (Ep.printM (q.beam i.1) i.2 x)

@[expose] section

def jump (g : Ret.Front) (x : X 4) : ℂ :=
  (2 * Real.pi) / (Complex.I * g.b x)

def Seat.scalar (q : Seat c) : ℂ :=
  jump (q.front q.aim.ξ) q.center * q.four q.center

/-- Frozen principal column. -/
def Seat.M (q : Seat c) : Pair :=
  q.scalar • (fun i => (q.pol i : ℂ))

/-- Payloads for the first two spots. -/
abbrev Duo := X 3 → Pair

/-- Extension with fixed third payload, used to print zero in the triple test. -/
def pad (b : Duo) (j : Fin 3) : Glyph :=
  fun x => Fin.snoc (α := fun _ => ℂ) (b x) 1 j

namespace Canvas

variable (p : Canvas c)

/-- Principal matrix (invertible). -/
def mixer : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => (p.seat j.castSucc).M i

/-- Target physical symbol. -/
def target : Matrix (Fin 2) (Fin 2) ℂ :=
  if p.aim.trip then 0 else 1

variable (k : X 3)

/-- Combined raw output at one frequency. -/
def combine (b : Duo) (v : Low) (i : ℤ) (x : X 3) : BIndex → ℂ :=
  ∑ j ∈ p.aim.slots, (p.seat j).out k (pad b j) v i x

variable (r : Fin 2)

/-- Picard update. -/
def step (b : Duo) : Duo :=
  fun x => mask c.h p.aim.z x • (p.mixer⁻¹ *ᵥ
    (p.target.col r - (physical (p.combine k b (scene c) 0 x) - p.mixer *ᵥ b x)))

def stage (n : ℕ) : Duo :=
  (p.step k r)^[n] 0

def limit : Duo :=
  fun x => K.iterLim (fun n => 0 - 0.05 * l * n) (fun n => p.stage k r n x)

/-- Calibration payloads. -/
def fixed : Duo :=
  K.recon (p.limit k r)

end Canvas

/-! ## Calibrated outputs -/

def Seat.payload (q : Seat c) (k : X 3) (r : Fin 2) : Glyph :=
  pad (q.page.fixed k r) q.j

namespace Canvas

variable (p : Canvas c) (v : Low) (i : ℤ)

/-- Combined calibrated raw column. -/
def raw (r : Fin 2) (z : Z3) : BIndex → ℂ :=
  p.combine z.2 (p.fixed z.2 r) v i z.1

/-- Final symbol, smoothed on phase space columnwise. -/
def branch (z : Z3) : Matrix BIndex (Fin 2) ℂ :=
  Matrix.of fun row r => K.recon (p.raw v i r) z row

end Canvas

/-! ## Programs -/

/-- Index of one summand in the song (bookkeeping multiplicity). -/
abbrev Term := (Note × ℕ) × Fin 2

abbrev Term.k (n : Term) := n.1.1.1

abbrev Term.coeff (n : Term) := n.1.1.2 n.2

def terms (s : Song) : Finset Term :=
  s.toEnumFinset ×ˢ Finset.univ

/-- Coefficient in displacement. -/
def Term.amount (n : Term) : ℂ := factor n.k • n.coeff

/-- Coefficient of B atom. -/
def Term.power (n : Term) : ℂ := ell n.k ^ 3 • n.amount

def shade (z : ℂ) (a : FlashAtom) : FlashAtom :=
  { a with p := z • a.p }

def packets {ι : Type} (t : Finset ι) (z : ι → ℂ) (a : ι → FlashAtom) :
    Multiset FlashAtom :=
  t.val.map fun j => shade (z j) (a j)

namespace Seat

variable (q : Seat c) (s : Song)

/-- A atom (independent of outgoing mode). -/
def left (j : ℕ) : FlashAtom :=
  (q.sample q.aim.ξ 0 true j).atom false

/-- B atom (independent of A frequency). -/
def right (n : Term) : FlashAtom :=
  (q.pix n.k (q.payload n.k n.2) true 1).atom true

def atoms : Bool → Multiset FlashAtom
  | false => packets mesh (fun j => q.weight j) q.left
  | true => packets (terms s) Term.power q.right

/-- Program for one printing spot. -/
def spot : Spot :=
  { q.blank with atoms := q.atoms s }

end Seat

/-! ## Radiation -/

def shutter : ContDiffBump (0 : ℝ) := ⟨3, 4, by norm_num, by norm_num⟩

/-- Truncation to the patch in centered coordinates: spatial cutoff
with room past support; temporal cutoff including three flights. -/
def trim (u : CT) : CT :=
  fun x => (shutter (K.val ^ l * x 0) * mask (0.9 * l) 0 (X.tail x)) • u x

namespace Seat

variable (q : Seat c) (s : Song) (v : Low) (i : ℤ)

def solution : CT :=
  ∑ n ∈ terms s, n.amount • q.U n.k (q.payload n.k n.2) v i

/-- The displacement in Eulerian coordinates before adding conjugate. -/
def response : CT :=
  pullTenℂ (Ep.toPrint c.sender i) (trim (q.solution s v i)) -
    ∑ σ : Bool, Ep.gleamD v (q.spot s) i σ

end Seat

namespace Canvas

variable (p : Canvas c) (s : Song) (v : Low) (i : ℤ)

/-- Responses combined (Eulerian). -/
def signal : CT :=
  ∑ j ∈ p.aim.slots, (p.seat j).response s v i

/-- Real displacement, Eulerian. -/
def disp : TenF :=
  fun x i' => 2 * (p.signal s v i x i').re

end Canvas

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Screen
