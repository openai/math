module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Beam.HalfCylinder
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Beam.HalfFrameDefs
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Spool: inputs for beam synthesis

See [V] D1.3, D2–3.
Half-wave construction on a cylinder (`pun` denotes punctured coordinates
at scale of one chosen patch). Spatial semiclassical left quantization.
A finite box of frequencies with polarization index. Exact unitarity of
the ideal evolution. All symbols in local cylinder coordinates; use `torCell`
or `tile` for periodization.

The beam estimates are used in the retarded/advanced solution and in the
radiation computation, with and without low frequency insertions.
This file also defines some radiation-specific symbols.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Beam

set_option autoImplicit false

open Roll
open scoped ComplexConjugate

abbrev Spin := Polar → Polar → ℝ
abbrev CProfile := Polar → Tay.MX ℂ

/-- Generator symbols (real scalar Hamiltonian and real matrix spin),
synthesis symbol (complex). -/
abbrev Spool := Phase → ℝ × Spin × CProfile

abbrev Spool.h (D : Spool) (p : Phase) : ℝ := (D p).1
abbrev Spool.K (D : Spool) (p : Phase) : Spin := (D p).2.1
abbrev Spool.b (D : Spool) (p : Phase) : CProfile := (D p).2.2

def toCX (u : Profile) : CProfile := fun i => Tay.cx (u i)

def band (R : ℝ) : Set (X 3) := {v | len v ∈ Set.Icc R⁻¹ R}

/-- Frequency cutoff for `band R` (zero outside double band; `R ≥ 1`). -/
def visor (R : ℝ) (v : X 3) : ℝ :=
  Real.smoothTransition (2 - len v / R) *
    Real.smoothTransition (2 * R * len v - 1)

variable [Trial]

/-- Zone times frequency cutoff for `band R` (zero outside double band; `R ≥ 1`). -/
def veil (n : ℕ) (R : ℝ) (p : Phase) : ℝ :=
  zone n p.1 * visor R p.2

/-- Future root frequency (components for the scaled punctured vector fields). -/
def rootP (g : Met) (p : Phase) : X 4 :=
  Ray.cov (g (pun p.1)) 0 p.2

/-- Leading synthesis symbol with scalar amplitude `a`. -/
def front (g : Met) (a : Phase → ℝ) (p : Phase) : Profile :=
  a p • frame (g (pun p.1)) p.2

/-- Corresponding signed leading jet symbol: multiply by root components. -/
def frontJet (g : Met) (a : Phase → ℝ) (w : List (Fin 4)) (p : Phase) : Profile :=
  (w.map (rootP g p)).prod • front g a p

variable {M : ℕ}

/-- Generator for the beam (spatial quantization and anti-Hermitian projection).
Periodic time. -/
def Spool.gen (D : Spool) (ε : ℝ) : Gen M :=
  Beam.gen ε (fun p => D.h (torCell p.1, p.2)) (fun p => D.K (torCell p.1, p.2))

/-- Stamp of this synthesis row and generator (`D.b` used locally, not periodized). -/
def Spool.stamp (D : Spool) (ε : ℝ) (w : List (Fin 4)) :
    Slot M → X 4 → Tay.MX ℂ :=
  Beam.stamp ε (D.gen ε) w (row ε D.b)

/-- Normalized operator defect on a mode, demodulated. -/
def defect (ε : ℝ) (bg g : Met) (D : Spool) (i : Slot M) (z : X 4) : Tay.MX ℂ :=
  let j : Tay.Jt ℂ := fun s => D.stamp ε s.1.word i z s.2.1 s.2.2
  conj (phase i z) • ε^2 • Tay.lin (Tay.atx bg (pun z)) (Tay.atx g (pun z))
    (Tay.scale (u z / ε) j)

/-- Jet comparison error with the leading planes, including demodulation and
removal of the power of i. -/
def planeErr (ε : ℝ) (g : Met) (a : Phase → ℝ) (D : Spool)
    (w : List (Fin 4)) (i : Slot M) (z : X 4) : Tay.MX ℂ :=
  ((-Complex.I)^w.length * conj (phase i z)) • D.stamp ε w i z -
    toCX (frontJet g a w (z, η ε i)) i.2

def re (m : Tay.MX ℂ) : Mat 4 := fun i j => (m i j).re

/-- Radiation amplitude plus insertion variation. -/
def loudness (b j : Cell) : Phase → ℝ :=
  amp b.g b.β + damp b.g b.β (j.g, j.β)

/-- Stamps stay inside a closed mask containing the spool's base support;
even if using a different generator `g`. -/
lemma stamp_quiet {s : Set (X 4)} (hs : IsClosed s)
    {D : Spool} (h : ∀ p ∈ tsupport D, p.1 ∈ s)
    (ε : ℝ) (g : Gen M) (w : List (Fin 4)) (i : Slot M)
    {z : X 4} (hz : z ∉ s) :
    stamp ε g w (row ε D.b) i z = 0 := /-impl-/ by
  induction w generalizing i z with
  | nil =>
    have hD : D (z, η ε i) = 0 := by
      by_contra hn
      exact hz (h _ (subset_tsupport _ hn))
    simp [stamp, row, Spool.b, hD]
  | cons a w ih =>
    have he : Filter.EventuallyEq (nhds z) (stamp ε g w (row ε D.b) i) (fun _ => 0) :=
      Filter.mem_of_superset (hs.isOpen_compl.mem_nhds hz) fun _ hy => ih i hy
    simp [stamp, ink, he.fderiv_eq, fun j => ih j hz]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Beam
