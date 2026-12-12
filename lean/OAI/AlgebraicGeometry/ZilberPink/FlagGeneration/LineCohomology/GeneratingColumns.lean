module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.KernelMinors
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.FiniteReduction

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology

/-!
# Generating columns
-/
open LaurentPolynomial
open Polynomial hiding C eval₂
variable {R S : Type} [CommRing R] [CommRing S]
open Matrix
variable {n : Type} [DecidableEq n] [Fintype n] {d : ℕ}

namespace LaurentComplex
variable (U : LaurentComplex R d n)

abbrev Key (M : ℕ) (p : ℤ) := (U.Slots M p → Src n d M) × Src n d M

variable {M : ℕ} {p : ℤ}

def input (k : U.Key M p) : Src n d M → R :=
  Kernel.signal (U.board M p) k.1 k.2

def beam (k : U.Key M p) : Col n R :=
  U.reading M p (U.input k)

def line (k : U.Key M p) : Col n R :=
  U.left M p (U.input k)

@[simp] lemma carry_input (φ : R →+* S) (k : U.Key M p) :
    carry φ (U.input k) = (U.map φ).input (M := M) (p := p) k := by
  funext i
  rw [carry_apply, input, Kernel.map_signal, map_board]; rfl

@[simp] lemma carry_beam (φ : R →+* S) (k : U.Key M p) :
    carry (lmap φ) (U.beam k) = (U.map φ).beam (M := M) (p := p) k := by simp [beam]

@[simp] lemma carry_line (φ : R →+* S) (k : U.Key M p) :
    carry (lmap φ) (U.line k) = (U.map φ).line (M := M) (p := p) k := by simp [line]

namespace Sound
variable {K : Type} [Field K] [Algebra ℚ K]
variable {U : LaurentComplex K d n} (s : U.Sound)
include s

lemma beam_at (r : U.Room M) (k : U.Key M p) :
    U.At p (U.beam k) (U.line k) :=
  s.reading_at r (U.input k) (by rw [← board_mulVec, input, Kernel.signal_rel])

lemma beam_span (r : U.Room M) {v} (hv : v ∈ U.F p) :
    ∃ (k : Src n d M → U.Key M p) (c : Src n d M → K),
      v = ∑ i, c i • U.cl (U.beam (k i)) := by
  obtain ⟨x,hx,rfl⟩ := s.reading_surjective r hv
  have hu : Function.Surjective (U.board M p).mulVec := by
    rw [show (U.board M p).mulVec = U.cycleConstraints M p from funext (U.board_mulVec M p)]
    exact s.cycleConstraints_surjective r
  rw [← board_mulVec] at hx
  obtain ⟨f,c,rfl⟩ := Kernel.signal_span _ hu hx
  refine ⟨fun i => (f,i), c, ?_⟩
  rw [← s.toReg.project_apply]
  simp only [map_sum, map_smul]; rfl

end Sound

/-- A packet of keys, one for each output coordinate. -/
abbrev Pick (M : ℕ) (e : Idx n d → ℤ) := ∀ i, U.Key M (e i)

variable [Algebra ℚ R] [Algebra ℚ S]
variable (e : Idx n d → ℤ)

def chart (k : U.Pick M e) : Matrix (Idx n d) (Idx n d) R :=
  .of fun i j => U.cl (U.beam (k j)) i

lemma chart_col (k : U.Pick M e) (j) :
    (U.chart e k).col j = U.cl (U.beam (k j)) := rfl

lemma map_chart (φ : R →+* S) (k : U.Pick M e) (r : (U.map φ).Reg) :
    (U.chart e k).map φ = (U.map φ).chart (M := M) e k := by
  ext i j; change carry φ (U.cl (U.beam (k j))) i = _
  rw [U.carry_cl φ r, carry_beam]; rfl
