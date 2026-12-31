module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PhysicalTransfer.Statement
public import OAI.Analysis.AsymptoticField.Integer
public import OAI.Analysis.AsymptoticField.Vector
public import OAI.Analysis.AsymptoticField.SmoothRepresentative.Euclid
public import OAI.Analysis.AsymptoticField.SmoothRepresentative.Open
import OAI.Analysis.AsymptoticField.NI

/-!
# Smooth representatives on a periodic slab

* Col profile to be lifted: `Slab`, `SlabLaw`
* Representing tape (including its exact smoothness, periodicity,
  solenoidality and support bounds): `Tape`, `TapeLaw`
* Utilities for fundamental regions and reducing modulo periods

The tori here have periods 1 horizontally. For the Col slab we work
modulo *Col integers*, not just ordinary integers. The profile and
representatives will give angular-torus layer models.
-/

open OAI.Analysis.AsymptoticField.SmoothRepresentative OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.PhysicalTransfer.Layer

open Analysis.AsymptoticField Set Function
open scoped ContDiff

/-! ## Col profile -/

section
variable [Scale]

def cslab (h : 𝓡) : Set AsymptoticVector3 := {q | |q 2| < h}

def CDeck (q : AsymptoticVector3) : Prop := q 0 ∈ cInt ∧ q 1 ∈ cInt ∧ q 2 = 0

def CPerOn {X : Type} (s : Set AsymptoticVector3) (f : AsymptoticVector3 → X) : Prop :=
  ∀ q ∈ s, ∀ q' ∈ s, CDeck (q - q') → f q = f q'

/-- Criteria for chart in Col, on a (slightly larger) interval. -/
structure Portal (I : Set 𝓡) (Y : 𝓡 → AsymptoticVector3 → AsymptoticVector3) : Prop where
  regular : RegularOn (uncurry Y) (I ×ˢ cslab 10)
  deck : ∀ s ∈ I, ∀ q ∈ cslab 10, ∀ q' ∈ cslab 10,
    Y s q = Y s q' ↔ CDeck (q - q')
  det : ∀ s ∈ I, ∀ q ∈ cslab 10, (jacobianWithin univ (Y s) q).det ≠ 0

/-- Pullback of a vector density. -/
def draw (Y f : AsymptoticVector3 → AsymptoticVector3) (q : AsymptoticVector3) :=
  (jacobianWithin univ Y q).adjugate.mulVec (f (Y q))

/-- Compact-vertical-support solenoidal density. -/
structure CInk (I : Set 𝓡) (b : 𝓡) (f : 𝓡 → AsymptoticVector3 → AsymptoticVector3) : Prop where
  regular : RegularOn (uncurry f) (I ×ˢ cslab 10)
  per : ∀ s ∈ I, CPerOn (cslab 10) (f s)
  support : ∀ s ∈ I, ∀ q ∈ cslab 10, f s q ≠ 0 → |q 2| ≤ b
  div : ∀ s ∈ I, ∀ q ∈ cslab 10, cdiv univ (f s) q = 0

/-- Scalar profile independent of θ. -/
structure CMotif (f : AsymptoticVector3 → 𝓡) : Prop where
  regular : RegularOn f (cslab 10)
  per : CPerOn (cslab 10) f
  axis : ∀ q ∈ cslab 10, ∀ q' ∈ cslab 10, q 0 = q' 0 → q 2 = q' 2 → f q = f q'

class Slab where
  lo : 𝓡
  hi : 𝓡
  sheet : 𝓡 → AsymptoticVector3 → AsymptoticVector3
  f : 𝓡 → AsymptoticVector3 → AsymptoticVector3
  g : 𝓡 → AsymptoticVector3 → AsymptoticVector3
  piece : AsymptoticVector3 → 𝓡
  clockDet : AsymptoticVector3 → 𝓡

open Slab
variable [Slab]

abbrev Slab.span := Ioo lo hi

/-- Input to periodic representative construction. -/
class SlabLaw : Prop where
  chart : Portal span sheet
  base : CInk span 2 f
  variation : CInk span 6 g
  tangent : CMotif clockDet
  weight : CMotif piece
  range : ∀ q ∈ cslab 10, piece q ∈ Icc 0 1
  support : ∀ q ∈ cslab 10, piece q ≠ 0 → |q 2| ≤ 6
  core : ∀ q, |q 2| ≤ 4 → piece q = 1

end

/-! ## Representatives -/

section
structure Pattern {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Z : ℝ → R3 → E) : Prop where
  smooth : ContDiff ℝ ∞ (uncurry Z)
  per : ∀ s, Per (Z s)

structure Ink (r : ℝ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → R3 → E) : Prop extends Pattern f where
  support : ∀ s q, f s q ≠ 0 → |q 2| ≤ r

variable [Scale]

/-- Euclidean spacetime vector smooth representative (uncurrying). -/
abbrev SV (Z : ℕ → ℝ → R3 → R3) (Y : 𝓡 → AsymptoticVector3 → AsymptoticVector3)
    (S : Set (𝓡 × AsymptoticVector3)) :=
  SMRepOn (fun i => uncurry (Z i))
    (fun q : 𝓡 × CEu 3 => CEu.ofVc (Y q.1 q.2.toVc)) S

/-- Euclidean spacetime scalar smooth representative. -/
abbrev SS (z : ℕ → ℝ → R3 → ℝ) (y : 𝓡 → AsymptoticVector3 → 𝓡)
    (S : Set (𝓡 × AsymptoticVector3)) :=
  SMRepOn (fun i => uncurry (z i))
    (fun q : 𝓡 × CEu 3 => y q.1 q.2.toVc) S

end

section
open Slab

/-- Compact profile, exactly angle-independent. -/
structure Motif (r : ℝ) (a : R3 → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ a
  per : Per a
  axis : ∀ q q', q 0 = q' 0 → q 2 = q' 2 → a q = a q'
  support : ∀ q, a q ≠ 0 → |q 2| ≤ r

class Tape where
  sheetRep : ℕ → ℝ → R3 → R3
  baseRep : ℕ → ℝ → R3 → R3
  varRep : ℕ → ℝ → R3 → R3
  pieceRep : ℕ → R3 → ℝ
  clockRep : ℕ → R3 → ℝ

open Tape
variable [Tape]

structure ReadyTape (i : ℕ) : Prop where
  sheetR : Pattern (sheetRep i)
  base : Ink 2.25 (baseRep i)
  variation : Ink 6.25 (varRep i)
  base_div : ∀ s q, coordDivergence (baseRep i s) q = 0
  variation_div : ∀ s q, coordDivergence (varRep i s) q = 0
  profile : Motif 6.25 (pieceRep i)
  clock : Motif 9 (clockRep i)
  range : ∀ q, pieceRep i q ∈ Icc 0 1
  core : ∀ q, |q 2| ≤ 3.75 → pieceRep i q = 1

variable [Scale] [Slab]

class TapeLaw : Prop where
  sheetR : SV sheetRep sheet (Slab.span ×ˢ cslab 10)
  base : SV baseRep f (Slab.span ×ˢ cslab 10)
  variation : SV varRep g (Slab.span ×ˢ cslab 10)
  profile : SMRepOn pieceRep (fun q : CEu 3 => piece q.toVc) (cslab 10)
  clock : SMRepOn clockRep (fun q : CEu 3 => clockDet q.toVc) (cslab 8.5)
  ready : Ev i, ReadyTape i

end

/-! ## Slab and periodicity utilities -/

theorem isOpen_slab {h : ℝ} : IsOpen (slab h) :=
  isOpen_lt (by fun_prop) continuous_const

theorem open_cslab [Scale] {h : 𝓡} : OpenRep (cslab h) := by
  rw [show cslab h = (· 2) ⁻¹' Ioo (-h) h from ext fun _ => abs_lt]
  exact (OpenRep.Ioo ..).preimage (NearlyInternalOn.eval _)

theorem isOpen_cslab [Scale] {h : 𝓡} : IsOpen (cslab h) :=
  open_cslab.isOpen

theorem cslab_mono [Scale] : Monotone cslab := fun _ _ h _ hx => lt_of_lt_of_le hx h

variable {q q' : R3}

theorem Deck.add (h : Deck q) (h' : Deck q') : Deck (q + q') := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, h⟩ := h
  obtain ⟨⟨a', ha'⟩, ⟨b', hb'⟩, h'⟩ := h'
  exact ⟨⟨a + a', by simp [ha, ha']⟩, ⟨b + b', by simp [hb, hb']⟩, by simp [h, h']⟩

theorem Deck.neg (h : Deck q) : Deck (-q) := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, h⟩ := h
  exact ⟨⟨-a, by simp [ha]⟩, ⟨-b, by simp [hb]⟩, by simp [h]⟩

theorem Deck.level (h : Deck (q - q')) : q 2 = q' 2 := sub_eq_zero.mp h.2.2

theorem Deck.pair (j k : ℤ) : Deck !₂[(j : ℝ), (k : ℝ), 0] :=
  ⟨⟨j, rfl⟩, ⟨k, rfl⟩, rfl⟩

theorem Deck.reduce (q : R3) : ∃ q', Deck (q - q') ∧ |q' 0| ≤ 1 ∧ |q' 1| ≤ 1 := by
  have h (x : ℝ) : |Int.fract x| ≤ 1 := by
    rw [abs_of_nonneg (Int.fract_nonneg x)]
    exact (Int.fract_lt_one x).le
  exact ⟨q - !₂[(⌊q 0⌋ : ℝ), ⌊q 1⌋, 0], by rw [sub_sub_cancel]; exact .pair .., h _, h _⟩

theorem Deck.reduce_ten (h : |q 2| ≤ 10) :
    ∃ q', Deck (q - q') ∧ ∀ j, |q' j| ≤ 10 := by
  obtain ⟨q', h', h0, h1⟩ := Deck.reduce q
  refine ⟨q', h', fun j => ?_⟩
  rw [h'.level] at h
  fin_cases j
  exact h0.trans (by norm_num)
  exact h1.trans (by norm_num)
  exact h

theorem CDeck.rep [Scale] {p : AsymptoticVector3} (h : CDeck p) :
    ∃ q, Represents q (CEu.ofVc p) ∧ ∀ i, Deck (q i) := by
  obtain ⟨⟨A, ha⟩, ⟨B, hb⟩, h⟩ := h
  refine ⟨fun i => !₂[A i, B i, 0], ?_, fun i => Deck.pair ..⟩
  intro j
  fin_cases j
  exact ha
  exact hb
  exact (show Represents (fun _ => 0) (p 2) by rw [h]; exact Represents.zero)

theorem compact_box : IsCompact {q : R3 | ∀ j, |q j| ≤ 10} := by
  simp_rw [abs_le]
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).toHomeomorph.isCompact_preimage.mpr
    (isCompact_pi_infinite (fun _ => isCompact_Icc (a := (-10 : ℝ)) (b := 10)))

variable [Scale]

theorem box_represents {q : ℕ → R3} (h : Ev i, ∀ j, |q i j| ≤ 10) :
    ∃ p : AsymptoticVector3, Represents q (CEu.ofVc p) := by
  obtain ⟨C, hc⟩ := compact_box.exists_bound_of_continuousOn continuousOn_id
  have := (PolyGrowth.const C).mono
    (h.mono fun i hh => (hc (q i) hh).trans (le_abs_self _))
  obtain ⟨p, hp⟩ := (poly_iff_represents (X := CEu 3)).mp this
  exact ⟨p.toVc, hp⟩

theorem represents_slab {q : ℕ → R3} {p : AsymptoticVector3}
    (hq : Represents q (CEu.ofVc p)) (hp : p ∈ cslab 9.5) :
    Ev i, q i ∈ slab 9.5 :=
  (Rep.ofEuclid hq 2).abs.lt (Represents.ofScientific ..) hp

end HarmonicTransfer.PhysicalTransfer.Layer

end

end OAI.MathematicalPhysics.NavierStokes
