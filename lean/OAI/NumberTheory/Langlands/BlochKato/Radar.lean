module

public import OAI.NumberTheory.Langlands.BlochKato.Spectral
public import OAI.NumberTheory.Langlands.BlochKato.Section.Aut

/-!
# Transverse data

Paper 9 sw:X2–6. A `Radar` collects data used in the transverse calculus.

* Phase-local lengths for ordinary places (`Gauge`).
* `J`: invariant mean gap (widths-limit). `j`: pointwise gap on jets.
  Both are on the family lattice itself; (j) at a phase pair of p is
  a 'bi-torsion component' of (J). Summed across primes and integrated
  over phase pairs, (j) is dominated by (J).
* The ambient lattice for ray strips consists of trajectories (`ℝ → F`).
  We use the sublattice of *tracks*, stable trajectories within bounded
  translations of the triangle trajectory of the free model. `Radar`
  gives pointwise height functions for these tracks and an anchoring map
  for tame models. This avoids inverse limits.
* Free exceptional degree (`dark`).

Predicates on these data
are in separate API files. Constructions respect selected automorphisms.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

variable {B : Surface G}

namespace Section.Fam.Model

variable {F : Fam B.D}

/-- Change supported in compact pitch. -/
def Boxed (M : F.Model) : Prop :=
  ∃ d, 0 ≤ d ∧ (B.age d).Compact ∧ Near d F.free M

/-- Models used for exceptional degrees. -/
structure Tame (M : F.Model) : Prop where
  adm : M.Admissible
  box : M.Boxed

end Section.Fam.Model

variable (F : Fam B.D)

/-- An ordinary local height. -/
structure Gauge where
  val : LHom B.D ℝ
  unit : B.D
  ht : F.Model → ℝ

/-- Transverse data. -/
structure Radar where
  /-- Symmetries. -/
  symm : F.Aut → Prop
  /-- Relative ordinary gauge. -/
  rel : TimeGroup G → Gauge F
  /-- Axis gauge (used at good primes). -/
  axis : Bool → (p : Nat.Primes) → Phase G p → Gauge F
  /-- Invariant mean gap. -/
  J : Gap F
  /-- Phase-local jet gap (at good primes). -/
  j : (p : Nat.Primes) → PhasePair G p → Gap F
  /-- Ray-local height (at good primes, slopes > 0). -/
  rayHt : (p : Nat.Primes) → ℝ → PhasePair G p → (ℝ → F) → ℝ
  /-- Ray anchor for a model. -/
  anchor : Nat.Primes → ℝ → F.Model → (ℝ → F)
  /-- Free exceptional degree on a prefix. -/
  dark : (p : Nat.Primes) → ℝ → F.Generic → PhasePair G p → ℝ

/-! ## Monomials -/

namespace Surface

/-- Full-phase shift as principal divisor. -/
def pole (B : Surface G) (i : Bool) (p : Nat.Primes) : ℝ →ₗ[ℝ] B.D.pr :=
  B.ax i ∘ₗ (B.prime p).toLinearMap ∘ₗ Mask.const.toLinearMap

end Surface

namespace Section.Fam

variable (p : Nat.Primes)

/-- Shift by a monomial. -/
def monoCut (a b : ℝ) : F ≃o F :=
  F.cut (B.pole false p a + B.pole true p b)

/-- Kernel of rectangular reduction. -/
def rect (a b : ℝ) (x : F) : F :=
  F.monoCut p a 0 x ⊔ F.monoCut p 0 b x

variable (s : ℝ)

/-- Kernel of triangular reduction at slope s, order t. Whole x at nonpositive t. -/
def triangle (t : ℝ) (x : F) : F :=
  ⨆ (a : ℝ) (_ : 0 ≤ a) (b : ℝ) (_ : 0 ≤ b) (_ : t ≤ a + s * b),
    F.monoCut p a b x

/-- Stability of a trajectory. -/
structure Rolls (x : ℝ → F) : Prop where
  anti : Antitone x
  step (t) {a b} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    F.monoCut p a b (x t) ≤ x (t + (a + s * b))

/-- Free track and its translates on a ray. -/
def rail (a : ℝ) : ℝ → F := fun t => F.triangle p s (t - a) F.free.val

/-- Ray tracks, the objects on which `rayHt` is used. -/
structure Track (x : ℝ → F) : Prop extends F.Rolls p s x where
  bounds : ∃ a b, F.rail p s a ≤ x ∧ x ≤ F.rail p s b

end Section.Fam

/-- Translate a trajectory (enlarge if c positive). -/
def roll {α : Type*} (x : ℝ → α) (c : ℝ) : ℝ → α := fun t => x (t - c)

/-- Specialization through a track window. -/
def Section.Fam.rider (a b : ℝ → F) (x : F.Generic) : ℝ → F :=
  fun t => a t ⊔ (b t ⊓ F.rep x)

end OAI.NumberTheory.Langlands.BlochKato
