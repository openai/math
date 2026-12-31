module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Script
public import OAI.NumberTheory.Langlands.BlochKato.TP.Volume
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Excellent

/-!
# Pad formation interface

From finite-stage measured packet models of a script, construct a single
packet model on infinite axes with specified tacit widths.
-/

@[expose] public section
noncomputable section
open Filter
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pad

/-- A bundled measured packet budget. -/
structure Space (U : Type) [AddCommGroup U] [Lattice U] where
  R : Type
  [ring : CommRing R]
  [reduced : IsReduced R]
  E : Point
  [modl : Module E.R R]
  B : Budget R U
  [resonates : B.toSpectrum.Resonates E]
  [finiteLength : B.FiniteLength E]

attribute [instance] Space.ring Space.reduced Space.modl Space.resonates Space.finiteLength

/-- Static fixed letters at required charges and with required equations. -/
structure Singing {U T : Type} [AddCommGroup U] [Lattice U] {R : Type} [CommRing R]
    (B : Budget R U) (E : Point) [Module E.R R]
    (letter : T → R) (charge : T → U) (eqns : Set (Spec.Word T)) : Prop where
  static (t : T) : B.Static (letter t)
  fixed (t : T) (m : E.M) : m • letter t = letter t
  mem (t : T) : letter t ∈ B.box (charge t)
  eval (p) : p ∈ eqns → p.eval letter = 0

/-- Pointwise-valid equations for a stream word. -/
def HoldsAt {T : Type} (p : Spec.Word (ℕ → T)) (n : ℕ) (eqns : Set (Spec.Word T)) : Prop :=
  ∀ {R : Type} [CommRing R] (f : T → R), (∀ w ∈ eqns, w.eval f = 0) →
    p.eval (fun t => f (t n)) = 0

/-- Static fixed actions of letter streams with convergent charges,
satisfying equations which hold eventually. -/
structure Broadcasting {U T : Type} [AddCommGroup U] [Lattice U] [SMul ℝ U]
    {R : Type} [CommRing R] (B : Budget R U) (E : Point) [Module E.R R]
    (stream : (ℕ → T) → R) (charge : T → U) (eqns : ℕ → Set (Spec.Word T)) : Prop where
  static (t) : B.Static (stream t)
  fixed (t) (m : E.M) : m • stream t = stream t
  mem {t : ℕ → T} {u} {r : ℝ} {a : ℕ → ℝ} (ha : Tendsto a atTop (nhds r))
    (ht : ∀ᶠ n in atTop, charge (t n) = a n • u) : stream t ∈ B.box (r • u)
  eval (p) : (∀ᶠ n in atTop, HoldsAt p n (eqns n)) → p.eval stream = 0

variable {P : Type} [AddCommGroup P] [Lattice P] [Module ℝ P]

/-- Finite stage with n axes and n markers per axis (absolute costs). -/
structure Stage (A : Chart P) (s : Script P) (n : ℕ)
    extends Space (Local P n) where
  closed : B.layer.Closed
  volume : B.Volume E (dim n) A.localVol
  negative {c : Local P n} {i : Axes n} (h : A.lw i c < 0) (I : Band) :
    B.wire I c = ⊥
  shimmers : B.Shimmers
  letter : s.T → R
  singing : Singing B E letter (restrict n ∘ s.charge) (s.eqnAt n)

/-- Infinite-axes model. -/
structure Cosmic (A : Chart P) (w : Widths) (s : Script P)
    extends Space (Cost P) where
  excellent : Excellent A w B E
  letter : s.T → R
  singing : Singing B E letter s.charge s.eqn
  stream : (ℕ → s.T) → R
  stream_const (t : s.T) : stream (fun _ => t) = letter t
  broadcasting : Broadcasting B E stream s.charge s.eqnAt

/-- Finite stage hypothesis. -/
def Staged (A : Chart P) (s : Script P) : Prop :=
  ∀ᶠ n in atTop, Nonempty (Stage A s n)

/-- Padding theorem. -/
def Formation : Prop :=
  ∀ {P : Type} [AddCommGroup P] [Lattice P] [Module ℝ P]
    [IsOrderedAddMonoid P] [PosSMulMono ℝ P],
    (∃ e : P, Strong e) → ∀ {A : Chart P} {s : Script P}, Staged A s →
      ∀ w : Widths, Nonempty (Cosmic A w s)

end OAI.NumberTheory.Langlands.BlochKato.TP.Pad
