module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Concerto.Cascade.Flow

/-!
# Evaluating equations
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Set Filter Scale Amp
open scoped NNReal ENNReal Topology

namespace Concerto

/-- Default batch for the Probe reflection tests. -/
abbrev seats (n : ℕ) := Fin (max 1 (n^4))

variable {E : Point} {C : Concerto E Amp.w} {T : Zoom E} {I : ℕ → Type}

/-- A signal has at most polynomially many nonzero rows. -/
def Sparse (C : Concerto E Amp.w) (z : C.Signal T I) : Prop :=
  ∃ s : ∀ n, Finset (I n), POL' (fun n => ((s n).card : ℝ)) ∧ Silent T s z

/-- Bound on a set of scores (no compatibility required). -/
def BoundedBy (C : Concerto E Amp.w) (D : Set C.Score) (r : ℝ≥0) : Prop :=
  ∀ z ∈ D, ∀ x, z x ∈ (C.line x).ball r

namespace Cascade

variable (F : Cascade C T I)

/-- All signals coming from a score predicate are accepted by solving threads. -/
def Hears (S : Finset ℕ) (η : ℝ) (D : Set C.Score) : Prop :=
  ∀ z, Rows T (fun _ => D) z → ∃ q, F.Lines S η q ∧ F.Accepts z q

/-- Raw-edge test at Probe stages on pairs in an Arch predicate.
Called on the orbit of an Arch test-pair. -/
def Check {x y} (a : C.Edge x y) (R : Set (C.Stream x × C.Stream y)) : Prop :=
  ∀ k, Probe k → ∀ (u : C.Song T I x) (v : C.Song T I y),
    (∀ᶠ s in T.env, ∀ i, (T.rep u s i, T.rep v s i) ∈ R) →
    F.Resonates (fun _ => a) k (C.readSong x k u) (C.readSong y _ v)

/-- Positive evaluation laws for the slow weight.
Thread readings and matches are obtained at all fine/driving stages.
Negative reflection via all epochs supplies converses at Arch level. -/
structure Evaluates (P : Tactus C) : Prop where
  edge {x y} {e : ℕ → C.Edge x y} {k} (hk : P.Drive e k)
      {r} {u : C.Song T I x} {v : C.Song T I y}
      (h : ∀ᶠ s in T.env, ∀ i, T.rep u s i ∈ (C.tune x).ball r ∧
        T.rep v s i ∈ (C.tune y).ball r ∧
        C.Horizontal (e (T.idx s)) (T.rep u s i) (T.rep v s i))
      {a : ∀ n, Finset (I n)} (size : POL' (fun n => ((a n).card : ℝ)))
      (hu : Silent T a u) (hv : Silent T a v) :
    F.Resonates e k (C.readSong x k u) (C.readSong y _ v)
  solve {S η r} (η' : 0 < η) {z : C.Signal T I} (sp : C.Sparse z)
      (h : Rows T (fun _ => C.Ball S (P.tests η) r) z) :
    ∃ q, F.Lines S η q ∧ F.Accepts z q

/-- Single-score test by forks: apply the score across the batch
through all row-varying moves. -/
def Takes (S : Finset ℕ) (η : ℝ) (z : C.Score) : Prop :=
  ∀ m : Fork T I, ∃ q, F.Lines S η q ∧ F.Accepts (m.act (fun _ => z)).val q

variable {F} {x y : ℕ} {a : C.Edge x y} {S : Finset ℕ} {η : ℝ}

theorem Hears.takes {D} (h : F.Hears S η D) (st : E.Stable D) {z} (p : z ∈ D) :
    F.Takes S η z :=
  fun m => h _ ((m.act (fun _ => z)).rows.mpr (.of_forall fun _ => st _ p))

theorem Check.fork {u : C.Stream x} {v : C.Stream y}
    (h : F.Check a (MulAction.orbit E.M (u,v))) {k} (p : Probe k)
    (m : Fork T I) :
    F.Resonates (fun _ => a) k
      ((m.act fun _ => u).read k).val
      ((m.act fun _ => v).read _).val :=
  h k p _ _ <|
    ((m.act fun _ => u).test₂ (m.act fun _ => v)
      (fun _ b c => (b,c) ∈ MulAction.orbit E.M (u,v))).mpr
      (.of_forall fun s => ⟨m s,rfl⟩)
