module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Pins
public import OAI.NumberTheory.Langlands.Reel.Film

/-!
# The representation and twist list for a run of calibration

“Two-ended matrix calibration” and “Matrix sources...”.
Use finitely many representations, levels, colors. `e j` = offset + color j, for
a sufficiently large offset; this picks the target. Integer powers in the word ring
are used **only on units**.

Coordinates: as in the Reel library, `g : C.A k` is the *reading* label of a
relative position; `z` in the base time group is the corresponding position, BEFORE
the inverse that goes into the reading.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  (C : Reel K) (D : Hub)

/-- Calibration pattern, with reading label conventions of `Reel.record`. -/
structure Pattern where
  R : Type
  [reps : Fintype R]
  J : Type
  [colors : Fintype J]
  n : R → ℕ
  [blocks : ∀ r, NeZero (n r)]
  F : C.Film D
  τ : (r : R) → C.Tint D (n r)
  j₀ : J
  e : J → ℤ

attribute [instance] Pattern.reps Pattern.colors Pattern.blocks

variable {C D}

namespace Pattern

variable (P : Pattern C D)

structure Valid (d : ℕ) : Prop where
  film : P.F.Valid
  tint (r : P.R) : (P.τ r).Valid d
  pos : 0 < d
  shift (j : P.J) : 4 * d < P.e j
  large (r : P.R) (j : P.J) : 4 * (P.n r : ℤ) * d < P.e j

abbrev shape : Marker P.R P.J → Type := Marker.shape P.n

/-- Single-marker stack. -/
def stamp (a : Kind P.R P.J) (l : Fin 20) : Stack P.shape (a.shape P.n) :=
  Stack.single P.shape ⟨a, l⟩

variable {k : ℕ}

def wr (j : P.J) (g : C.A k) : D.W k :=
  ((P.F.omega k g ^ (-P.e j) : (D.W k)ˣ) : D.W k)

def glow (j : P.J) (z : TimeGroup C.base.G) : ℂ :=
  Real.exp (P.e j * z.1.toAdd)

end Pattern

/-! ## Primitive leg graphs -/

/-- Local readings as a relation. `L S T A M` for source stack S, target stack T,
word matrix A, complex matrix M. Using a relation here lets us state the same table
for pre-wiring primitive moves and for the derived wiring circuits. -/
abbrev EdgeSet {κ : Type} (E : κ → Type) {I : Type} (W : I → Type) :=
  ∀ {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n],
    Stack E m → Stack E n → ((i : I) → Matrix n m (W i)) → Matrix n m ℂ → Prop

variable {I : Type} (P : Pattern C D)

/-- The three primitive leg graphs published by calibration. `z` is the
*limiting* position on the base. Level 1 here suffices since levels can
be wired together by scalar moves.

* C to target: Tate-twisted identity.
* D to target: Tate-twisted left representation.
* C to scalar auxiliary target: Tate-twisted trace against inverse.
-/
structure LegTable (k : I → ℕ) (L : EdgeSet P.shape (fun i => D.W (k i)))
    (g : ∀ i, C.A (k i)) (z : TimeGroup C.base.G) : Prop where
  scalar (r : P.R) (j : P.J) :
    L (P.stamp (.c r j) 1) (P.stamp (.t r) 1)
      (fun i => P.wr j (g i) • (1 : Matrix (Sq (P.n r)) (Sq (P.n r)) _))
      (P.glow j z • (1 : Matrix (Sq (P.n r)) (Sq (P.n r)) ℂ))
  op (r : P.R) (j : P.J) :
    L (P.stamp (.d r j) 1) (P.stamp (.t r) 1)
      (fun i => P.wr j (g i) • opPin ((P.τ r).V (k i) (g i)))
      (P.glow j z • opPin ((P.τ r).U z))
  row (r : P.R) (j : P.J) :
    L (P.stamp (.c r j) 1) (P.stamp .target 1)
      (fun i => P.wr j (g i) • rowPin ((P.τ r).V (k i) (g i)⁻¹))
      (P.glow j z • rowPin ((P.τ r).U z⁻¹))

open Filter
open scoped Topology

/-- Primitive generic graphs, not involving a leg. All shears here go **forwards**:
wiring can remove this order requirement.

The kernel `pick` rounds complex coefficients to word coefficients. Its values may
be chosen units even if rounding to zero on the complex side. We also include the
product with a fixed coefficient (`clear`) for clearing denominators.
-/
structure BaseTable (k : I → ℕ) (q : Filter I) (pick : ∀ i, ℂ → D.W (k i))
    (L : EdgeSet P.shape (fun i => D.W (k i))) : Prop where
  fixed (a : Kind P.R P.J) {l t : Fin 20} (lt : l < t) (b : D.R) :
    L (P.stamp a l) (P.stamp a t)
      (fun i => D.red (k i) b • (1 : Matrix (a.shape P.n) _ _))
      (D.active b • (1 : Matrix (a.shape P.n) _ ℂ))
  clear (a : Kind P.R P.J) {l t : Fin 20} (lt : l < t) (b : D.R)
      {u : I → ℂ} {z : ℂ} (hu : Tendsto u q (𝓝 z)) :
    L (P.stamp a l) (P.stamp a t)
      (fun i => (D.red (k i) b * pick i (u i)) • (1 : Matrix (a.shape P.n) _ _))
      ((D.active b * z) • (1 : Matrix (a.shape P.n) _ ℂ))
  column (r : P.R) :
    L (P.stamp .source 1) (P.stamp (.d r P.j₀) 1)
      (fun _ => colPin 1) (colPin 1)

variable {P} {k : I → ℕ} {q : Filter I} {pick : ∀ i, ℂ → D.W (k i)}
  {L L' : EdgeSet P.shape (fun i => D.W (k i))}

lemma BaseTable.round (h : BaseTable P k q pick L) (a : Kind P.R P.J)
    {l t : Fin 20} (lt : l < t)
    {u : I → ℂ} {z : ℂ} (hu : Tendsto u q (𝓝 z)) :
    L (P.stamp a l) (P.stamp a t)
      (fun i => pick i (u i) • (1 : Matrix (a.shape P.n) _ _))
      (z • (1 : Matrix (a.shape P.n) _ ℂ)) := by
  simpa only [map_one, one_mul] using h.clear a lt 1 hu

lemma BaseTable.imp (h : BaseTable P k q pick L)
    (e : ∀ {m n} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
      {S T A B}, L (m := m) (n := n) S T A B → L' S T A B) :
    BaseTable P k q pick L' where
  fixed a _ _ lt b := e (h.fixed a lt b)
  clear a _ _ lt b _ _ hu := e (h.clear a lt b hu)
  column r := e (h.column r)

lemma LegTable.imp {g z} (h : LegTable P k L g z)
    (e : ∀ {m n} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
      {S T A B}, L (m := m) (n := n) S T A B → L' S T A B) :
    LegTable P k L' g z where
  scalar r j := e (h.scalar r j)
  op r j := e (h.op r j)
  row r j := e (h.row r j)

end OAI.NumberTheory.Langlands.BlochKato.Cal
