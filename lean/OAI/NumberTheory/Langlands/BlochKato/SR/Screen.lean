module

public import OAI.NumberTheory.Langlands.BlochKato.Engine.Orient
public import OAI.NumberTheory.Langlands.BlochKato.Cal.Pattern
public import OAI.NumberTheory.Langlands.BlochKato.Cal.Shuttle
public import OAI.NumberTheory.Langlands.BlochKato.SR.Cast
public import OAI.NumberTheory.Langlands.Reel.Surface
public import OAI.NumberTheory.Langlands.BlochKato.GroveDefs
public import OAI.NumberTheory.Langlands.UFrame.NSABasic
public import OAI.NumberTheory.Langlands.BlochKato.SR.Stakes
public import OAI.ArithmeticGeometry.Langlands.Word.Card

/-!
# SR sequence and arenas

Paper 9 SR §§20-24,32, omitting unused pieces
and simplifying as described there. This file is data/interfaces only.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Cal Lab EN

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    {n m top : ℕ}

/-- Tate colors in use in a game. -/
abbrev Shade (top : ℕ) : Type := Set.Icc (-(top:ℤ)) (top:ℤ)

abbrev Shade.nat (j : ℕ) (h : j ≤ top) : Shade top :=
  ⟨j, by constructor <;> omega⟩

abbrev Shade.central (top : ℕ) : Shade top := .nat 0 (Nat.zero_le _)

def Shade.turn (o : Bool) (j : Shade top) : Shade top :=
  if o then ⟨-j.val, neg_le_neg j.prop.2, neg_le.mp j.prop.1⟩ else j

/-- Shape family. -/
abbrev Blocks (n top : ℕ) : Marker Unit (Shade top) → Type :=
  Marker.shape (fun _ => n)

/-- Name for a marker list. -/
abbrev Kit (n top : ℕ) := Rack (Blocks n top)


/-- Matrix singleton kit. Side false=D, true=C. -/
abbrev kit (n : ℕ) (b : Bool) (j : Shade top) (l : Fin 20) : Kit n top where
  ι := Entries n
  stack := if b
    then Stack.single (Blocks n top) ⟨.c () j, l⟩
    else Stack.single (Blocks n top) ⟨.d () j, l⟩

/-- Oriented singleton (orientation o=true: swap sides and negate colors). -/
abbrev portKit (n : ℕ) (o b : Bool) (j : Shade top) (l : Fin 20) : Kit n top :=
  kit n (o ^^ b) (j.turn o) l

abbrev centerKit (n top : ℕ) (b : Bool) (l : Fin 20) : Kit n top :=
  kit n b (.central _) l


variable (B : Movie K n m) (S : Roll K)

@[instance_reducible] def Cast.pattern {B : Movie K n m} (s : Cast B)
    (top : ℕ) : Pattern B.C B.D where
  R := Unit
  J := Shade top
  n _ := n
  blocks _ := ⟨s.n_pos.ne'⟩
  F := B.F
  τ _ := B.τ
  j₀ := .central _
  e j := 4 * n * B.d + 1 + top + j.val

theorem Cast.pattern_valid {B : Movie K n m} (s : Cast B) (top : ℕ) :
    (s.pattern top).Valid B.d := by
  have h (j : Shade top) : 4 * (n:ℤ) * B.d < (s.pattern top).e j := by
    have := j.prop.1
    simp only [pattern]
    omega
  refine ⟨s.film, fun _ => s.tint, s.d_pos, ?_, fun _ j => h j⟩
  intro j
  refine lt_of_le_of_lt ?_ (h j)
  gcongr
  have := s.n_pos
  omega

/-- Hidden register. -/
abbrev hidden (k : ℕ) : ALab finiteKit :=
  .ofFinite ((Reel.HidIx n m × Fin n) → B.D.W k)

/-- One marker block. -/
abbrev block (k : ℕ) : ALab finiteKit :=
  .ofFinite (Entries n → B.D.W k)

/-- Marker coordinates for a kit. -/
abbrev markers (k : ℕ) (a : Kit n top) : ALab finiteKit :=
  .ofFinite (a.ι → B.D.W k)

/-- Combined hidden + marker register. -/
abbrev register (k : ℕ) (a : Kit n top) : ALab finiteKit :=
  (hidden B k).prod (markers B k a)


/-- One fixed catalyst and calibration sequence.
* Entry coordinates have thermal squared speed 1/n² per word.
* `rig` is the permanent pair of references.
* `d` is a working temperature; aperture leases through `top`
  for thickness up to `2*d`.
* `price` is a cost constant for bare pulses (at fixed Tate budget),
  independent of how high `top` has to be.
* `ζ` bounds the limiting total longitude of the permanent references
  (both sides added).
-/
structure Screen where
  cast : Cast B
  top : ℕ
  I : Type
  U : UFrame I
  k : I → ℕ
  E : ∀ i, Engine (B.C.surface S (k i))
  pick : ∀ i, ℂ → B.D.W (k i)
  loom : ∀ i, Shuttle (Blocks n top) (B.D.W (k i)) (E i).X
  rig : ∀ i, (E i).remote.Refs (hidden B (k i)).lab
  d : ℝ
  price : ℝ
  ζ : ℝ

variable {B S} (T : Screen B S)

namespace Screen

open Probability.Langlands

abbrev pattern := T.cast.pattern T.top
abbrev music := T.cast.music S
abbrev view (o : Bool) (i : T.I) := (T.E i).orient o

abbrev R := Kit n T.top
abbrev Y (i : T.I) := hidden B (T.k i)
abbrev reg (i : T.I) (a : T.R) := register B (T.k i) a

/-- Word states. -/
abbrev W (i : T.I) (a : T.R) := State (T.E i).X (T.reg i a).lab

abbrev chart (i : T.I) (a : T.R) :
    Cov.Point a.ι → State (T.E i).X (markers B (T.k i) a).lab :=
  T.loom i a.stack

def refs (o : Bool) (i : T.I) : (T.view o i).remote.Refs (T.Y i).lab := by
  cases o
  · exact T.rig i
  · exact (T.E i).remote.flipRefs (T.rig i)

end Screen


/-- At an anchor prime, with a finite stake schedule. -/
structure Venue where
  p : Nat.Primes
  pair : ∀ i : T.I, B.C.Pair B.D n m (T.k i)
  s : Stakes

/-- Pressure and edit arena at one anchor (after taking the word limit).
* `g`: grove with baseline degrees incorporating stakes.
* `bare`: permanent degrees before stake edits (same domains).
* `warm`: signed total heat.
* `rep`: representatives of points at words; to lift values through
  `bare`, choose better representatives by degree recovery.
-/
structure Arena extends Venue T where
  g : Grove (Blocks n T.top)
  bare (a : T.R) : DegreePair (g.X a)
  warm (a : T.R) : g.X a → ℝ → g.X a
  rep : ∀ i : T.I, ∀ {a : T.R}, g.X a → T.W i a

end OAI.NumberTheory.Langlands.BlochKato.SR
