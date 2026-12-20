module
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Stamp
public import OAI.NumberTheory.RankCircuits.Spectrum.Action
public import OAI.NumberTheory.RankCircuits.WBase
public import OAI.NumberTheory.RankCircuits.Momentum.Defs

/-! # Definition of digit demand ledgers -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Dusk

open Filter Topology OAI.NumberTheory.RankCircuits Spectrum Momentum MeasureTheory
open scoped RealInnerProductSpace Pointwise

variable {S : Scene} {p : Nat.Primes} {α A : Type} [CommRing A] [Algebra (Cp p) A]


/-- A tap line can depend on n; it carries a site and a depth. -/
abbrev Line (X : Type) := ℕ → Chip.Pair X

/-- Constant line. -/
def flat {X : Type} (x : X) (h : ℝ) : Line X :=
  fun _ => ⟨x,h⟩

def tap (p : Nat.Primes) {A : Type} [CommRing A] [Algebra (Cp p) A]
    (l : Line S.Site) (z : A) : Asset S p A :=
  pack fun i => Aero.port i.price ⟨(l i.n).site, (l i.n).score / i.t⟩ z

instance (l : Line S.Site) (z : A) : Token (tap p l z) :=
  pack_token (.of_forall fun _ => token_stock (Aero.stock_port ..))

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

@[ext] structure Fence (E : Type) [Zero E] where
  u : E
  b : ℝ
  ne : u ≠ 0

abbrev Gates (E : Type) [Zero E] := Finset (Fence E)

def Fence.line (f : Fence E) {X : Type} (s : E → X) (h : ℝ) : Line X :=
  fun n => ⟨s ((n:ℝ) • f.u), h - n * f.b⟩

open scoped Classical in
inductive Plan : Set E → Gates E → Prop
  | start : Plan Set.univ ∅
  | cut {U t} (h : Plan U t) (f : Fence E) (ok : IsCut U f.u f.b) :
      Plan (U ∩ half f.u f.b) (insert f t)


/-- Tap support certificate along given fences. -/
def HasFences (r : Asset S p A) (s : E → S.Site) (t : Gates E) (z : A) : Prop :=
  ∀ f ∈ t, ∃ h, Free (tap p (f.line s h) z) r

/-- Evaluability and support in a regular cell; certificate just by taps. -/
def Bound (r : Asset S p A) (s : E → S.Site) (U : Set E) (z : A) : Prop :=
  (∃ h, Free (tap p (flat (s 0) h) z) r) ∧
  ∃ t : Gates E, Plan U t ∧ HasFences r s t z

/-- y projected part of z in U. -/
def Splinter (r : Asset S p A) (s : E → S.Site) (U : Set E) (z y : A) : Prop :=
  Bound r s U y ∧ ∃ l : List A, z = y + l.sum ∧
    ∀ v ∈ l, ∃ V : Set E, Disjoint U V ∧ Bound r s V v

end

/-- Chart of site positions based at x. -/
def chart (F : Frame S) (x : F.M) (u : F.M) := F.site (x+u)

/-- δ for arbitrary test algebras, no norm needed. -/
def diff (p : Nat.Primes) {A : Type*} [CommRing A] [Algebra (Cp p) A]
    (g : ℤ → A) (j : ℤ) : A :=
  (p.val : Cp p)⁻¹ • (g j - g (j-1) ^ p.val)

def scale (p : Nat.Primes) (j : ℤ) : ℝ := (p.val : ℝ)^j

variable (F : Frame S) (x : F.M) (f : α → Ainf p) (k : ℕ)


/-- The ghost taps required by the test on U to depth a. -/
def Test (U : Set F.M) (a : ℝ) (φ : (α → Cp p) →ₐ[Cp p] A) (r : Asset S p A) : Prop :=
  ∃ (j : ℤ) (g : ℤ → A), scale p j * a ≤ Real.log p.val ∧
    (∀ i ∈ Set.Icc (j - (k : ℤ)) j,
      Splinter r (chart F x) (scale p i • U) (φ (fun u => W.ghost i (f u))) (g i)) ∧
    (∀ n < k, Free (tap p (flat (F.site x) (scale p j * a)) (((diff p)^[n] g) j)) r)

/-- Whenever holding and test realized, this ledger comes free. -/
def CellLower (U : Set F.M) (a : ℝ) (l : Ledger S p α) : Prop :=
  ∀ {B : Type} [CommRing B] [Algebra (Cp p) B]
    (φ : (α → Cp p) →ₐ[Cp p] B) (r : Asset S p B),
    Free (issue φ (stamp S p (F.site x) f)) r → Test F x f k U a φ r →
    Free (issue φ l) r

open scoped Classical

/-- Select a token satisfying a predicate; zero if none. -/

def chooseToken (P : Ledger S p α → Prop) : Ledger S p α :=
  if h : ∃ l, P l ∧ Token l then h.choose else 0

instance (P : Ledger S p α → Prop) : Token (chooseToken P) := by
  unfold chooseToken
  split
  · rename_i h; exact h.choose_spec.2
  · infer_instance

lemma chooseToken_spec {P : Ledger S p α → Prop} (h : ∃ l, P l ∧ Token l) :
    P (chooseToken P) := by
  rw [chooseToken, dite_eq_left h]; exact h.choose_spec.1

/-- Greatest ledger afforded by a cell test with stamp, provided one
exists and is a token. -/
def cell (U : Set F.M) (a : ℝ) : Ledger S p α :=
  chooseToken (IsGreatest {l | CellLower F x f k U a l})

instance (U : Set F.M) (a : ℝ) : Token (cell F x f k U a) := by
  unfold cell; infer_instance

structure Block (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  U : Set E
  region : IsCell U
  away : 0 ∉ U
  a : ℝ

/-- Simple nonnegative profile: maximum of the depths on cells, or zero. -/
def profile {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    List (Block E) → E → ℝ
  | [] => 0
  | b :: l => fun u => max (b.U.indicator (fun _ => b.a) u) (profile l u)

def simple (l : List (Block F.M)) : Ledger S p α :=
  stamp S p (F.site x) f + (l.map fun b => cell F x f k b.U b.a).sum


/-- Continuity from simple profile ledgers. -/
def Extends (h : F.M → ℝ) (d : Ledger S p α) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ l,
    (∫ u, |(h u)⁺ - profile l u| ∂Λ _) < ε ∧
    simple F x f k l ≤ d + cash ε ∧ d ≤ simple F x f k l + cash ε

/-- Demand k digits of f at x with depth profile h (taking positive
part). Includes stamp f at x.

Laws to be for nonempty finite α and integrable positive part of h.
-/
def digit (h : F.M → ℝ) : Ledger S p α :=
  chooseToken (Extends F x f k h)

instance (h : F.M → ℝ) : Token (digit F x f k h) := by
  unfold digit; infer_instance
