module

public import OAI.NumberTheory.Langlands.BlochKato.Sheets.Permit
public import OAI.NumberTheory.Langlands.BlochKato.Radar.JetLaws

/-!
# From arbitrary bounded slab tests to trajectories

A tilt tested in slabs beyond our trajectory class. This is to extend
`Sheets.Permit.Certificate` and hence also the energy and variance estimates.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Hedge
open Section Fam _root_.MeasureTheory Filter _root_.Topology Transverse Sheets
open scoped ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} {p : Nat.Primes}

/-- Candidate representatives on slabs. The parameter `t` is the order at pole index zero. -/
abbrev Strip (F : Fam B.D) (p : Nat.Primes) := PhasePair G p → ℝ → F

variable (R : Radar F) (M : F.Model) (L : Filter ℝ) (c : ℝ)

section Ray
variable (s : ℝ)

/-- Proposition for a strip bounded by anchors at pole indices ±c. -/
structure Box (X : Strip F p) : Prop where
  soft (t : ℝ) : Soft R (fun z => X z t)
  housed : ∀ᵐ z ∂legMeasure G p, Housed M p s c (X z)

/-- Signed codimension vs. the anchor, after normalization (for positive t). -/
def charge (X : Strip F p) (t) (z : PhasePair G p) :=
  s/t * (R.j p z M.val (X z t)).toReal - t/2

structure Level (X : Strip F p) : Prop extends Box R M c s X where
  center (u : Set (PhasePair G p)) (hu : MeasurableSet u) :
    Tendsto (fun t => ∫ z in u, charge R M s X t z ∂legMeasure G p) L (𝓝 0)

def gap (X Y : Strip F p) (t) (z : PhasePair G p) :=
  s/t * (R.j p z (X z t) (Y z t)).toReal

/-- Directed slab inclusion. Used only on bounded quotients
for soft inputs (in certificates we take n positive
and sufficiently large, getting finite gaps almost everywhere). -/
def Fits (X Y : Strip F p) :=
  Tendsto (fun t => ∫ z, gap R s X Y t z ∂legMeasure G p) L (𝓝 0)

/-- Shift to the right (deeper) by a, via just the horizontal cutoff.
Include the bottom anchor of the shifted window. -/
def shift (X : Strip F p) (a : ℝ) : Strip F p :=
  fun z t => F.monoCut p a 0 (X z t) ⊔ F.triangle p s (t+c+a) M.val

def Read (X : Strip F p) (a : ℝ) (k : PhasePair G p → F) :=
  ∀ l : (t : ℝ) → Permit.Band s t,
    Fits R L s (fun z t => Permit.span p (l t) (k z)) (shift M c s X a)

end Ray

variable {S : Finset Nat.Primes} {m : S → Mesh}

abbrev Strips (F : Fam B.D) {S : Finset Nat.Primes} (m : S → Mesh) :=
  (p : S) → (m p).Index → Strip F p

def basin {m : Mesh} (x : m.Index → Strip F p) : Basin F p := ⟨m, fun z s => x s z⟩

def trial (X : Strips F m) : Trial F S := fun p => basin (X p)

structure Tilt (X : Strips F m) : Prop where
  good (p : S) : p.val ∈ B.good
  level (p s) : Level R M L c s.val (X p s)

structure Recovered (X Y : Strips F m) : Prop where
  centers : Centers R M (trial Y)
  box (p s) : Box R M c s.val (Y p s)
  agrees (p s) : Fits R L s.val (X p s) (Y p s) ∧ Fits R L s.val (Y p s) (X p s)

def bill {m : Mesh} (P : Curve m) (k : PhasePair G p → F) (z) :=
  2 * (R.j p z M.val (k z)).toReal - ‖P‖^2

structure Coupons (X : Strips F m) (P : (p : S) → Curve (m p)) (cost : ℝ)
    (k : (p : S) → PhasePair G p → F) : Prop where
  allowed (p : S) : Permit.Allowed R M (k p)
  read (p s) : Read R M L c s.val (X p s) ((P p).eval s.val) (k p)
  limit : (∑ p : S, ∫ z, bill R M (P p) (k p) z ∂legMeasure G p) ≤ 2 * cost

structure Shape {S : Finset Nat.Primes} (m : S → Mesh) where
  A (p : S) : Curve (m p)
  pos (p s) : 0 < (A p).curv s

def Certificate (X : Strips F m) (A : Shape m) (cost : ℝ) :=
  ∃ᶠ n : ℝ in atTop, ∃ k, Coupons R M L c X (n • A.A) cost k

def panels (Y : Strips F m) (A : Shape m) : (trial Y).Panels :=
  fun p => ⟨SimpleFunc.const _ (A.A p), fun _ => A.pos p⟩

/-- With one certificate we can return to the trajectory class
in the very same slab. Every certificate transfers there. -/
def Recovery :=
  ∀ {S : Finset Nat.Primes} {m : S → Mesh} {X : Strips F m},
    Tilt R M L c X →
    (∃ A d, Certificate R M L c X A d) →
    ∃ Y, Recovered R M L c X Y ∧
      ∀ A d, Certificate R M L c X A d →
        Permit.Certificate R M (trial Y) (panels Y A) d

end OAI.NumberTheory.Langlands.BlochKato.Hedge
