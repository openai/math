module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthFarRecipe
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthScatterLabel
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzDef
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcScale
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EvRW

/-! # Kinematics tests on the gate optics (Far.1, Beam.4)

* `Clear`: recipe and label well-formedness; integer-combination null tests.
* `Filters`: wire path condition. Three consecutive switches with pair-span tests,
  transversality of the three integration variables (`Triple.det`) and a width pattern.

We ask for the tests on words of bounded length, for each fixed bound.
Saturation upgrades to an infinite cutoff where needed (see
`Fifth.Far.Placement`).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

def Optic.labels (o : Optic) (g : Addr) : Addr → Label :=
  fun a => o.label ⟨g, a⟩

namespace Far

def momentum (L : Addr → Label) (w : Word) : X 4 :=
  eval (fun a => (L a).cov) w

def nullTest (L : Addr → Label) (w : Word) : ℝ :=
  (mink 3).bil (momentum L w) (momentum L w)

def Row.Resonant (r : Row) (L : Addr → Label) : Prop :=
  ∑ j, sign j • (L (r.leaf j)).cov = (L r.out).cov

def Recipe.Resonant (c : Recipe) (L : Addr → Label) : Prop :=
  ∀ i ∈ c.keys, (c.row i).Resonant L

def NullGapAt (K : Scale) (N : ℋ ℕ) (c : ℋ Recipe) (S : ℋ (Finset Addr))
    (L : ℋ (Addr → Label)) : Prop :=
  ∀ w : ℋ Word, Ev (w.support ⊆ S ∧ c.Mixed w ∧ mass w ≤ N) → K.Lo 0 (nullTest L w)

/-- Momentum of a mixed word is non-null with gap. -/
def NullGap (K : Scale) (c : ℋ Recipe) (S : ℋ (Finset Addr))
    (L : ℋ (Addr → Label)) : Prop :=
  ∀ n : ℕ, NullGapAt K n c S L

def PairGapAt (K : Scale) (N : ℋ ℕ) (c : ℋ Recipe) (S : ℋ (Finset Addr))
    (L : ℋ (Addr → Label)) (a b : ℋ Addr) : Prop :=
  ∀ w : ℋ Word, Ev (w.support ⊆ S ∧ ¬ c.InPair a b w ∧ mass w ≤ N) →
    ∀ u v : ℋ ℝ, K.Lo 0 (momentum L w - u • (L a).cov - v • (L b).cov)

/-- Momentum stays away from the span of the pair, unless the word
is equivalent to one supported on the pair. -/
def PairGap (K : Scale) (c : ℋ Recipe) (S : ℋ (Finset Addr))
    (L : ℋ (Addr → Label)) (a b : ℋ Addr) : Prop :=
  ∀ n : ℕ, PairGapAt K n c S L a b

def Recipe.Uniform (c : Recipe) : Prop :=
  ∀ i ∈ c.keys, ∀ j ∈ c.keys, (c.row i).n = (c.row j).n

/-- Gate recipe, label regularity and word tests. Circuit-side compactness
bounds on directions and frequencies can be stronger. -/
structure Clear (K : Scale) (c : ℋ Recipe) (ins outs : ℋ (Finset Addr))
    (L : ℋ (Addr → Label)) : Prop where
  uniform : Ev c.Uniform
  wf : Ev (c.WF ins outs)
  ok : Ev (∀ a ∈ ins ∪ outs, (L a).Ok)
  freq : ∀ a : ℋ Addr, Ev (a ∈ ins ∪ outs) → K.Mag 0 (L a).freq
  sep : ∀ a b : ℋ Addr, Ev (a ∈ ins ∪ outs ∧ b ∈ ins ∪ outs ∧ a ≠ b) →
    K.Lo 0 ((L a).dir - (L b).dir)
  resonant : Ev (c.Resonant L)
  gap : NullGap K c (ins ∪ outs) L

def ClearBoard (K : Scale) (b : ℋ Board) (C : ℋ Book) (O : ℋ Optic) : Prop :=
  ∀ g : ℋ Addr, Ev (g ∈ b.gates) →
    Clear K (C g) (b.node g).ins (b.node g).outs (O.labels g)

/-- One switch. -/
@[ext] structure Step where
  minus : Label
  plus : Label
deriving Inhabited

def Step.Ok (s : Step) : Prop :=
  s.minus.Ok ∧ s.plus.Ok ∧ s.minus.dir ≠ s.plus.dir

/-- Three consecutive switches with affine transmission between them.
Used also for the smoothing mechanism. -/
@[ext] structure Triple where
  p : Step
  q : Step
  r : Step
  pq : Tx
  qr : Tx
deriving Inhabited

namespace Step
variable (s : Step)

/-- Integrating backwards along output ray. -/
def back (y : X 3) (t : ℝ) : X 3 := s.minus.proj.mv (s.plus.rayAt y t)

def A : Mat 3 := s.minus.proj.mm s.plus.lift
def v : X 3 := s.minus.proj.mv s.plus.ray

end Step

namespace Triple
variable (T : Triple)

/-- Composite backwards label map with three integration variables.
Times in forward order. -/
def back (y t : X 3) : X 3 :=
  T.p.back (T.pq.back (T.q.back (T.qr.back (T.r.back y (t 2))) (t 1))) (t 0)

def pqA : Mat 3 := T.p.A.mm T.pq.A.inv
def qrA : Mat 3 := T.q.A.mm T.qr.A.inv

/-- Linear part in `y`. -/
def A : Mat 3 := T.pqA.mm (T.qrA.mm T.r.A)

/-- Linear part in `t`. -/
def B : Mat 3 := Mat.tp ![T.p.v, T.pqA.mv T.q.v, T.pqA.mv (T.qrA.mv T.r.v)]

def det : ℝ := T.B.det

end Triple

def step (b : Board) (o : Optic) (p q : Port) : Step :=
  ⟨o.label (b.dst p), o.label q⟩

def triple (b : Board) (o : Optic) (p q r s : Port) : Triple :=
  ⟨step b o p q, step b o q r, step b o r s, o.tx q, o.tx r⟩

/-- First `d` wires form a path. -/
def WirePath (b : Board) (p : ℕ → Port) (d : ℕ) : Prop :=
  (∀ i, i < d → b.IsWire (p i)) ∧
  ∀ i, i + 1 < d → (b.dst (p i)).gate = (p (i + 1)).gate

section
variable (K : Scale) (b : ℋ Board) (C : ℋ Book) (O : ℋ Optic)

def PairStep (p q : ℋ Port) : Prop :=
  PairGap K (C q.gate) (b.slots (.gate q.gate)) (O.labels q.gate) (b.dst p).label q.label

structure FiltersAt (p q r s : ℋ Port) : Prop where
  pq : PairStep K b C O p q
  qr : PairStep K b C O q r
  rs : PairStep K b C O r s
  transv : K.Lo 0 (triple b O p q r s).det
  thick : Ev (b.thick q = true ∧ b.thick r = true ∧ b.thick s = false)

/-- Filter condition. The depth bound `d` must be standard (can depend on Epoch).
Only triples used to certify a filter need pair-span tests. -/
def Filters : Prop :=
  ∃ d : ℕ, ∀ p : ℋ (ℕ → Port), Ev (WirePath b p d) →
    ∃ i : ℕ, i + 3 < d ∧ FiltersAt K b C O (p i) (p (i + 1)) (p (i + 2)) (p (i + 3))

end

/-- Null-test gaps at print vertices.
`g` is the inverse metric matrix, `P` are covectors. -/
def PrintGap (K : Scale) (S : ℋ (Finset Addr)) (g : ℋ (Mat 4)) (P : ℋ (Addr → X 4)) : Prop :=
  ∀ (n : ℕ) (w : ℋ Word), Ev (w.support ⊆ S ∧ Recipe.empty.Mixed w ∧ mass w ≤ n) →
    K.Lo 0 (g.bil (eval P w) (eval P w))

/-! ## Eventual-equality congruences -/

section
open scoped EvRW
variable {K : Scale} {c c' : ℋ Recipe}
  {s s' t t' : ℋ (Finset Addr)} {L L' : ℋ (Addr → Label)} {a b a' b' : ℋ Addr}

theorem NullGap.congr (h : NullGap K c s L)
    (hc : Ev (c = c')) (hs : Ev (s = s')) (hL : Ev (L = L')) :
    NullGap K c' s' L' := by
  evrw [← hc, ← hs, ← hL]
  exact h

theorem PairGap.congr (h : PairGap K c s L a b)
    (hc : Ev (c = c')) (hs : Ev (s = s')) (hL : Ev (L = L'))
    (ha : Ev (a = a')) (hb : Ev (b = b')) :
    PairGap K c' s' L' a' b' := by
  evrw [← hc, ← hs, ← hL, ← ha, ← hb]
  exact h

theorem Clear.congr (h : Clear K c s t L)
    (hc : Ev (c = c')) (hs : Ev (s = s')) (ht : Ev (t = t')) (hL : Ev (L = L')) :
    Clear K c' s' t' L' := by
  evrw [← hc, ← hs, ← ht, ← hL]
  exact h

end

end Far

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
