module

public import OAI.MathematicalPhysics.NewtonianGravity.Four.Basic
public import Mathlib.Analysis.Normed.Lp.WithLp
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.MeasureTheory.Measure.Basic

@[expose] public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Four

/-- Open sets are exactly the predicates computable in *some* oracle. -/
class TopRep (α : Type) [Rep α] [TopologicalSpace α] : Prop where
  open_iff (s : Set α) : IsOpen s ↔ ∃ o, Comp o s

/-- Effectively open sets are effective unions of effectively closed sets, uniformly in
an integer index. -/
class EffReg (α : Type) [Rep α] : Prop where
  shrink {o : Oracle} {p : ℕ → α → Prop} (hp : Comp o p) :
    ∃ q : ℕ → ℕ → α → Prop, Comp o q ∧ ∀ i x, p i x ↔ ∃ n, ¬q i n x

/-! ## Real representations and cuts -/

noncomputable section

open scoped ENNReal

/-- For types viewed as subspaces of the extended line for speaking of lower and upper cuts. -/
class Cuts (α : Type) where
  val : α → EReal

instance : Cuts EReal := ⟨id⟩
instance : Cuts ℝ := ⟨fun x => x⟩
instance : Cuts ℝ≥0∞ := ⟨fun x => x⟩

/-- Strict lower cut. `Comp o (lower x)` means `x` is lower semicomputable (left-c.e.) in
`o`; using `Comp` on functions with values of the form `lower ...` gives uniform versions. -/
def lower {α : Type} [Cuts α] (x : α) (q : ℚ) : Prop := ((q : ℝ) : EReal) < Cuts.val x

/-- Likewise for upper semicomputability. -/
def upper {α : Type} [Cuts α] (x : α) (q : ℚ) : Prop := Cuts.val x < ((q : ℝ) : EReal)

instance : Rep EReal := Rep.via (fun x => (lower x, upper x))
instance : Rep ℝ := Rep.via Cuts.val
instance : Rep ℝ≥0∞ := Rep.via Cuts.val

/-! ## Individual codes -/

/-- Being a dyadic rational. -/
def Dyadic (x : ℝ) : Prop := ∃ n : ℕ, ∃ z : ℤ, x * 2 ^ n = z

/-- Bits after the binary point of `x - floor x`, terminating at dyadics. -/
def binary (x : ℝ) (n : ℕ) : Bool := decide (⌊x * 2 ^ (n + 1)⌋ % 2 = 1)

/-- Value of an initial segment of the bits. -/
def truncation (t : ℕ → Bool) (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range n, if t k then 2⁻¹ ^ (k + 1) else 0

/-- Fraction encoded by a tape of bits. -/
def fraction (t : ℕ → Bool) : ℝ := ⨆ n, (truncation t n : ℝ)

/-- Oracle consisting of floor and binary digits. (We use signed integer part with
nonnegative fractional part also for negative inputs.) -/
def realCode (x : ℝ) : Oracle
  | 0 => ⌊x⌋.toNat
  | 1 => (-⌊x⌋).toNat
  | k + 2 => (binary x k).toNat

end

/-! ## Normed spaces -/

section

variable {X Y : Type}

instance {p : ENNReal} [Rep X] : Rep (WithLp p X) :=
  Rep.via WithLp.ofLp

/-- Continuous-map computation is just uniform evaluation. -/
instance [TopologicalSpace X] [TopologicalSpace Y] [Rep X] [Rep Y] :
    Rep C(X, Y) := Rep.via (fun f => (f : X → Y))

/-- Effective metric. The second condition gives closure under arbitrarily precise
approximation with an effective certificate: one has a uniform procedure `g` that approximates
`f x` to error `q` given an index `i` passing the test `s (x,q,i)`, and for every positive `q`
there is such an index; then `f` itself is computable. -/
class EffMetric (E : Type) [PseudoMetricSpace E] [Rep E] : Prop where
  comp_dist : Comp 0 (dist : E → E → ℝ)
  approx {α ι : Type} [Rep α] [Rep ι] [Disc ι] {o : Oracle} {f : α → E}
    {s : Set (α × ℚ × ι)} {g : s → E}
    (hs : Comp o s) (hg : Comp o g)
    (hex : ∀ x q, 0 < q → ∃ i, (x, q, i) ∈ s)
    (herr : ∀ y : s, dist (f y.val.1) (g y) ≤ y.val.2.1) :
    Comp o f

/-- Effective real normed space operations. -/
class EffNormedSpace (E : Type) [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Rep E] :
    Prop extends EffMetric E where
  comp_zero : Comp 0 (0 : E)
  comp_add : Comp 0 ((· + ·) : E → E → E)
  comp_smul : Comp 0 ((· • ·) : ℝ → E → E)

end

section

/-- The Σ⁰_{n + 1} predicates relative to O. See `effS_zero`, `effS_succ`. -/
def EffS (o : Oracle) (n : ℕ) {α : Type} [Rep α] (p : α → Prop) : Prop :=
  Nat.rec (motive := fun _ => {β : Type} → [Rep β] → (β → Prop) → Prop)
    (fun q => Comp o q)
    (@fun _ ih β _ q => ∃ r : β × ℕ → Prop, ih r ∧ ∀ x, q x ↔ ∃ i, ¬ r (x, i))
    n p

/-- The Π⁰_{n + 1} predicates relative to O. -/
def EffP (o : Oracle) (n : ℕ) {α : Type} [Rep α] (p : α → Prop) : Prop :=
  EffS o n (fun x => ¬ p x)

variable {α : Type} [Rep α] {o : Oracle} {n : ℕ} {p q : α → Prop}

theorem effS_zero : EffS o 0 p ↔ Comp o p :=
  Iff.rfl

theorem effP_zero : EffP o 0 p ↔ Comp o (fun x => ¬ p x) :=
  Iff.rfl

theorem EffS.congr (hp : EffS o n p) (h : ∀ x, p x ↔ q x) : EffS o n q :=
  (funext fun x => propext (h x)) ▸ hp

theorem EffP.congr (hp : EffP o n p) (h : ∀ x, p x ↔ q x) : EffP o n q :=
  (funext fun x => propext (h x)) ▸ hp

theorem effS_not : EffS o n (fun x => ¬ p x) ↔ EffP o n p :=
  Iff.rfl

theorem effP_not : EffP o n (fun x => ¬ p x) ↔ EffS o n p := by
  simp [EffP]

theorem EffS.not (hp : EffS o n p) : EffP o n (fun x => ¬ p x) :=
  effP_not.mpr hp

theorem EffP.not (hp : EffP o n p) : EffS o n (fun x => ¬ p x) :=
  hp

/-- Unfolding one level into Σ only. -/
theorem effS_succ' : EffS o (n + 1) p ↔
    ∃ r : α × ℕ → Prop, EffS o n r ∧ ∀ x, p x ↔ ∃ i, ¬ r (x, i) :=
  Iff.rfl

theorem effS_succ : EffS o (n + 1) p ↔
    ∃ r : α × ℕ → Prop, EffP o n r ∧ ∀ x, p x ↔ ∃ i, r (x, i) := by
  rw [effS_succ']
  constructor
  · exact fun ⟨_, hr, h⟩ => ⟨_, hr.not, h⟩
  · exact fun ⟨_, hr, h⟩ => ⟨_, hr.not, by simpa using h⟩

theorem effP_succ : EffP o (n + 1) p ↔
    ∃ r : α × ℕ → Prop, EffS o n r ∧ ∀ x, p x ↔ ∀ i, r (x, i) := by
  rw [EffP, effS_succ']
  simp only [← not_forall, not_iff_not]

end

open MeasureTheory

/-- Representation by the measure functional (on opens, with values in the lower cuts). -/
noncomputable instance {α : Type} [Rep α] [MeasurableSpace α] : Rep (Measure α) :=
  Rep.via (fun μ : Measure α => fun s : Set α => lower (μ s))

/-- A prefix-free machine with oracle `o`. Its partial function is specified by its graph;
`enumerable` says the graph is c.e. in `o`, the standard definition of partial computability. -/
structure PrefixMachine (o : Oracle) where
  /-- Program `p` halts with output `i`. -/
  outputs (p : List Bool) (i : ℕ) : Prop
  enumerable : Comp o outputs
  /-- Prefix-freeness and single-valuedness. -/
  prefix_free : ∀ ⦃p q i j⦄, outputs p i → outputs q j → p <+: q → p = q ∧ i = j

namespace PrefixMachine

variable {o : Oracle} (U : PrefixMachine o)

/-- Program `p` halts. -/
def halts (p : List Bool) : Prop := ∃ i, U.outputs p i

/-- Simulation of `V` by `U` with prefix `c`, including the non-halting conditions. -/
def Simulates (V : PrefixMachine o) (c : List Bool) : Prop :=
  (∀ p i, U.outputs (c ++ p) i ↔ V.outputs p i) ∧ (∀ p, p <+: c → U.halts p → p = c)

/-- Universal by prefix simulation of every machine with this oracle. -/
def Universal : Prop := ∀ V, ∃ c, U.Simulates V c

open Classical

/-- Output weight of `i`. -/
noncomputable def mass (i : ℕ) : ℝ :=
  ∑' p, if U.outputs p i then (2⁻¹ : ℝ) ^ p.length else 0

/-- Halting probability. -/
noncomputable def prob : ℝ :=
  ∑' p, if U.halts p then (2⁻¹ : ℝ) ^ p.length else 0

end PrefixMachine

/-- `m` is the output law of some universal prefix-free machine in `o`. -/
def IsUniversalLaw (o : Oracle) (m : ℕ → ℝ) : Prop :=
  ∃ U : PrefixMachine o, U.Universal ∧ U.mass = m

/-- `x` is a universal halting probability in `o`. -/
def IsOmega (o : Oracle) (x : ℝ) : Prop :=
  ∃ U : PrefixMachine o, U.Universal ∧ U.prob = x

/-- Martin-Löf randomness relative to `o`: avoidance of each test by uniformly `o`-effectively
open sets. `Comp o G` says the family is uniformly semidecidable, i.e. uniformly effectively
open in the Euclidean spaces here. Including index zero is equivalent by reindexing. -/
def MLRandom {α : Type} [Rep α] [MeasurableSpace α] (o : Oracle) (μ : Measure α) (x : α) : Prop :=
  ∀ G : ℕ → Set α, Comp o G → (∀ n, μ (G n) ≤ 2⁻¹ ^ n) → ∃ n, x ∉ G n

end OAI.MathematicalPhysics.NewtonianGravity.Four
