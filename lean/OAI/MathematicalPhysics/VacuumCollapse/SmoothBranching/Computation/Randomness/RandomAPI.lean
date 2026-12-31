module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Computation.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Real.Sqrt

/-!
# Randomness: definitions and interface

Computability-theoretic inputs for *two random exponents* (observables and Im2).
The oracle is always explicit, e.g. zero for unrelativized statements.

* `PrefixMachine` has relatively c.e. graph and prefix-free domain.
  Its `omega` is the usual weighted sum (halting probability).
  A setting `ΩSetting` packages any choice of optimal prefix machine and
  monotone computable approximation. As usual the machine needn't itself
  compute that particular approximation.
* `MLRandom`, `PairMLRandom`: Martin-Löf randomness using uniformly c.e.
  interval (resp. rectangle) tests and Lebesgue measure.
* `TwoRandom`: randomness (including joint) and Turing degree assertions.

`RandomTheory` bundles inputs: existence, simultaneous affine randomness,
and precise tail asymptotics (Solovay comparison).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Computation.Randomness

set_option autoImplicit false

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Asymptotics Topology

/-- A prefix-free machine with oracle `o`. Outputs coded as naturals. -/
structure PrefixMachine (o : Oracle) where
  graph : List Bool × ℕ → Prop
  ce : CE o graph
  prefix_free : ∀ {x y : List Bool × ℕ}, graph x → graph y → x.1 <+: y.1 → x = y

namespace PrefixMachine

variable {o : Oracle}

/-- The weak optimality property suffices throughout. In particular a
universal machine simulating others by prefixing has this property. -/
def Optimal (M : PrefixMachine o) : Prop :=
  ∀ N : PrefixMachine o, ∃ c : ℕ, ∀ (w : List Bool) (n : ℕ), N.graph (w, n) →
    ∃ v : List Bool, M.graph (v, n) ∧ v.length ≤ w.length + c

def Universal (M : PrefixMachine o) : Prop :=
  ∀ N : PrefixMachine o, ∃ p : List Bool,
    ∀ (w : List Bool) (n : ℕ), M.graph (p ++ w, n) ↔ N.graph (w, n)

theorem Universal.optimal {M : PrefixMachine o} (h : M.Universal) : M.Optimal := by
  intro N
  obtain ⟨p, hp⟩ := h N
  refine ⟨p.length, fun w n hw => ⟨_, (hp w n).mpr hw, ?_⟩⟩
  rw [List.length_append, Nat.add_comm]

/-- Halting probability for fair input bits: each halting program
contributes the weight of its cylinder. The sum indexes the graph;
each such program occurs once since `prefix_free` includes uniqueness. -/
def omega (M : PrefixMachine o) : ℝ :=
  ∑' x : {x // M.graph x}, (2 ^ x.val.1.length : ℝ)⁻¹

end PrefixMachine

/-- An optimal machine and a chosen approximation. -/
structure ΩSetting (o : Oracle) where
  machine : PrefixMachine o
  optimal : machine.Optimal
  seq : ℕ → ℚ
  comp : Comp o seq
  mono : Monotone seq
  lim : Tendsto (fun n => (seq n : ℝ)) atTop (𝓝 machine.omega)

variable {o : Oracle}

def ΩSetting.omega (s : ΩSetting o) : ℝ := s.machine.omega

/-- The tail, called B(n) or B'(n) in the application. -/
def ΩSetting.err (s : ΩSetting o) (n : ℕ) : ℝ := s.omega - s.seq n

abbrev Box := ℚ × ℚ

def interval (i : Box) : Set ℝ := Ioo (i.1 : ℝ) (i.2 : ℝ)

def cover (p : Box → Prop) : Set ℝ := {x | ∃ i, p i ∧ x ∈ interval i}

def pairCover (p : Box × Box → Prop) : Set (ℝ × ℝ) :=
  {z | ∃ i j, p (i, j) ∧ z.1 ∈ interval i ∧ z.2 ∈ interval j}

/-- Martin-Löf randomness on the real line. -/
def MLRandom (o : Oracle) (x : ℝ) : Prop :=
  ∀ p : ℕ → Box → Prop, CE o (Function.uncurry p) →
    (∀ n : ℕ, volume (cover (p n)) ≤ (2 ^ n)⁻¹) → ∃ n, x ∉ cover (p n)

/-- Joint Martin-Löf randomness on the plane. -/
def PairMLRandom (o : Oracle) (x y : ℝ) : Prop :=
  ∀ p : ℕ → Box × Box → Prop, CE o (Function.uncurry p) →
    (∀ n : ℕ, volume (pairCover (p n)) ≤ (2 ^ n)⁻¹) → ∃ n, (x, y) ∉ pairCover (p n)

/-- The randomness and degree assertions in two random exponents. -/
structure TwoRandom (x y : ℝ) : Prop where
  first : MLRandom 0 x
  second : MLRandom (jump 0) y
  joint : PairMLRandom 0 x y
  first_degree : EquivOracle (Cut x) (jump 0)
  pair_degree : EquivOracle (join (Cut x) (Cut y)) (jump (jump 0))

def LeftCE (o : Oracle) (x : ℝ) : Prop :=
  ∃ p : ℕ → ℚ, Comp o p ∧ Monotone p ∧ Tendsto (fun n => (p n : ℝ)) atTop (𝓝 x)

def RightCE (o : Oracle) (x : ℝ) : Prop :=
  ∃ p : ℕ → ℚ, Comp o p ∧ Antitone p ∧ Tendsto (fun n => (p n : ℝ)) atTop (𝓝 x)

/-- Coefficients for the randomness and rate results: positive computable
slope and computable translation (relativized). -/
structure Rescale (o : Oracle) (c a : ℝ) : Prop where
  intercept : RealComp o (fun _ : Unit => c)
  slope : RealComp o (fun _ : Unit => a)
  pos : 0 < a

class RandomTheory : Prop where
  /-- Supply of universal machines. -/
  universal (o : Oracle) : ∃ M : PrefixMachine o, M.Universal
  /-- Any optimal machine can be used. -/
  setting {o : Oracle} (M : PrefixMachine o) (h : M.Optimal) :
    ∃ s : ΩSetting o, s.machine = M
  omega_mem {o : Oracle} (s : ΩSetting o) : s.omega ∈ Icc (0 : ℝ) 1
  err_pos {o : Oracle} (s : ΩSetting o) (n : ℕ) : 0 < s.err n
  /-- No computable convergence modulus even with the oracle. -/
  no_rate {o : Oracle} (s : ΩSetting o) (F : ℕ → ℕ) (h : Comp o F) :
    ¬ (∀ n : ℕ, s.err (F n) ≤ (2 ^ n : ℝ)⁻¹)
  err_slow {o : Oracle} (s : ΩSetting o) :
    (fun n : ℕ => (√(n : ℝ))⁻¹) =o[atTop] s.err
  err_shift {o : Oracle} (s : ΩSetting o) (F : ℕ → ℕ)
      (h : Comp o F) (hle : ∀ n, n ≤ F n) :
    (fun n => s.err (F n)) ~[atTop] s.err
  left_limit {o : Oracle} {p : ℕ → ℝ} {x : ℝ} (hp : RealComp o p)
      (hm : Monotone p) (hl : Tendsto p atTop (𝓝 x)) :
    LeftCE o x
  affine_left {o : Oracle} (s : ΩSetting o) {c a : ℝ} (h : Rescale o c a) :
    LeftCE o (c + a * s.omega)
  err_compare {o : Oracle} (s : ΩSetting o) {c a : ℝ} (h : Rescale o c a)
      (p : ℕ → ℝ) (hp : RealComp o p) (hm : Monotone p)
      (hl : Tendsto p atTop (𝓝 (c + a * s.omega))) :
    (fun n => c + a * s.omega - p n) ~[atTop] (fun n => a * s.err n)
  two_random (s : ΩSetting 0) (t : ΩSetting (jump 0)) {c a d b : ℝ}
      (ha : Rescale 0 c a) (hb : Rescale (jump 0) d b) :
    TwoRandom (c + a * s.omega) (d + b * t.omega)

theorem ΩSetting.nonempty [RandomTheory] (o : Oracle) : Nonempty (ΩSetting o) := by
  obtain ⟨M, h⟩ := RandomTheory.universal o
  obtain ⟨s, _⟩ := RandomTheory.setting M h.optimal
  exact ⟨s⟩

theorem ΩSetting.err_antitone (s : ΩSetting o) : Antitone s.err := by
  intro m n h
  exact sub_le_sub_left (Rat.cast_le.mpr (s.mono h)) _

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Computation.Randomness
