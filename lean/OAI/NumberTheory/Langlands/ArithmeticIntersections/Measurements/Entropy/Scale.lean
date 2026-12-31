module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-!
# Lexicographic scales for entropy

We use a single global sequence of scales, ordered by `ℕ`; each state depends on only
finitely many of them. Updates may only append fresh (slower) scales. All states can
tensor with each other using the *same* scale sequence; all scale hypotheses need only
hold through *one* iterated ultrafilter. This avoids the compatibility and tie-analysis
issues in measurements:K.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

open Filter
open scoped Topology

abbrev Scale := ℕ → ℝ

/-- An arbitrary free ultrafilter on ℕ. Phantom outParam for
precise inclusion as a Lean section variable. -/
class Observer (_ : outParam Unit) where
  U : Ultrafilter ℕ
  free : (U : Filter ℕ) ≤ atTop

abbrev Observer.standard : Observer () :=
  ⟨_, Nat.hyperfilter_le_atTop⟩

variable {lens : Unit} [Observer lens]

namespace Scale

/-- Dependence on the first n scales. -/
def Uses {X : Sort*} (n : ℕ) (f : Scale → X) : Prop :=
  ∀ ⦃s t⦄, (∀ i < n, s i = t i) → f s = f t

theorem Uses.mono {X : Sort*} {n m : ℕ} {f : Scale → X} (h : Uses n f) (hnm : n ≤ m) :
    Uses m f :=
  fun _ _ e => h fun i hi => e i (hi.trans_le hnm)

abbrev free := Observer.U

lemma free_le_atTop : (free : Filter ℕ) ≤ atTop := Observer.free

def axis (n : ℕ) : Scale := fun i => if i = n then 1 else 0

def level : ℕ → Ultrafilter Scale
  | 0 => pure 0
  | n + 1 => free.bind fun k =>
      Ultrafilter.map (fun s => s + (k : ℝ) • axis n) (level n)

/-- Global ultrafilter, compatible with the successive scale limits on each finite prefix. -/
def lex : Ultrafilter Scale := free.bind level


private lemma eventually_succ (n : ℕ) (P : Scale → Prop) :
    (∀ᶠ s in (level (n + 1) : Filter Scale), P s) ↔
    ∀ᶠ (k : ℕ) in (free : Filter ℕ), ∀ᶠ s in (level n : Filter Scale),
      P (s + (k : ℝ) • axis n) := by
  rw [level]
  rfl

lemma level_zero_after {n i : ℕ} (hi : n ≤ i) :
    ∀ᶠ s in (level n : Filter Scale), s i = 0 := by
  induction n with
  | zero =>
    rw [level]
    change (0 : Scale) i = 0
    rfl
  | succ n ih =>
    rw [eventually_succ]
    exact Eventually.of_forall fun _ => (ih (Nat.le_of_succ_le hi)).mono fun s hs => by
      simp [hs, axis, Nat.ne_of_lt hi |>.symm]

lemma eventually_lex {n : ℕ} {P : Scale → Prop} (h : Uses n P) :
    (∀ᶠ s in (lex : Filter Scale), P s) ↔ ∀ᶠ s in (level n : Filter Scale), P s := by
  have step (m) (hm : n ≤ m) :
      (∀ᶠ s in (level m : Filter Scale), P s) ↔ ∀ᶠ s in (level n : Filter Scale), P s := by
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      rw [eventually_succ, ← ih]
      have hs (k : ℕ) (s : Scale) : P (s + (k : ℝ) • axis m) = P s :=
        h fun i hi => by simp [axis, (hi.trans_le hm).ne]
      simp [hs]

  change (∀ᶠ m in (free : Filter ℕ), ∀ᶠ s in (level m : Filter Scale), P s) ↔ _
  have large : ∀ᶠ m in (free : Filter ℕ), n ≤ m :=
    Scale.free_le_atTop (eventually_ge_atTop n)
  constructor
  · intro h'
    obtain ⟨m, hm, hp⟩ := (large.and h').exists
    exact (step m hm).mp hp
  · intro h'
    exact large.mono fun m hm => (step m hm).mpr h'

/-- Iteration with one fresh scale. -/
lemma eventually_fresh (n : ℕ) {P : Scale → ℝ → Prop} (h : Uses n P) :
    (∀ᶠ s in (lex : Filter Scale), P s (s n)) ↔
    ∀ᶠ (k : ℕ) in (free : Filter ℕ), ∀ᶠ s in (lex : Filter Scale), P s k := by
  rw [eventually_lex (n := n + 1) ?_, eventually_succ]
  · apply eventually_congr
    refine Eventually.of_forall fun k => ?_
    rw [eventually_lex (n := n) (fun _ _ e => congrFun (h e) _)]
    apply eventually_congr
    filter_upwards [level_zero_after (le_refl n)] with s hs
    rw [h (t := s) (fun i hi => by simp [axis, hi.ne])]
    simp [axis, hs]
  · exact fun _ _ e => congr (h (fun i hi => e i (Nat.lt_succ_of_lt hi))) (e _ (Nat.lt_succ_self n))


lemma tendsto_coord (n : ℕ) : Tendsto (fun s : Scale => s n) lex atTop := by
  intro S hS
  have h : ∀ᶠ (k : ℕ) in (free : Filter ℕ), (k : ℝ) ∈ S :=
    Scale.free_le_atTop ((tendsto_natCast_atTop_atTop (R := ℝ)) hS)
  apply (eventually_fresh n (P := fun _ x => x ∈ S) (fun _ _ _ => rfl)).mpr
  exact h.mono fun _ hx => Eventually.of_forall (fun _ => hx)

lemma tendsto_fresh (n : ℕ) {X : Type*} [TopologicalSpace X] {f : Scale → ℝ → X}
    {x : X} {g : ℕ → X} (h : Uses n f) (hg : Tendsto g free (𝓝 x))
    (hf : ∀ᶠ (k : ℕ) in (free : Filter ℕ), Tendsto (fun s => f s k) lex (𝓝 (g k))) :
    Tendsto (fun s => f s (s n)) lex (𝓝 x) := by
  intro S hS
  apply (eventually_fresh n (P := fun s y => f s y ∈ S) ?_).mpr
  · have h' : ∀ᶠ k in (free : Filter ℕ), S ∈ 𝓝 (g k) := hg (eventually_eventually_nhds.mpr hS)
    exact (hf.and h').mono (fun _ hk => hk.1 hk.2)
  · exact fun _ _ e => by dsimp; rw [h e]

private lemma code (fs : ℕ → Ultrafilter Scale)
    (h : ∀ n, ∃ (V : Ultrafilter ℕ) (s : ℕ → Scale), Ultrafilter.map s V = fs n) :
    ∃ (U : Ultrafilter ℕ) (s : ℕ → Scale), Ultrafilter.map s U = free.bind fs ∧
      (U : Filter ℕ) ≤ atTop := by

  choose V s hs using h
  refine ⟨free.bind (fun n => Ultrafilter.map (Nat.pair n) (V n)),
    (fun k => s k.unpair.1 k.unpair.2), ?_, ?_⟩
  · ext S
    change (∀ᶠ n in (free : Filter ℕ), ∀ᶠ m in (V n : Filter ℕ),
      s (Nat.pair n m).unpair.1 (Nat.pair n m).unpair.2 ∈ S) ↔
      ∀ᶠ n in (free : Filter ℕ), S ∈ fs n
    simp only [Nat.unpair_pair, ← hs]
    rfl
  · intro S hS
    obtain ⟨k, hk⟩ := mem_atTop_sets.mp hS
    change ∀ᶠ n in (free : Filter ℕ), ∀ᶠ m in (V n : Filter ℕ), Nat.pair n m ∈ S
    exact Scale.free_le_atTop
      ((eventually_ge_atTop k).mono fun n hn =>
        Eventually.of_forall fun m => hk _ (hn.trans (Nat.left_le_pair n m)))

/-- The scale ultrafilter can be realized along a free ultrafilter on ℕ. -/
theorem lex_code :
    ∃ (U : Ultrafilter ℕ) (s : ℕ → Scale), Ultrafilter.map s U = lex ∧
      (U : Filter ℕ) ≤ atTop := by
  apply code
  intro n
  induction n with
  | zero => exact ⟨pure 0, fun _ => 0, by rw [level]; rfl⟩
  | succ n ih =>
    rw [level]
    obtain ⟨V, s, hs⟩ := ih
    rw [← hs]
    refine (code _ (fun k => ⟨V, (fun i => s i + (k : ℝ) • axis n), rfl⟩)).imp ?_
    exact fun _ => Exists.imp fun _ h => h.1

end Scale

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
