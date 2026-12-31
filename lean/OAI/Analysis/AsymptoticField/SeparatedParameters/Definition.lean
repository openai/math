module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Filter.Basic

/-!
# Separated parameters

To keep track of order of choices of **standard exponents** of the large
base scale, we work eventually in `separated`. This is a version of nested
"for all sufficiently large", indexed densely so we can insert new choices as
needed. A predicate holds eventually if it's guaranteed by imposing finitely
many lower bounds on coordinates in terms of the preceding ones.

For instance, to choose an exponent before a large viscosity exponent and a
late small side-gap exponent, we might use

* `p.B 0` for the first exponent
* `p.B 4` for the viscosity exponent
* `p.S 5` for the small gap

Then, eventually, `p.B 0 ^ 100 < p.B 4` and
`p.B 4 * p.S 5 < 1 / p.B 0`.

The intended shape of interaction with the nonstandard methods is

```
∀ᶠ p in separated, ∀ [Scale], ... (p.B 4) ...
```

There is no nonstandard analysis in this file.

See `Separated` for arithmetic with these parameters.
-/

namespace OAI.Analysis.AsymptoticField

@[expose] public section
noncomputable section

namespace SeparatedParameters
open Filter

/-- Assignment of parameters indexed densely. -/
@[ext] structure Params where
  coord : ℚ → ℕ
  deriving Inhabited

namespace Params

/-- Large integer parameter. -/
def K (p : Params) (q : ℚ) : ℕ := p.coord q + 2

/-- Large positive real exponent. -/
def B (p : Params) (q : ℚ) : ℝ := p.K q

/-- Small positive real exponent. -/
def S (p : Params) (q : ℚ) : ℝ := (p.B q)⁻¹

lemma K_pos (p : Params) (q : ℚ) : 0 < p.K q := Nat.succ_pos _

lemma B_pos (p : Params) (q : ℚ) : 0 < p.B q := Nat.cast_pos.mpr (p.K_pos q)

lemma S_pos (p : Params) (q : ℚ) : 0 < p.S q := inv_pos.mpr (p.B_pos q)

def Agree (q : ℚ) (a b : Params) : Prop := ∀ r < q, a.coord r = b.coord r

def cut (p : Params) (q : ℚ) : Params := ⟨fun r => if r < q then p.coord r else 0⟩

lemma agree_cut (p : Params) (q : ℚ) : Agree q p (p.cut q) :=
  fun _ hr => (ite_eq_left hr).symm

lemma Agree.cut_eq {a b : Params} {q : ℚ} (h : Agree q a b) :
    a.cut q = b.cut q := by
  ext r
  simp only [cut]
  split
  · exact h _ ‹_›
  · rfl

/-- A basic set for the separated filter. -/
def Good (s : Finset ℚ) (f : ℚ → Params → ℕ) (p : Params) : Prop :=
  ∀ q ∈ s, f q (p.cut q) < p.coord q

lemma exists_good (s : Finset ℚ) (f : ℚ → Params → ℕ) : ∃ p, Good s f p := by
  induction s using Finset.induction_on_max with
  | empty => exact ⟨default, fun q h => (Finset.notMem_empty q h).elim⟩
  | insert q s hs ih =>
    obtain ⟨p, hp⟩ := ih
    let p' : Params := ⟨fun r => if r = q then f q (p.cut q) + 1 else p.coord r⟩
    have ha : Agree q p' p := fun _ hr => ite_eq_right hr.ne
    refine ⟨p', fun r hr => ?_⟩
    rcases Finset.mem_insert.mp hr with rfl | hr
    · rw [ha.cut_eq]
      simp [p']
    · have ha' : Agree r p' p := fun _ ht => ha _ (ht.trans (hs r hr))
      rw [ha r (hs r hr), ha'.cut_eq]
      exact hp _ hr

end Params

/-- Parameters in order of choice; each tends to infinity relative to its predecessors. -/
def separated : Filter Params where
  sets := {U | ∃ s f, ∀ p, Params.Good s f p → p ∈ U}
  univ_sets := ⟨∅, fun _ _ => 0, fun _ _ => trivial⟩
  sets_of_superset := fun ⟨s, f, h⟩ hu => ⟨s, f, fun p hp => hu (h p hp)⟩
  inter_sets := fun ⟨s, f, h⟩ ⟨t, g, h'⟩ =>
    ⟨s ∪ t, fun q p => max (f q p) (g q p), fun p hp =>
      ⟨h p (fun q hq => (le_max_left ..).trans_lt (hp q (Finset.mem_union_left t hq))),
        h' p (fun q hq => (le_max_right ..).trans_lt (hp q (Finset.mem_union_right s hq)))⟩⟩

lemma eventually_separated {P : Params → Prop} :
    (∀ᶠ p in separated, P p) ↔ (∃ s f, ∀ p, Params.Good s f p → P p) := Iff.rfl

instance : NeBot separated := by
  refine forall_mem_nonempty_iff_neBot.mp ?_
  rintro _ ⟨s, f, h⟩
  obtain ⟨p, hp⟩ := Params.exists_good s f
  exact ⟨p, h p hp⟩

/-- A parameter-dependent value determined strictly before `q`. -/
def Earlier {α : Sort*} (q : ℚ) (f : Params → α) : Prop :=
  ∀ ⦃a b⦄, Params.Agree q a b → f a = f b

namespace Earlier
variable {q : ℚ}

lemma eventually_lt_coord {f : Params → ℕ} (h : Earlier q f) :
    ∀ᶠ p in separated, f p < p.coord q :=
  eventually_separated.mpr ⟨{q}, fun _ => f, fun p hp =>
    (h (p.agree_cut q)).trans_lt (hp _ (Finset.mem_singleton_self q))⟩

lemma eventually_lt_K {f : Params → ℕ} (h : Earlier q f) :
    ∀ᶠ p in separated, f p < p.K q :=
  h.eventually_lt_coord.mono fun _ he => he.trans_le (Nat.le_add_right ..)

lemma eventually_lt_B {f : Params → ℝ} (h : Earlier q f) :
    ∀ᶠ p in separated, f p < p.B q := by
  let N (x : ℝ) := (exists_nat_gt x).choose
  have h' : Earlier q (fun p => N (f p)) := fun _ _ ha => congrArg N (h ha)
  exact h'.eventually_lt_K.mono fun p he =>
    ((exists_nat_gt (f p)).choose_spec).trans (Nat.cast_lt.mpr he)

end Earlier
-- Left explicit in dot notation, but also usable as an ambient instance.
attribute [class] Params

end SeparatedParameters

end

end

end OAI.Analysis.AsymptoticField
