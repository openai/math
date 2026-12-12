module

public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Data.Nat.Find

/-!
# Countable saturation over a nonprincipal ultrafilter

For a sequence of domains, countably many predicates on the individual domains
have a simultaneous witness modulo the ultrafilter if every finite initial
segment has one. The length of the segment realized at index `i` can be chosen
to grow without bound along the ultrafilter.
-/

@[expose] public section

open Filter

namespace OAI.ModelTheory.Ultraproduct

/-- A filter deciding every subset of the natural numbers and containing every tail. -/
noncomputable abbrev sequenceFilter : Filter ℕ := (Ultrafilter.of atTop : Ultrafilter ℕ)

lemma sequenceFilter_le_atTop : sequenceFilter ≤ atTop := Ultrafilter.of_le _

/-- Truth on a set belonging to the ultrafilter. -/
def Holds (p : ℕ → Prop) : Prop := ∀ᶠ i in sequenceFilter, p i

lemma holds_not {p : ℕ → Prop} : Holds (fun i => ¬ p i) ↔ ¬ Holds p :=
  Ultrafilter.eventually_not

lemma holds_and {p q : ℕ → Prop} : Holds (fun i => p i ∧ q i) ↔ Holds p ∧ Holds q :=
  eventually_and

variable {α : ℕ → Type*}

lemma holds_forall [∀ i, Nonempty (α i)] {p : (i : ℕ) → α i → Prop} :
    Holds (fun i => ∀ a, p i a) ↔ ∀ x : (i : ℕ) → α i, Holds (fun i => p i (x i)) := by
  constructor
  · exact fun h x => Eventually.mono h (fun i hi => hi (x i))
  · intro h
    let x i := Classical.epsilon (fun a => ¬ p i a)
    refine Eventually.mono (h x) (fun i hi a => ?_)
    by_contra ha
    exact Classical.epsilon_spec (p := fun b => ¬ p i b) ⟨a, ha⟩ hi

/-- Diagonalize the witnesses for the finite initial segments. -/
theorem saturate (p : ℕ → (i : ℕ) → α i → Prop)
    (h : ∀ m, ∃ x : (i : ℕ) → α i, ∀ n ≤ m, Holds (fun i => p n i (x i))) :
    ∃ x : (i : ℕ) → α i, ∀ n, Holds (fun i => p n i (x i)) := by
  classical
  choose x hx using h
  let good (i m : ℕ) := ∀ n : Fin (m + 1), p n i (x m i)
  have hg (m : ℕ) : ∀ᶠ i in sequenceFilter, good i m :=
    eventually_all.mpr (fun n => hx m n (Nat.lt_succ_iff.mp n.isLt))
  let k i := Nat.findGreatest (good i) i
  refine ⟨fun i => x (k i) i, fun n => ?_⟩
  filter_upwards [hg n, (eventually_ge_atTop n).filter_mono sequenceFilter_le_atTop] with i hgood hni
  have hk : good i (k i) := Nat.findGreatest_spec hni hgood
  exact hk ⟨n, Nat.lt_succ_of_le (Nat.le_findGreatest hni hgood)⟩

end OAI.ModelTheory.Ultraproduct
