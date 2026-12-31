module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.WorldCost

/-!
# Double limit: slow and fast parameters

An ultrafilter encoding the two scales. The inner ultrafilters,
one per value of the slow coordinate, also live on the same index
set so the component data remain identical.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Filter

namespace Wind

def top : Ultrafilter ℕ := Ultrafilter.of atTop
lemma tail_top : top.toFilter ≤ atTop := Ultrafilter.of_le _

def inner (i : ℕ) := top.map (Nat.pair i)

lemma tail_inner (i) : (inner i).toFilter ≤ atTop :=
  show Tendsto (Nat.pair i) top atTop from
    tendsto_atTop_mono (Nat.right_le_pair i) (tendsto_id'.mpr tail_top)

def mix := top.bind inner

lemma rule {P : ℕ → Prop} :
    (∀ᶠ k in mix, P k) ↔ ∀ᶠ i in top, ∀ᶠ k in inner i, P k := Iff.rfl

lemma tail_mix : mix.toFilter ≤ atTop :=
  fun _ h => rule.mpr (.of_forall fun _ => tail_inner _ h)

/-- Slow and fast parameters. -/
structure Route where
  m : ℕ → ℕ
  n : ℕ → ℕ
  fixed (i) : ∃ j, ∀ᶠ k in inner i, m k = j
  step : Tendsto m mix atTop
  row (i) : Tendsto n (inner i) atTop

lemma Route.span (r : Route) : Tendsto r.n mix atTop :=
  fun _ h => rule.mpr (.of_forall fun i => (r.row i) h)

private def grid {m : ℕ → ℕ} {n : ℕ → ℕ → ℕ} (hm : ∀ i, i ≤ m i)
    (hn : ∀ i j, j ≤ n i j) : Route where
  m k := m k.unpair.1
  n k := n k.unpair.1 k.unpair.2
  fixed i := ⟨m i, show ∀ᶠ j in top, m (Nat.pair i j).unpair.1 = m i from
    .of_forall fun _ => by simp⟩
  step := by
    refine tendsto_atTop.2 fun b => rule.mpr ?_
    filter_upwards [tail_top (eventually_ge_atTop b)] with i hi
    change ∀ᶠ j in top, b ≤ m (Nat.pair i j).unpair.1
    simpa using hi.trans (hm i)
  row i := by
    refine tendsto_atTop.2 fun b => ?_
    change ∀ᶠ j in top, b ≤ n (Nat.pair i j).unpair.1 (Nat.pair i j).unpair.2
    filter_upwards [tail_top (eventually_ge_atTop b)] with j hj
    simpa using hj.trans (hn i j)

lemma run {X : ℕ → ℕ → Sort*} {P : ∀ {i j}, X i j → Prop}
    (h : ∀ (r : Route) (x : ∀ k, X (r.m k) (r.n k)), ∀ᶠ k in mix, P (x k)) :
    ∀ᶠ m in atTop, ∀ᶠ n in atTop, ∀ x : X m n, P x := by
  by_contra! e
  simp only [frequently_atTop] at e
  choose m hm k using e
  choose n hn k using k
  let r := grid hm hn
  have ex (j) : ∃ x : X (r.m j) (r.n j), ¬P x := k _ _
  choose x hx using ex
  obtain ⟨j,hj⟩ := (h r x).exists
  exact hx j hj

end Wind

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
