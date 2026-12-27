module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.GeometryTest
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Budget

/-!
# Depth choices on the tester
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable

open Stars Filter SharedCat

variable {ι G : Type} [LinearOrder ι] {J : Finset ι}

namespace Budget

variable (R : Budget G)

private lemma highSeq (U B L : ℝ) :
    ∃ d : ℕ → ℝ, (∀ n, L ≤ d n) ∧
      (∀ m n, m < n → ∀ w, (∀ g, Fits 0 U B (w g)) → R.cross (d n) (d m) w) := by
  choose f h using R.high U B
  let d : ℕ → ℝ := Nat.rec L (fun _ x => max (x+1) (f x))
  have step (n) : d n + 1 ≤ d (n+1) := le_max_left ..
  have mo : Monotone d := monotone_nat_of_le_succ fun n => by linarith [step n]
  refine ⟨d, fun n => mo (Nat.zero_le n), fun m n lt w hw => ?_⟩
  exact R.mono (h _ _ hw) (le_trans (le_max_right ..) (mo lt)) le_rfl

private lemma lowSeq (U B L : ℝ) :
    ∃ d : ℕ → ℝ, (∀ n, d n ≤ L) ∧
      (∀ m n, m < n → ∀ w, (∀ g, Fits 0 U B (w g)) → R.cross (d m) (d n) w) := by
  choose f h using R.low U B
  let d : ℕ → ℝ := Nat.rec L (fun _ x => min x (f x))
  have mo : Antitone d := antitone_nat_of_succ_le fun n => min_le_left ..
  refine ⟨d, fun n => mo (Nat.zero_le n), fun m n lt w hw => ?_⟩
  exact R.mono (h _ _ hw) le_rfl ((mo lt).trans (min_le_right ..))

variable [Group G]

/-- Depths on the test source away from the special place. They depend on
the root only. -/
lemma high_tester {P : Pulse} {r} (F : Tester P G J r) (L : ℝ) :
    ∃ d : ι → ℝ, (∀ i, L ≤ d i) ∧ R.Safe F.src (fun s => d (first s)) := by
  obtain ⟨d,hi,cross⟩ := R.highSeq F.U F.B L
  refine ⟨fun i => d (rankBelow J i), fun _ => hi _, fun s t le => ⟨?_,?_⟩⟩
  · rw [F.root,F.root]
    intro e
    simp [e]
  · rw [F.root,F.root]
    intro ne
    exact cross _ _ (rankBelow_lt (first_in _) ((first_anti le).lt_of_ne ne.symm)) _
      (fun g => by rw [F.uniform]; exact F.fits t)

/-- Depths on the test source at the special place. -/
lemma low_tester {P : Pulse} {r} (F : Tester P G J r) (L : ℝ) :
    ∃ d : ι → ℝ, (∀ i, d i ≤ L) ∧ R.Safe F.src (fun s => d (first s)) := by
  obtain ⟨d,lo,cross⟩ := R.lowSeq F.U F.B L
  refine ⟨fun i => d (J.card - rankBelow J i), fun _ => lo _, fun s t le => ⟨?_,?_⟩⟩
  · rw [F.root,F.root]
    intro e
    simp [e]
  · rw [F.root,F.root]
    intro ne
    have lt := rankBelow_lt (first_in _) ((first_anti le).lt_of_ne ne.symm)
    have := rankBelow_le J (first s)
    exact cross _ _ (by omega) _ (fun g => by rw [F.uniform]; exact F.fits t)

end Budget
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable
