module

public import OAI.NumberTheory.Langlands.UFrame.NSABasic

/-!
# Testing eventual estimates on probing schedules

After scale parametrization by Epochs, this lets us assume a probing
schedule to prove an eventual Gear estimate. Even with a variable edge
under constraints (variable, possibly empty type X k).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Amp

open Filter

lemma by_probe_forall {X : ℕ → Type*} {P : ∀ k, X k → Prop}
    (h : ∀ U : UFrame ℕ, U.f ≤ atTop →
      ∀ k : ℕ → ℕ, (∀ᶠ n in U.f, 3*2^(k n) = 2*n) →
      ∀ x : ∀ n, X (k n), ∀ᶠ n in U.f, P (k n) (x n)) :
    ∀ᶠ k in atTop, ∀ x, P k x := by
  rcases isEmpty_or_nonempty (Σ k, X k) with hem | hne
  · exact Eventually.of_forall fun k x => (hem.false ⟨k,x⟩).elim
  have test : ∀ᶠ n : ℕ in atTop, ∀ y : Σ k, X k, 3*2^(y.1) = 2*n → P y.1 y.2 := by
    refine mem_iff_ultrafilter.mpr fun v hv => ?_
    let U : UFrame ℕ := ⟨v⟩
    apply U.eventually_forall.mpr
    intro y
    by_cases good : ∀ᶠ n in U.f, 3*2^(y n).1 = 2*n
    · exact (h U hv _ good fun n => (y n).2).mono fun _ ok _ => ok
    · exact (Ultrafilter.eventually_not.mpr good).mono fun _ bad probe => (bad probe).elim
  obtain ⟨b, hb⟩ := eventually_atTop.mp test
  filter_upwards [eventually_gt_atTop b] with k hk x
  cases k with
  | zero => omega
  | succ k =>
    have wk : k < 2^k := Nat.lt_two_pow_self
    exact hb (3*2^k) (by omega) ⟨_,x⟩ (by dsimp; rw [pow_succ]; omega)

lemma by_probe {P : ℕ → Prop}
    (h : ∀ U : UFrame ℕ, U.f ≤ atTop →
      ∀ k : ℕ → ℕ, (∀ᶠ n in U.f, 3*2^(k n) = 2*n) →
      ∀ᶠ n in U.f, P (k n)) :
    ∀ᶠ k in atTop, P k := by
  have : ∀ᶠ k in atTop, ∀ _ : Unit, P k :=
    by_probe_forall fun U hU k hk _ => h U hU k hk
  exact this.mono fun _ ok => ok ()

lemma by_probe_imp {X : ℕ → Type*} {P Q : ∀ k, X k → Prop}
    (h : ∀ U : UFrame ℕ, U.f ≤ atTop →
      ∀ k : ℕ → ℕ, (∀ᶠ n in U.f, 3*2^(k n) = 2*n) →
      ∀ x : ∀ n, X (k n), (∀ n, P (k n) (x n)) → ∀ᶠ n in U.f, Q (k n) (x n)) :
    ∀ᶠ k in atTop, ∀ x, P k x → Q k x := by
  have : ∀ᶠ k in atTop, ∀ x : {x // P k x}, Q k x :=
    by_probe_forall fun U hU k hk x =>
      h U hU k hk (fun n => x n) fun n => (x n).property
  exact this.mono fun _ ok x hx => ok ⟨x,hx⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Amp
