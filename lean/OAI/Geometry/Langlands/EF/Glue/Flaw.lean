module

public import OAI.Geometry.Langlands.EF.Cheap
public import OAI.Geometry.Langlands.EF.Precision
import OAI.Geometry.Langlands.EF.CheapRules
import OAI.Geometry.Langlands.EF.PrecisionLemmas
import OAI.Geometry.Langlands.EF.FS.FastSum

/-!
# Error accounting
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Glue

variable {k : ℕ} {A : Type} [Finite A]

def Flaw (cost : ℝ) (height prec : ℤ) (t : (Axis k → A) → ℚ) : Prop :=
  ∃ z, Cheap cost z ∧ (∀ x, Tame height (z x)) ∧ ∀ x, Noise prec (t x - z x)

variable {r r' : ℝ} {b b' p p' : ℤ} {t : (Axis k → A) → ℚ}

namespace Flaw

theorem mono (h : Flaw r b p t) (hr : r ≤ r') (hb : b ≤ b') (hp : p' ≤ p) :
    Flaw r' b' p' t := by
  obtain ⟨z, hz, ht, hn⟩ := h
  exact ⟨z, hz.mono hr, fun x => (ht x).mono hb, fun x => (hn x).mono hp⟩

theorem zero : Flaw r b p (fun _ : Axis k → A => 0) :=
  ⟨_, .zero, fun _ => .zero _, fun _ => by rw [sub_zero]; exact .zero _⟩

theorem mul (h : Flaw r b p t) {c : ℚ} (hc : Tame b' c) :
    Flaw r (b + b') (p - b') (fun x => t x * c) := by
  obtain ⟨z, hz, ht, hn⟩ := h
  refine ⟨fun x => z x * c, ?_, fun x => (ht x).mul hc, fun x => ?_⟩
  · simp only [mul_comm _ c]
    exact hz.smul c
  · rw [← sub_mul]
    exact (hn x).mul hc

theorem add_noise (h : Flaw r b p t) {n : (Axis k → A) → ℚ} (hn : ∀ x, Noise p (n x)) :
    Flaw r b (p - 1) (fun x => t x + n x) := by
  obtain ⟨z, hz, ht, he⟩ := h
  refine ⟨z, hz, ht, fun x => ?_⟩
  rw [add_sub_right_comm]
  exact (he x).add (hn x)

theorem sum {ι : Type} [Finite ι] {w : ι → (Axis k → A) → ℚ}
    {n : ℕ} (hn : Nat.card ι ≤ 2^n) (h : ∀ i, Flaw r b p (w i)) :
    Flaw (r + 2*k*n) (b + n) (p - n) (fun x => ∑ᶠ i, w i x) := by
  choose z hz ht he using h
  refine ⟨fun x => ∑ᶠ i, z i x, ?_, fun x => .finsum (fun i => ht i x) _ hn, fun x => ?_⟩
  · let := Fintype.ofFinite ι
    simp only [finsum_eq_sum_of_fintype]
    exact Cheap.sum hz (by simpa [Nat.card_eq_fintype_card] using hn)
  · rw [← FS.sum_sub]
    exact .finsum (fun i => he i x) _ hn

theorem test (h : Flaw r b p t) {B : Type} [Finite B] (g : Axis k → B → A)
    (P : Axis k → B → Prop) [∀ i, DecidablePred (P i)] :
    Flaw r b p (fun y => if ∀ i, P i (y i) then t (fun i => g i (y i)) else 0) := by
  obtain ⟨z, hz, ht, hn⟩ := h
  refine ⟨_, hz.test g P, fun y => ?_, fun y => ?_⟩
  · split
    · exact ht _
    · exact .zero _
  · dsimp only
    split
    · exact hn _
    · rw [sub_zero]
      exact .zero _

end Flaw
end OAI.Geometry.Langlands.EF.Glue
