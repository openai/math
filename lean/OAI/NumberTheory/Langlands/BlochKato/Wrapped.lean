module

public import OAI.NumberTheory.Langlands.BlochKato.Hydrated
public import OAI.NumberTheory.Langlands.BlochKato.Script.Products
import OAI.NumberTheory.Langlands.BlochKato.Tone.ToneContinuous

/-!
# Support bounds
-/

public section
namespace OAI.NumberTheory.Langlands.BlochKato

open Lab EN

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {A : Lab finiteKit}
  {f : TimeGroup G → ℝ} {σ : Script B.D A}

lemma Script.Wrapped.uniform (h : σ.Wrapped f) (hf : 0 ≤ f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z a b, |σ.rel z a b| ≤ C * f z := by
  choose c hc using h
  obtain ⟨C,hC⟩ := (Set.finite_range (Function.uncurry c)).bddAbove
  exact ⟨max C 0,le_max_right ..,fun z a b => (hc _ _ _).trans
    (mul_le_mul_of_nonneg_right
      ((hC (Set.mem_range_self (a,b))).trans (le_max_left ..)) (hf _))⟩

set_option backward.isDefEq.respectTransparency.types false in
lemma Tone.copies_le_bound {t : Tone A} {C} (h : ∀ a b, |t a b| ≤ C)
    (n : ℕ) (x y) : |t.copies n x y| ≤ C := by
  induction n with
  | zero => exact h x y
  | succ n ih =>
    rw [copies, product]
    split
    · apply ih
    split
    · apply ih
    rcases le_total (t.copies n x.1 y.1) (t.copies n x.2 y.2) with h|h
    · rw [max_eq_right h]; apply ih
    · rw [max_eq_left h]; apply ih

lemma Script.Wrapped.copies (h : σ.Wrapped f) (hf : 0 ≤ f) (n : ℕ) :
    (σ.copies n).Wrapped f := by
  obtain ⟨C,_,hc⟩ := h.uniform hf
  exact fun a b => ⟨C,fun z => by
    rw [Script.rel_copies]
    exact Tone.copies_le_bound (hc z) ..⟩

lemma Script.Wrapped.state (h : σ.Wrapped f) (hf : 0 ≤ f) (X : Geo finiteKit) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ z, dist ((σ.rel z).state X) 0 ≤ D * f z := by
  obtain ⟨C,cp,hc⟩ := h.uniform hf
  exact ⟨_,mul_nonneg cp (Real.sqrt_nonneg (X.rate A)),fun z =>
    (Tone.dist_state_zero_le _ (hc z)).trans_eq (mul_right_comm ..)⟩

end OAI.NumberTheory.Langlands.BlochKato
