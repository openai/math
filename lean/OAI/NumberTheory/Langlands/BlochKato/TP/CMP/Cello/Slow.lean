module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello.Pack
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Polynomial control
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello


open Filter Topology

/-- Nonnegative with (uniform, global) polynomial bound as a function of deck size.
We absorb constants in the exponent, since decks have at least 100 cards. -/
structure Slow (f : Deck → ℝ) : Prop where
  nonneg : ∀ D, 0 ≤ f D
  power : ∃ k : ℕ, ∀ D, f D ≤ (D.n : ℝ)^k

namespace Slow

variable {f g : Deck → ℝ}

lemma of_le (hg : Slow g) (hnn : ∀ D, 0 ≤ f D) (hle : ∀ D, f D ≤ g D) : Slow f :=
  ⟨hnn,hg.power.imp (fun _ h D => (hle D).trans (h D))⟩

lemma congr (hf : Slow f) (he : ∀ D, f D = g D) : Slow g :=
  (funext he) ▸ hf

lemma n : Slow (fun D => D.n) :=
  ⟨fun D => D.n_pos.le,1,fun D => by rw [pow_one]⟩

lemma const {c : ℝ} (hc : 0 ≤ c) : Slow (fun _ => c) := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt c (y:=100) (by norm_num)
  exact ⟨fun _ => hc,k,fun D => hk.le.trans (pow_le_pow_left₀ (by norm_num) D.many' k)⟩

lemma zero : Slow (fun _ => 0) := const le_rfl
lemma one : Slow (fun _ => 1) := const zero_le_one

lemma add (hf : Slow f) (hg : Slow g) : Slow (fun D => f D + g D) := by
  obtain ⟨k,hk⟩ := hf.power
  obtain ⟨l,hl⟩ := hg.power
  refine ⟨fun D => add_nonneg (hf.nonneg D) (hg.nonneg D),max k l + 1,fun D => ?_⟩
  have hu : 1 ≤ (D.n : ℝ) := by linarith [D.many']
  calc
    _ ≤ (D.n : ℝ)^k + (D.n : ℝ)^l := add_le_add (hk D) (hl D)
    _ ≤ (D.n : ℝ)^(max k l) * 2 := by
      rw [mul_two]
      gcongr
      · exact le_max_left _ _
      · exact le_max_right _ _
    _ ≤ _ := by rw [pow_succ]; gcongr; linarith [D.many']

lemma mul (hf : Slow f) (hg : Slow g) : Slow (fun D => f D * g D) := by
  obtain ⟨k,hk⟩ := hf.power
  obtain ⟨l,hl⟩ := hg.power
  refine ⟨fun D => mul_nonneg (hf.nonneg D) (hg.nonneg D), k+l,fun D => ?_⟩
  rw [pow_add]
  exact mul_le_mul (hk D) (hl D) (hg.nonneg D) (by positivity)

lemma pow (hf : Slow f) (j : ℕ) : Slow (fun D => (f D)^j) := by
  obtain ⟨k,hk⟩ := hf.power
  refine ⟨fun D => pow_nonneg (hf.nonneg D) _,k*j, fun D => ?_⟩
  rw [pow_mul]
  exact pow_le_pow_left₀ (hf.nonneg D) (hk D) _

lemma div (hf : Slow f) (hg : Slow (fun D => (g D)⁻¹)) :
    Slow (fun D => f D / g D) := by simpa only [div_eq_mul_inv] using hf.mul hg

lemma inv_div (hf : Slow (fun D => (f D)⁻¹)) (hg : Slow g) :
    Slow (fun D => (f D / g D)⁻¹) := by
  simp_rw [_root_.inv_div]
  exact hg.div hf

lemma floor (hf : Slow f) : Slow (fun D => ⌊f D⌋₊) :=
  hf.of_le (fun _ => Nat.cast_nonneg _) (fun D => Nat.floor_le (hf.nonneg D))

lemma ceil (hf : Slow f) : Slow (fun D => ⌈f D⌉₊) :=
  (hf.add one).of_le (fun _ => Nat.cast_nonneg _)
    (fun D => (Nat.ceil_lt_add_one (hf.nonneg D)).le)

lemma pitch_inv : Slow (fun D => D.pitch⁻¹) := by
  unfold Deck.pitch
  apply inv_div (const (by norm_num))
  exact (const (by norm_num)).mul n

lemma δ_inv : Slow (fun D => D.δ⁻¹) := by
  unfold Deck.δ
  apply inv_div pitch_inv
  exact (const (by norm_num)).mul (n.pow _)

lemma ρ_inv : Slow (fun D => D.ρ⁻¹) := by
  unfold Deck.ρ
  exact inv_div δ_inv (const (by norm_num))

lemma η_inv : Slow (fun D => D.η⁻¹) := by
  unfold Deck.η
  apply inv_div ρ_inv
  exact (const (by norm_num)).mul (n.pow _)

lemma σ_inv : Slow (fun D => D.σ⁻¹) := by
  unfold Deck.σ
  exact inv_div η_inv (const (by norm_num))

lemma beats_exp (hf : Slow f) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) {ε : ℝ} (he : 0 < ε) :
    ∃ n₀, ∀ D : Deck, n₀ ≤ D.n → f D * r^D.n < ε := by
  obtain ⟨k,hk⟩ := hf.power
  obtain ⟨n₀,h⟩ := eventually_atTop.mp
    ((tendsto_pow_const_mul_const_pow_of_lt_one k hr hr').eventually (gt_mem_nhds he))
  exact ⟨n₀, fun D hn =>
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (hk D) (pow_nonneg hr _)) (h _ hn)⟩

end Slow

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello
