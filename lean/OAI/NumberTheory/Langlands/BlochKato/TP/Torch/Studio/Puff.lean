module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Stoke
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Small powers as literal multipliers of small cost
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Studio

open Filter MPoly MvPolynomial

variable {μ : Type} {u : Ultrafilter ℕ} {F : GField}

def trimSize (f : Poly μ) (i : μ) : ℝ := degreeOf i f + 1

lemma trim_pos (f : Poly μ) (i) : 0 < trimSize f i := by unfold trimSize; positivity

def puff (u : Ultrafilter ℕ) (f : Poly μ) (ε : ℝ) : Raw μ u :=
  ↑(fun n : ℕ => f ^ lip n ε)

variable {f : Poly μ} {ε : ℝ}

lemma puff_ne (hf : f ≠ 0) : puff u f ε ≠ 0 :=
  raw_ne.mpr (.of_forall fun _ => pow_ne_zero _ hf)

lemma lip_small (he : 0 < ε) :
    ∀ᶠ n in atTop, (lip n ε : ℝ) ≤ n.factorial * (2*ε) := by
  filter_upwards [(fac_grows.atTop_mul_const he).eventually (eventually_ge_atTop 1)] with n hn
  exact (Nat.ceil_lt_add_one (mul_nonneg (fac_pos n).le he.le)).le.trans (by linarith)

lemma puff_deck {p} (hu : (u : Filter ℕ) ≤ atTop) (hf : f ≠ 0)
    (hF : overAt F f) (hp : Coal f p) (he : 0 < ε) :
    puff u f ε ∈ deck u F ((2*ε) • p) ((2*ε) • trimSize f) := by
  have hl := (lip_small he).filter_mono hu
  rw [puff, mem_deck, mem_over, mem_bound hu, mem_rect]
  refine ⟨.of_forall (fun _ => hF.pow _), fun _ hw => hl.mono fun _ hn =>
    (hp.vapor hn).mono le_rfl hw.le, hl.mono ?_⟩
  intro n hn d hd i
  simp only [Pi.zero_apply, mul_zero, Nat.cast_nonneg, true_and,
    Pi.smul_apply, trimSize, smul_eq_mul, ← mul_assoc]
  have ht := monomial_le_degreeOf i hd
  rw [degreeOf_pow_eq _ _ _ hf] at ht
  have ht' := (Nat.cast_le (α := ℝ)).mpr ht
  rw [Nat.cast_mul] at ht'
  refine (ht'.trans (mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg _))).trans_lt ?_
  rw [mul_assoc _ 2 ε]
  exact mul_lt_mul_of_pos_left (lt_add_one _) (mul_pos (fac_pos _) (by positivity : 0 < 2*ε))

lemma lip_shift {r s : ℝ} (h : s ≤ ε+r) (n : ℕ) :
    ⌊(n.factorial : ℝ) * s⌋₊ ≤ lip n ε + ⌊(n.factorial : ℝ) * r⌋₊ := by
  have he : n.factorial * ε ≤ (lip n ε : ℝ) := Nat.le_ceil _
  by_contra! hn
  have hs := (Nat.le_floor_iff' (show lip n ε + ⌊(n.factorial : ℝ) * r⌋₊ + 1 ≠ 0
    by simp)).mp (Nat.succ_le_of_lt hn)
  push_cast at hs
  linarith [Nat.lt_floor_add_one ((n.factorial : ℝ) * r),
    mul_le_mul_of_nonneg_left h (fac_pos n).le]

lemma puff_jet {i x r s} (h : s ≤ ε+r) {z : Raw μ u} (hz : z ∈ jet u i x r) :
    puff u (X i - C x) ε * z ∈ jet u i x s := by
  induction z using Germ.inductionOn
  rw [puff, ← Germ.coe_mul, mem_jet]
  filter_upwards [mem_jet.mp hz] with n hn
  unfold jetAt
  refine (pow_dvd_pow _ (lip_shift h n)).trans ?_
  rw [pow_add]
  exact mul_dvd_mul_left _ hn

lemma overAt_linear (i : μ) {x} (hx : x ∈ F.subfield) : overAt F (X i - C x) := by
  rw [sub_eq_add_neg]
  exact overAt.add (overAt_monomial _ F.subfield.one_mem) (overAt_C hx).neg

end Studio
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
