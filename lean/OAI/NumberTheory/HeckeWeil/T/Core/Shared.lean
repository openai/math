module
public import OAI.NumberTheory.HeckeWeil.T.Core.Move
public import OAI.NumberTheory.Transcendence.Tensor.Price.Sums

/-!
# Shared label slope

GHZ (shared label) quote is the rate times log alphabet size,
by powering and monotonicity. Not yet assuming direct sum rule.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open scoped Classical

variable {E K X Y : Type} [NormedAddCommGroup E] [Field K]
variable {C : Tariff K} {p : Book E K}
variable [Finite X] [Finite Y]

/-- GHZ has an identity label at each site of s. -/
abbrev ghzView (s : Finset E) (X : Type) := View.copies s (id : X → X)

/-- GHZ quote. -/
def Book.ghz (p : Book E K) (s : Finset E) (X : Type) [Finite X] :=
  p.vval (ghzView s X) 1

/-- Rate per log alphabet size. -/
def Book.rate (p : Book E K) (s : Finset E) : ℝ :=
  (p.ghz s Bool).unbotD 0 / Real.log 2

omit [NormedAddCommGroup E] [Finite X] in
lemma ghz_sep {s : Finset E} (hs : s.Nonempty) : (ghzView s X).Separates :=
  fun _ _ r => hs.elim fun a ha => r a ha

namespace Rules

variable (h : Rules C p)
include h

variable {s : Finset E}

lemma ghz_nonneg (hs : s.Nonempty) [Nonempty X] : 0 ≤ p.ghz s X := by
  simpa [Book.ghz] using h.ventry (ghz_sep hs) 1 (Classical.ofNonempty : X)

lemma ghz_mono (hs : s.Nonempty) (hle : Nat.card X ≤ Nat.card Y) :
    p.ghz s X ≤ p.ghz s Y := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hle
  unfold Book.ghz
  obtain ⟨f⟩ := (Function.Embedding.nonempty_of_card_le hle)
  obtain ⟨a, ha⟩ := hs
  have b := box_has (V := ghzView s Y)
    (View.has_copies ha id) (Set.range f)
  simp only [Set.preimage_id] at b
  apply le_trans _ (h.vproject b 1)
  apply le_of_eq
  apply h.vval_embed f f.injective
  · simp [ghzView]
  · simp
  · exact fun y ne => not_not.mp (fun (hn : y ∉ Set.range f) => ne (Set.indicator_of_notMem hn _))

lemma ghz_pow (s : Finset E) (X : Type) [Finite X] (n : ℕ) :
    p.ghz s (Fin n → X) = n • p.ghz s X := by
  rw [Book.ghz, Book.ghz, ← h.vval_pow]
  congr 1
  · ext
    simp only [ghzView, View.rel_copies, id_eq, funext_iff, View.rel_pow]
    exact forall_comm
  · ext; simp

lemma compare_ghz (hs : s.Nonempty) [Nonempty X] [Nonempty Y] (m n : ℕ)
    (hle : m * bits X ≤ n * bits Y) :
    m • p.ghz s X ≤ n • p.ghz s Y := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  rw [← h.ghz_pow, ← h.ghz_pow]
  apply h.ghz_mono hs
  have hb : bits (Fin m → X) ≤ bits (Fin n → Y) := by simpa [bits_fun] using hle
  rw [bits_le_iff, rpow_bits] at hb
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]; exact_mod_cast hb

omit h in
private lemma squeeze {x y c : ℝ} (hy : 0 ≤ y) (hc : 0 ≤ c)
    (hu : ∀ m n : ℕ, m * c ≤ n → m * x ≤ n * y)
    (hl : ∀ m n : ℕ, (n : ℝ) ≤ m * c → n * y ≤ m * x) :
    x = y * c := by
  by_contra ne
  obtain ⟨m, hm⟩ := exists_nat_gt (y / |x - y * c|)
  rw [div_lt_iff₀ (abs_pos.mpr (sub_ne_zero.mpr ne))] at hm
  rw [← abs_of_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ _), ← abs_mul, lt_abs] at hm
  have hmc := mul_nonneg (Nat.cast_nonneg m) hc
  rcases hm with hm | hm
  · linarith only [hm, hu m _ (Nat.le_ceil _),
      mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one hmc).le hy]
  · linarith only [hm, hl m _ (Nat.floor_le hmc),
      mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one (m * c)).le hy]

lemma ghz_coe (hs : s.Nonempty) (X : Type) [Finite X] [Nonempty X] :
    ↑((p.ghz s X).unbotD 0) = p.ghz s X := by
  have h0 : 0 ≤ p.ghz s X := h.ghz_nonneg hs
  generalize p.ghz s X = z at *
  cases z with
  | bot => simp at h0
  | coe => rfl

lemma rate_nonneg (hs : s.Nonempty) : 0 ≤ p.rate s := by
  apply div_nonneg _ (Real.log_pos (by norm_num)).le
  rw [← WithBot.coe_nonneg, h.ghz_coe hs]
  exact h.ghz_nonneg hs

lemma ghz_eq (hs : s.Nonempty) (X : Type) [Finite X] [Nonempty X] :
    p.ghz s X = ↑(p.rate s * Real.log (Nat.card X)) := by
  rw [← h.ghz_coe hs, WithBot.coe_eq_coe, Book.rate, div_mul_eq_mul_div, mul_div_assoc]
  change _ = _ * bits X
  apply squeeze _ (bits_nonneg X)
  · intro m n hn
    rw [← nsmul_eq_mul, ← nsmul_eq_mul, ← WithBot.coe_le_coe, WithBot.coe_nsmul,
      WithBot.coe_nsmul, h.ghz_coe hs, h.ghz_coe hs]
    exact h.compare_ghz hs _ _ (by simpa)
  · intro m n hn
    rw [← nsmul_eq_mul, ← nsmul_eq_mul, ← WithBot.coe_le_coe, WithBot.coe_nsmul,
      WithBot.coe_nsmul, h.ghz_coe hs, h.ghz_coe hs]
    exact h.compare_ghz hs _ _ (by simpa)
  · rw [← WithBot.coe_nonneg, h.ghz_coe hs]
    exact h.ghz_nonneg hs

end Rules

end OAI.NumberTheory.HeckeWeil.T
