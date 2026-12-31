module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Amp.Rows
public import OAI.NumberTheory.Langlands.BlochKato.TP.Amp.Cylinder
public import OAI.NumberTheory.Langlands.BlochKato.TP.Amp.Schedule

/-!
# Amplification

Transferred implication on a large enough batch yields a small single-row
entropy cost before transfer. Specialized bound on a probing schedule.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Amp

open Scale Filter
open scoped NNReal ENNReal

variable {E : Point} {κ : ℕ → Cardinal.{0}} (T : Transfer (fun _ => E) κ)
variable {I X : ℕ → Type} [∀ n, MulAction E.M (X n)] [∀ n, Nonempty (X n)]

private def batch (I : ℕ → Type) (A : ∀ n, Set (X n)) (n : ℕ) :
    Set (I n → X n) := {x | ∀ i, x i ∈ A n}

variable {A : ∀ n, Set (X n)}

omit [∀ n, Nonempty (X n)] in
private lemma stable_batch (a : ∀ᶠ n in uf.f, E.Stable (A n)) :
    ∀ᶠ n in uf.f, E.Stable (batch I A n) := by
  filter_upwards [a] with n ha
  exact fun m _ hx i => ha m (hx i)

variable (I A) [∀ n, Finite (I n)]

lemma collapse (B : ∀ n, Set (X n))
    (a : ∀ᶠ n in uf.f, E.Stable (A n))
    (b : ∀ᶠ n in uf.f, E.Stable (B n))
    (h : ∀ x : T.Obj (fun n => I n → X n), Rows T A x → Rows T B x) :
    ∀ᶠ n in uf.f, Nat.card (I n) * E.h (A n) (B n) < ENNReal.ofReal (unit n) := by
  have ht := (T.set_subset_iff_tendsto (stable_batch (I := I) a) (stable_batch b)).mp
    (fun x => h x)
  filter_upwards [a, ht.eventually (gt_mem_nhds zero_lt_one)] with n a h
  let := Fintype.ofFinite (I n)
  rw [Nat.card_eq_fintype_card, ← h_power a]
  apply lt_of_mul_lt_mul_left' (a := weight n)
  rw [weight_cancel]
  exact h

lemma collapse_at (B : ∀ n, Set (X n)) {c : ℕ → ℝ}
    (a : ∀ᶠ n in uf.f, E.Stable (A n))
    (b : ∀ᶠ n in uf.f, E.Stable (B n))
    (size : ∀ᶠ n in uf.f, unit n ≤ Nat.card (I n) * c n)
    (h : ∀ x : T.Obj (fun n => I n → X n), Rows T A x → Rows T B x) :
    ∀ᶠ n in uf.f, E.h (A n) (B n) ≤ ENNReal.ofReal (c n) := by
  filter_upwards [collapse T I A B a b h, size] with n he hc
  have ht := he.trans_le (ENNReal.ofReal_le_ofReal hc)
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast] at ht
  exact (lt_of_mul_lt_mul_left' ht).le

lemma Probe.collapse (B : ∀ n, Set (X n)) {k : ℕ → ℕ} (hk : Probe k)
    (a : ∀ᶠ n in uf.f, E.Stable (A n))
    (b : ∀ᶠ n in uf.f, E.Stable (B n))
    (size : ∀ᶠ n in uf.f, n ^ 4 ≤ Nat.card (I n))
    (h : ∀ x : T.Obj (fun n => I n → X n), Rows T A x → Rows T B x) :
    ∀ᶠ n in uf.f, E.h (A n) (B n) ≤ (2 ^ k n)⁻¹ := by
  have hs : ∀ᶠ n in uf.f, unit n ≤ Nat.card (I n) * (2 ^ k n : ℝ)⁻¹ := by
    growth [hk, huge_N, size, Eventually.of_forall (f := uf.f) unit_eq]
  filter_upwards [collapse_at T I A B (c := fun n => (2 ^ k n : ℝ)⁻¹) a b hs h] with n h'
  rwa [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_ofNat] at h'

lemma collapse_zero {Y : Type} [MulAction E.M Y] [Nonempty Y] (A B : Set Y)
    (a : E.Stable A) (b : E.Stable B)
    (size : ∀ᶠ n in uf.f, n ^ 4 ≤ Nat.card (I n))
    (h : ∀ x : T.Obj (fun n => I n → Y), Rows T (fun _ => A) x → Rows T (fun _ => B) x) :
    E.h A B = 0 := by
  by_contra ne
  obtain ⟨c,_,pos,hc⟩ := ENNReal.lt_iff_exists_real_btwn.mp
    (pos_iff_ne_zero.mpr ne)
  have hp := ENNReal.ofReal_pos.mp pos
  have hs : ∀ᶠ n in uf.f, unit n ≤ Nat.card (I n) * c := by
    growth [hp, huge_N, size, Eventually.of_forall (f := uf.f) unit_eq]
  have e := collapse_at T I (fun _ => A) (fun _ => B) (c := fun _ => c)
    (eventually_const.mpr a) (eventually_const.mpr b) hs h
  exact hc.not_ge (eventually_const.mp e)

end OAI.NumberTheory.Langlands.BlochKato.TP.Amp
