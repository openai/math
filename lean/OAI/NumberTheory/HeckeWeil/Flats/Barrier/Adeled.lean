module
public import OAI.NumberTheory.HeckeWeil.T.Cloud.Support
public import OAI.NumberTheory.HeckeWeil.Flats.Barrier.Rail
public import OAI.NumberTheory.Transcendence.Arith.Place.Padic

/-!
# Adelic obstruction on integral tensors
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Barrier

open OAI.NumberTheory.Transcendence Tensor Arith OAI.NumberTheory.HeckeWeil.T
open MeasureTheory Filter
open scoped Classical

variable {k : ℕ} {H : ExactPrice (Point k) ℚ}
variable {φ : ∀ v : Place ℚ, OAI.NumberTheory.HeckeWeil.T.Coeff v} {t : ℝ} {ht : 0 < t}
local notation "C" v:max => OAI.NumberTheory.HeckeWeil.T.Coeff.tariff (φ v) ht

variable {v : Place ℚ} {P : Price (Point k) ((φ v).tariff ht)}
variable {X : Type} [Finite X] {L : Layout (Point k) X} {T : X → ℚ}

lemma cost (h : Compatible H (φ v) ht P) :
    P.val L ((φ v).emb ∘ T) ≤ H.val L T + (C v).mass ((φ v).emb ∘ T) := by
  rw [Tariff.mass]; exact h.upper ..

lemma mass {z : ℤ} (h : ∀ x, v.abv (T x) ≤ 2 ^ z) :
    (C v).mass ((φ v).emb ∘ T) ≤ bit (t * z) + ↑((C v).c * Real.log (Nat.card X)) := by
  let := Fintype.ofFinite X
  rw [Tariff.mass_eq, Nat.card_eq_fintype_card]
  apply OAI.NumberTheory.ExtendedRiemannHypothesis.soft_le_add_log_card (C v).c_nonneg
  intro x
  change (C v).charge ‖(φ v).emb (T x)‖ ≤ _
  rw [OAI.NumberTheory.HeckeWeil.T.Coeff.isom]
  refine ((C v).charge_mono (v.abv.nonneg _) (h _)).trans ?_
  rw [Tariff.charge_of_ne _ (by positivity), Real.log_zpow, bit, mul_assoc]
  exact le_rfl

lemma mass_fin (hv : ¬v.IsInf) {z : ℤ} (h : ∀ x, v.abv (T x) ≤ 2 ^ z) :
    (C v).mass ((φ v).emb ∘ T) ≤ bit (t * z) := by
  exact (mass h).trans (by rw [(C v).c_nonarch hv, zero_mul, WithBot.coe_zero, add_zero])

lemma mass_inf (hv : v.IsInf) {d : ℕ} (hd : Nat.card X = 2 ^ (2 * d)) {z : ℤ}
    (h : ∀ x, |T x| ≤ 2 ^ z) :
    (C v).mass ((φ v).emb ∘ T) ≤ bit (t * (z + d)) := by
  have arch (x : ℚ) : v.abv x = (↑|x| : ℝ) := by
    cases v with
    | inf v => change v x = _; simp
    | fin => simp at hv
  refine (mass (z := z) (fun x => by
    rw [arch]
    simpa only [Rat.cast_zpow, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr (h x))).trans ?_
  have c : (C v).c = t / 2 := ite_eq_left hv
  rw [hd, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, c, bit, bit, ← WithBot.coe_add,
    WithBot.coe_le_coe, Nat.cast_mul, Nat.cast_ofNat]
  exact le_of_eq (by ring)

lemma integral_fin (hv : ¬v.IsInf) (h : Compatible H (φ v) ht P)
    (hi : ∀ x, ∃ n : ℤ, T x = n) :
    P.val L ((φ v).emb ∘ T) ≤ H.val L T := by
  have hm x : v.abv (T x) ≤ 2 ^ (0 : ℤ) := by
    obtain ⟨n, e⟩ := hi x
    rw [e, zpow_zero]
    exact (IsNonarchimedean.apply_intCast_le_one (by simp) (map_one v.abv)
      (map_neg_eq_map v.abv) (v.isNonarchimedean hv))
  refine (cost h).trans (add_le_of_nonpos_right ?_)
  simpa [bit_zero] using mass_fin (φ := φ) (ht := ht) hv hm

variable (D : Thermal H φ ht)
include D

lemma exists_good (v : Place ℚ) : ∃ P, Compatible H (φ v) ht P :=
  let ⟨P, h⟩ := Filter.nonempty_of_mem (support_ae (D.μ v))
  ⟨P, D.compatible v P h⟩

lemma integral_inf (hi : ∀ x, ∃ n : ℤ, T x = n) {a : ℝ}
    (h : ∀ v : Place ℚ, v.IsInf → ∀ P, Compatible H (φ v) ht P →
      P.val L ((φ v).emb ∘ T) ≤ bit a) :
    H.val L T ≤ bit a := by
  by_contra! bad
  have ne := mt H.val_eq_bot.mpr (ne_bot_of_gt bad)
  have he : ↑(H.real L T) = H.val L T := H.rules.coe_real L ne
  rw [← he, bit, WithBot.coe_lt_coe] at bad
  obtain ⟨_, nn, s⟩ := D.arithmetic L ne
  let f (v) := ∫ P, P.real L ((φ v).emb ∘ T) ∂(D.μ v)
  have le (v) (b : ℝ) (hb : ∀ P, Compatible H (φ v) ht P →
      P.val L ((φ v).emb ∘ T) ≤ ↑b) : f v ≤ b := by
    have nz : (φ v).emb ∘ T ≠ 0 := by
      intro e; apply ne; ext x; apply (φ v).emb.injective; simpa using congrFun e x
    refine (integral_mono_ae (D.integrable v L _) (integrable_const b) ?_).trans (by simp)
    filter_upwards [support_ae (D.μ v)] with P hP
    apply WithBot.coe_le_coe.mp
    exact (P.rules.coe_real L nz).le.trans (hb P (D.compatible v P hP))
  have lt (v : Place ℚ) (hv : v.IsInf) : v.weight * (f v - H.real L T) < 0 :=
    mul_neg_of_pos_of_neg v.weight_pos (sub_neg.mpr ((le v _ (h v hv)).trans_lt bad))
  apply (hasSum_lt _ (lt (.inf (Classical.ofNonempty)) rfl) s hasSum_zero).not_ge nn
  intro v
  by_cases hv : v.IsInf
  · exact (lt v hv).le
  · exact mul_nonpos_of_nonneg_of_nonpos v.weight_pos.le (sub_nonpos.mpr
      (le v _ fun _ hp => (integral_fin hv hp hi).trans he.ge))

end OAI.NumberTheory.HeckeWeil.Flats.Barrier
