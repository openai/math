module

public import OAI.NumberTheory.Langlands.BlockMotion
public import OAI.NumberTheory.Langlands.SeedBounded
import OAI.NumberTheory.Langlands.LawShear
public import OAI.NumberTheory.Langlands.Separation.Primitive
import OAI.NumberTheory.Langlands.NFlag.ScoreDiv

/-!
# One-gate displacement from bounded seed

Extract the displacement primitive for P4 from bounded separation
of flags (P4 neutral:seed).

The seed has main and auxiliary registers jointly as seed indices.
So it accepts gates even on the big system. The switching gap is
Ω(√d). We suppress the auxiliary switch by dyadic requests, giving
an O(√m') upper bound, m' the auxiliary bit length. This preserves
the main switching gap and permits acting instead on an external
auxiliary register, by conjugation.
-/

public section

namespace OAI.NumberTheory.Langlands.SeedBounded

open Real NFlag Law

theorem primitive (B : ℕ) :
    ∃ s > 0, ∀ δ : ℝ, 0 < δ → ∃ a > 0,
      ∀ (C : Ac) [Abel C] [Measured C] [QLinear C],
      SeedBounded C B → ∀ m, B ≤ m →
      ∀ k : ℕ, (2:ℝ)^k ≤ a * m →
      ∀ (I J : Type) [Finite I] [Finite J], Nat.card I = 2^m → Nat.card J = 2^(2^k) →
      ∀ u : MatIso (J × I) (J × I),
        ∃ E : C, 0 < len C E ∧
        ∃ R : ℝ, 0 < R ∧
        ∃ (n : ℕ) (G : NFlag n (Sb (copies I E))), n ≤ R ∧
          s * R ≤ G.switchRms ∧
          (G.replicate J).motion u ≤ δ * R := by
  let H : ℝ := B + 1
  have hh : 1 ≤ H := le_add_of_nonneg_left (by positivity)
  have hp : 0 < H := zero_lt_one.trans_le hh
  have hb : (B:ℝ) ≤ H := le_add_of_nonneg_right zero_le_one
  let s := 1 / (2 * H)
  have sp : 0 < s := by unfold s; positivity
  refine ⟨s, sp, fun δ hδ => ?_⟩
  let ε := min δ s
  have ep : 0 < ε := lt_min hδ sp
  let c := 1200 * H
  have cp : 0 < c := by unfold c; positivity
  refine ⟨(ε / c)^2, by positivity, ?_⟩
  intro C _ _ _ seed m hm k hk I J _ _ hi hj u
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  rw [Nat.card_eq_fintype_card] at hi hj
  have jp : 0 < Fintype.card J := by rw [hj]; positivity
  have : Nonempty J := Fintype.card_pos_iff.mp jp
  have : Nonempty I := Fintype.card_pos_iff.mp (by rw [hi]; positivity)
  let d := 2^k + m
  let S := Fin (2^k)
  obtain ⟨b,-⟩ : ∃ b : Blocks S k, _ := Blocks.exists_equiv (Equiv.refl _)
  let w : J ≃ (S → Bool) := Fintype.equivOfCardEq (by simp [S, hj])
  let a := w.prodCongr (Equiv.refl I)
  obtain ⟨P,pp,n,F,hn,hf,low⟩ := seed d (hm.trans (Nat.le_add_left ..)) (J × I)
    (by rw [Fintype.card_prod, hj, hi, ← pow_add])
    (u.request.pair (b.bitBook.map (blockMat a a)))
  let R := √(H * d)
  have dp : 0 < d := by unfold d; positivity
  have rp : 0 < R := by unfold R; positivity
  have rs : R^2 = H * d := Real.sq_sqrt (by positivity)
  have gate := u.request_motion F (f := fun t => B * (1+t+1)) hf.left
  push_cast at gate
  have aux := b.switch_bit_le (F.group a) (D := B * 2) fun i =>
    Loss.mono (MatLoss.group _ (hf.right.map i)) (by rw [mul_assoc]; gcongr; omega)
  unfold a at aux
  rw [← reindex_group, switchRms_reindex] at aux
  push_cast at aux
  have err : 3 * B + 2 * (F.group (Equiv.refl _)).switchRms ≤ ε * R := by
    have st : (1:ℝ) ≤ √(2^k) := Real.one_le_sqrt.mpr (one_le_pow₀ (by norm_num))
    calc
      _ ≤ √(2^k) * c := by
        have p := mul_le_mul_of_nonneg_right st (show (0:ℝ) ≤ B by positivity)
        have q := mul_le_mul_of_nonneg_left hb (show 0 ≤ √(2^k) by positivity)
        unfold c
        linarith only [p,q,aux,show (0:ℝ) ≤ B by positivity]
      _ ≤ _ := by
        rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow, mul_pow ε, rs,
          Real.sq_sqrt (by positivity)]
        rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hk
        refine hk.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
        exact le_trans (by exact_mod_cast Nat.le_add_left m (2^k))
          (le_mul_of_one_le_left (show (0:ℝ) ≤ d by positivity) hh)

  refine ⟨copies J P, ?_, R, rp, n, F.group (Equiv.prodComm ..), ?_, ?_, ?_⟩
  · unfold copies
    rw [Length.apply_bipro, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    positivity
  · rw [← sq_le_sq₀ (by positivity) rp.le, rs]
    exact le_trans (by exact_mod_cast hn) (mul_le_mul_of_nonneg_right hb (by positivity))
  · have l : 2 * s * R ≤ F.switchRms := by
      unfold s
      rw [← mul_div_assoc, mul_one, div_mul_eq_mul_div,
        div_le_iff₀ (by positivity)]
      rw [← sq_le_sq₀ (by positivity)
        (mul_nonneg F.switchRms_nonneg (by positivity)), mul_pow, rs]
      have t := low.trans (mul_le_mul_of_nonneg_right hb (sq_nonneg _))
      linarith only [mul_le_mul_of_nonneg_left t hp.le]
    linarith only [l, err, F.switchRms_prod_le, show (0:ℝ) ≤ B by positivity,
      mul_le_mul_of_nonneg_right (show ε ≤ s from min_le_right ..) rp.le,
      mul_pos sp rp]
  · refine (F.motion_outside u).trans ?_
    linarith only [gate, err, mul_le_mul_of_nonneg_right
      (show ε ≤ δ from min_le_left ..) rp.le]

end OAI.NumberTheory.Langlands.SeedBounded

namespace OAI.NumberTheory.Langlands.Separation

open NFlag Filter

universe u

theorem uniformWeak_seedBounded (B : ℕ) :
    UniformWeak.{u} (fun C => SeedBounded C B) := by
  obtain ⟨s, sp, h⟩ := SeedBounded.primitive.{u} B
  refine ⟨s, sp, fun δ hδ => ?_⟩
  obtain ⟨a, ap, ha⟩ := h δ hδ
  refine ⟨a, ap, (eventually_ge_atTop B).mono ?_⟩
  intro m hm C _ _ _ _ hc k hk I J _ _ hi hj u
  obtain ⟨E,p,R,hR,n,G,r,g,d⟩ := ha C hc m hm k hk I J hi hj u
  exact ⟨E,p,G.scoreDiv hR, G.inRange_scoreDiv _ (by norm_num) (by rwa [one_mul]),
    by rw [switch_scoreDiv]; exact (le_div_iff₀ hR).mpr g,
    by
      rw [replicate_scoreDiv, act_scoreDiv, nd2_scoreDiv]
      exact (div_le_iff₀ hR).mpr d⟩

end OAI.NumberTheory.Langlands.Separation
