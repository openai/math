module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Dial
import OAI.NumberTheory.Langlands.PriceBand
import OAI.NumberTheory.Langlands.Price.Tangent

/-!
# Reading scores via short bands

Analytic facts for panels. In particular,
`read_limit` recovers the low reading assuming regularity;
`loud_of` verifies loudness from a gap bound.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Bid

open Filter Topology

variable {Λ R : Type} [Finite Λ] {K : ℝ}

private lemma error {C : TriCat.{0}} {P : Price C} {y : C → ℂ} (h : P.Capped y K)
    (X : C) {a b c : ℝ} (l : a ≤ b) (u : b ≤ c) :
    ‖((b-a) • y X - P.bandHigh y a b X) - (b-a) • y (P.lower a X)‖ ≤
      K * P.mass (P.piece a c X) * (b-a) := by
  rw [sub_right_comm, ←smul_sub, h.charge (P.cut a X).2.2, add_sub_cancel_right,
    ← intervalIntegral.integral_const, P.bandHigh_eq,
    ← intervalIntegral.integral_sub intervalIntegrable_const (h.int X)]
  simpa only [abs_of_nonneg (sub_nonneg.mpr l)] using
    intervalIntegral.norm_integral_le_of_norm_le_const
      (show ∀ t ∈ Set.uIoc a b, ‖y (P.upper a X) - y (P.upper t X)‖ ≤ _ by
        rw [Set.uIoc_of_le l]
        intro t ht
        rw [←h.bdd.piece_eq ht.1.le]
        apply (h.bound _).trans (mul_le_mul_of_nonneg_left _ h.nn)
        rw [P.mass_piece ht.1.le X, P.mass_piece (l.trans u) X]
        exact sub_le_sub_right (P.monotone_mass_lower X (ht.2.trans u)) _)

noncomputable def avg (s : Score) (b : ℝ) : ℂ :=
  (b - 1/2)⁻¹ • s.2 b

lemma loud_iff (s : Score) (a : ℝ) :
    s.Loud a ↔ ∀ b ∈ Set.Ioc (1/2 : ℝ) (3/4), a ≤ ‖avg s b‖ :=
  forall₂_congr fun _ h => by
    rw [avg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (sub_pos.mpr h.1)),
      le_inv_mul_iff₀ (sub_pos.mpr h.1)]

variable {P : Panel Λ R}

lemma avg_error (h : P.Capped K) (x : Λ → R) {b c : ℝ} (l : 1/2 < b) (u : b ≤ c) :
    ‖avg (P.score x) b - P.read x‖ ≤
      K * P.price.mass (P.price.piece (1/2) c (P.cone x)) := by
  have n := sub_pos.mpr l
  apply le_of_mul_le_mul_right _ n
  rw [mul_comm ‖_‖, ←Real.norm_of_nonneg n.le, ←norm_smul, smul_sub,
    avg, smul_inv_smul₀ n.ne', Real.norm_of_nonneg n.le]
  exact error h _ l.le u

lemma loud_of (h : P.Capped K) (x : Λ → R) {a : ℝ}
    (gap : a + K * P.price.mass (P.price.piece (1/2) (3/4) (P.cone x)) ≤ ‖P.read x‖) :
    (P.score x).Loud a :=
  (loud_iff ..).mpr fun _ l =>
    le_of_add_le_add_right (gap.trans ((norm_le_insert' _ _).trans
      (add_le_add_right ((norm_sub_rev _ _).trans_le (avg_error h x l.1 l.2)) _)))

variable (h : P.Capped K) (r : P.price.Regular)
include h r

lemma read_limit (x : Λ → R) :
    Tendsto (avg (P.score x)) (𝓝[>] (1/2)) (𝓝 (P.read x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have t := (((r (P.cone x) (1/2)).mono Set.Ioi_subset_Ici_self).tendsto.sub_const
    (P.price.mass (P.price.lower (1/2) (P.cone x)))).const_mul K
  rw [sub_self, mul_zero] at t
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ t
  filter_upwards [self_mem_nhdsWithin] with b hb
  rw [←P.price.mass_piece (le_of_lt hb)]
  exact avg_error h x hb le_rfl

lemma read_loud {x : Λ → R} {a : ℝ} (l : (P.score x).Loud a) : a ≤ ‖P.read x‖ :=
  ge_of_tendsto (read_limit h r x).norm
    (Eventually.mono (eventually_mem_set.mpr (Ioc_mem_nhdsGT (by norm_num))) ((loud_iff ..).mp l))

lemma read_eq {x y : Λ → R} (e : P.score x = P.score y) :
    P.read x = P.read y :=
  tendsto_nhds_unique (read_limit h r x) (e.symm ▸ read_limit h r y)

lemma read_zero {x : Λ → R} (e : (P.score x).2 = 0) :
    P.read x = 0 :=
  tendsto_nhds_unique (read_limit h r x)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun _ => by simp [avg, e]))

omit h r
variable {I : Type} {F : Filter I} [F.NeBot] {x : I → Score} {X : Score}

lemma loud_limit {a : ℝ} (t : Tendsto x F (𝓝 X))
    (l : ∀ᶠ i in F, (x i).Loud a) : X.Loud a :=
  fun b hb => ge_of_tendsto (tendsto_pi_nhds.mp t.snd_nhds b).norm
    (l.mono fun _ h => h b hb)

lemma silent_limit (t : Tendsto x F (𝓝 X))
    (s : ∀ᶠ i in F, (x i).2 = 0) : X.2 = 0 :=
  tendsto_nhds_unique t.snd_nhds (tendsto_const_nhds.congr' (s.mono fun _ e => e.symm))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Bid
