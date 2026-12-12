module

public import OAI.NumberTheory.ABC.Effective.Line.DegreeBound
import OAI.NumberTheory.ABC.Effective.Line.DirectionalLoss
import OAI.NumberTheory.ABC.Effective.Line.FrobeniusExtraction
import OAI.RingTheory.LogValuation.Trivial
import OAI.NumberTheory.ABC.Witt.Determinant

/-!
# Degree restoration

Finish the last part of Proposition `prop:line`. Assume an auxiliary
polynomial good in every direction and nonvanishing at target `x`,
but at degree multiplied by `p^n`.

Use greedy extraction (`FrobeniusExtraction`, same as for the valued zero
estimate) repeatedly, each time:

* paying directional loss for differentiation weight up to `2*p^s`,
  by seed stability,
* then taking a Frobenius root.

Greedy choice uses the (semi-)valuation recording vanishing at `x`;
thus each step preserves nonvanishing. Total extra loss at final degree
is at most `4*p^(s - 1)`.
-/

namespace OAI.NumberTheory.ABC.Effective.Line
open ABC.Zero ABC.Witt ABC.Count ABC.Vanishing OAI.RingTheory

section
variable {K ι : Type} [Field K] {p s : ℕ} [Fact p.Prime] [NeZero s] [CharP K p]
variable {ε d L : ℝ}
variable {c : ι → Matrix (Fin 2) (Fin 2) (Witt.W p s K)}
variable {f g : WP (Fin 2) s K}

private lemma Loss.of_frobenius (h : Loss p ε (p * d) (p * L) c (f ^ p)) :
    Loss p ε d L c f := by
  intro i
  have hi := h i
  rw [map_pow] at hi
  constructor
  · apply Low.of_frobenius (p := p)
    rw [mul_sub, mul_left_comm (p : ℝ)]
    exact hi.1
  · intro e he hep
    apply Low.of_frobenius (p := p)
    rw [mul_sub, mul_left_comm (p : ℝ), mul_left_comm (p : ℝ) _ L, ← map_pow]
    exact hi.2 e he hep

variable (hc : ∀ i, ∃ a : Matrix (Fin 2) (Fin 2) (Witt.W p s K), c i * a = 1)
include hc

private lemma Loss.iter_tangent (h : Loss p ε d L c f) (i : Fin 2) (j : Fin s) (n : ℕ) :
    Loss p ε d (L + n * (p : ℝ) ^ j.val) c ((D p i j)^[n] f) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, Function.iterate_succ_apply', D_apply]
    simpa only [Finsupp.weight_single, one_smul, wt] using
      ih.invDeriv hc (Finsupp.single (i, j) 1)

private lemma Loss.reach {m : ℕ} (r : Root.Reach p m f g) (h : Loss p ε d L c f) :
    Loss p ε d (L + m) c g := by
  induction r generalizing L with
  | refl => exact h.mono (le_add_of_nonneg_right (by positivity))
  | trans _ _ u v =>
    rw [Nat.cast_add, ← add_assoc]
    exact v (u h)
  | op f i j n a _ =>
    rw [Nat.cast_mul, Nat.cast_pow]
    exact (h.mul_right _).iter_tangent hc i j n

variable [PerfectRing K p] {x : Fin 2 → Witt.W p s K}

private lemma step
    (hd : Deg (wt p) (p * d) f)
    (hf : Loss p ε (p * d) (p * L + 4 * (p : ℝ) ^ (s - 1)) c f)
    (hx : waeval x f ≠ 0) :
    ∃ g, Deg (wt p) d g ∧ Loss p ε d (L + 4 * (p : ℝ) ^ (s - 1)) c g ∧ waeval x g ≠ 0 := by
  obtain ⟨g, r, hv⟩ := Root.greedy p
    ((LogValuation.trivialValuation K ℤ).comap (waeval x).toRingHom) (t := 0) le_rfl (by simp)
    s le_rfl f (by intro i j hj; omega)
  refine ⟨g, (r.degree hd).of_frobenius, ?_, ?_⟩
  · apply Loss.of_frobenius
    refine (hf.reach hc r).mono ?_
    rw [Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
    have hp : 2 ≤ (p : ℝ) := by exact_mod_cast (Fact.out (p := p.Prime)).two_le
    have hs : (p : ℝ) ^ s = (p : ℝ) * (p : ℝ) ^ (s - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (NeZero.pos s)]
    rw [hs]
    linarith only [mul_le_mul_of_nonneg_right hp (show 0 ≤ (p : ℝ) ^ (s - 1) by positivity)]
  · simp only [LogValuation.comap_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      smul_zero, add_zero] at hv
    intro h
    rw [map_pow, h, zero_pow (Fact.out (p := p.Prime)).ne_zero, LogValuation.map_zero,
      LogValuation.trivialValuation_apply_of_ne_zero hx] at hv
    exact (WithBot.bot_lt_coe (0 : ℤ)).not_ge hv

private lemma descend (n : ℕ)
    (hd : Deg (wt p) ((p : ℝ) ^ n * d) f)
    (hf : Loss p ε ((p : ℝ) ^ n * d) ((p : ℝ) ^ n * L + 4 * (p : ℝ) ^ (s - 1)) c f)
    (hx : waeval x f ≠ 0) :
    ∃ g, Deg (wt p) d g ∧ Loss p ε d (L + 4 * (p : ℝ) ^ (s - 1)) c g ∧ waeval x g ≠ 0 := by
  induction n generalizing f with
  | zero =>
    rw [pow_zero, one_mul] at hd hf
    rw [one_mul] at hf
    exact ⟨f, hd, hf, hx⟩
  | succ n ih =>
    rw [pow_succ', mul_assoc] at hd hf
    rw [mul_assoc _ _ L] at hf
    obtain ⟨_, hd', hf', hx'⟩ := step hc hd hf hx
    exact ih hd' hf' hx'

end

public theorem restore : Restore := by
  intro K ι _ p s _ _ _ _ ε T h c hc n f hd hf x hx
  obtain ⟨g, hd', hg, hx'⟩ := descend hc n hd
    (hf.mono (le_add_of_nonneg_right (by positivity))) hx
  refine ⟨g, ⟨hd', fun i => end_loss (hg i) (by positivity) ?_⟩, hx'⟩
  linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ (p : ℝ) ^ (s - 1) by positivity)]

end OAI.NumberTheory.ABC.Effective.Line
