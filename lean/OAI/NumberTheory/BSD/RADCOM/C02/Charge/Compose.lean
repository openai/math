module
public import OAI.NumberTheory.BSD.RADCOM.C02.Charge.Theory
public import OAI.NumberTheory.BSD.RADCOM.C02.Charge.Cert
import OAI.NumberTheory.BSD.RADCOM.C02.Charge.PaidFacts
import OAI.NumberTheory.BSD.RADCOM.C02.Charge.Budget

/-!
# Composition: certifying the matrix observations

The purely algebraic half of the matrix charge argument.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Charge
open Matrix Real

variable {K : Type} [Field K]

section Mix

variable {I J X : Type} [Fintype I] (e : (I × X) ≃ J)

private def mix (s : K) (A : Matrix I I K) (B : Matrix J J K) : Matrix J (I × X) K :=
  Matrix.of fun j ix => s * ∑ i, A i ix.1 * B (e (i, ix.2)) j

private def left (s : K) (B : Matrix J J K) (x : X) : Matrix J I K :=
  Matrix.of fun j i => s * B (e (i, x)) j

variable {s t : K} {A A' : Matrix I I K} {B B' : Matrix J J K}

private lemma slab_mix (x : X) : slab (mix e s A B) x = left e s B x * A := by
  ext j i
  simp only [slab, mix, left, of_apply, mul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private lemma inv_mix [Fintype J] [DecidableEq I] [DecidableEq J] [DecidableEq X]
    (ha : A' * A = 1) (hb : B * B' = 1) (hs : s * t = 1) :
    (mix e t A'ᵀ B'ᵀ)ᵀ * mix e s A B = 1 := by
  ext ⟨i, x⟩ ⟨k, y⟩
  change ((slab (mix e t A'ᵀ B'ᵀ) x)ᵀ * slab (mix e s A B) y) i k = _
  have m : (left e t B'ᵀ x)ᵀ * left e s B y = if x = y then 1 else 0 := by
    ext p q
    have : (if x = y then 1 else 0 : Matrix I I K) p q = (1 : Matrix J J K) (e (q, y)) (e (p, x)) := by
      by_cases h : x = y <;> simp [h, Ne.symm, one_apply, eq_comm]
    rw [this, ← hb, mul_apply, mul_apply]
    refine Finset.sum_congr rfl fun _ _ => ?_
    simp only [transpose_apply, left, of_apply]
    rw [mul_comm (t * _), mul_mul_mul_comm, hs, one_mul]
  rw [slab_mix, slab_mix, transpose_mul, transpose_transpose, Matrix.mul_assoc,
    ← Matrix.mul_assoc (left _ _ _ _)ᵀ, m]
  by_cases h : x = y <;> simp [h, ha, one_apply]

private lemma map_mix (d : ℕ+) (σ : K →+* ℂ) :
    (mix e (d.val : K) A B).map σ = mix e (d.val : ℂ) (A.map σ) (B.map σ) := by
  ext j i : 2
  simp [mix]

private lemma int_mix {a b : K} (hs : t * s = a * b)
    (ha : ∀ i j, IsIntegral ℤ (a * A i j)) (hb : ∀ i j, IsIntegral ℤ (b * B i j)) (j i) :
    IsIntegral ℤ (t * mix e s A B j i) := by
  rw [mix, of_apply, ← mul_assoc, hs, Finset.mul_sum]
  refine IsIntegral.sum _ fun _ _ => ?_
  rw [mul_mul_mul_comm]
  exact (ha ..).mul (hb ..)

private lemma norm_mix [Nonempty I] {S : ℂ} {P : Matrix I I ℂ} {Q : Matrix J J ℂ} {a b c : ℝ}
    (hs : ‖S‖ ≤ exp c) (hp : ∀ i j, ‖P i j‖ ≤ exp a) (hq : ∀ i j, ‖Q i j‖ ≤ exp b) (j i) :
    ‖mix e S P Q j i‖ ≤ exp (a + ((b + c) + log (Fintype.card I))) := by
  rw [mix, of_apply, Finset.mul_sum, show a + ((b + c) + _) = log (Fintype.card I) + (c + (a + b)) by ring,
      exp_add, exp_add, exp_add, exp_log (by positivity), ← nsmul_eq_mul, ← Finset.card_univ,
      ← Finset.sum_const]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun _ _ => ?_)
  rw [norm_mul, norm_mul]
  gcongr
  · exact hp ..
  · exact hq ..

end Mix

open CT Filter

section

variable {A B : frame} {g : Spin A K} {h : Spin B K}
variable {n : ℕ} {X : Type} [Fintype X] [Nonempty X]
variable {E : ∀ t, (A ⟨n, t⟩ × X) ≃ B ⟨n, t⟩}
variable {H a r b budget u f c : ℝ}

/-- Criterion for the budget, in terms of the bounds supplied by Peels. -/
private def Fits (g : Spin A K) (n : ℕ) (H a r b budget u f c : ℝ) : Prop :=
  ∀ t (w : A ⟨n, t⟩ → ℝ), (∀ i, |w i| ≤ c) → (∑ i, w i) = 0 →
    (∑ i, g.score ⟨n, t⟩ i * w i) ≤ Fintype.card (A ⟨n, t⟩) * f →
    (∀ i, u * w i = 0) ∨ ∃ v : ℝ, 1 ≤ v ∧
      lse H (fun i => a * g.score ⟨n, t⟩ i + v * (u * w i)) -
        lse H (fun i => a * g.score ⟨n, t⟩ i) + r * (2 * b) ≤ v * budget

private lemma normal (fit : Fits g n H a r b budget u f c) (ha : 0 ≤ a) (hu : 0 ≤ u)
    (d : ℕ+) (vh : h.Valid) (σ : K →+* ℂ) (t : ℕ+) [DecidableEq X] [DecidableEq (A ⟨n, t⟩)]
    {e k : ℝ} (hk : 0 ≤ k)
    (P : Peel ((g.mat ⟨n, t⟩).map σ) (g.score ⟨n, t⟩) (t * u) f c e)
    (norm : ∀ i j, ‖σ (h.mat ⟨n, t⟩ i j)‖ ≤ exp k ∧ ‖σ (h.inv ⟨n, t⟩ i j)‖ ≤ exp k) :
    Nonempty ((g.card h n X E d H a r b budget).Normal σ t (u * c)
      (e + ((k + d) + log (Fintype.card (A ⟨n, t⟩))))) := by
  classical
  let M := (h.mat ⟨n, t⟩).map σ
  let N := (h.inv ⟨n, t⟩).map σ
  have d1 : (1 : ℝ) ≤ d := by exact_mod_cast d.pos
  have dn : (d.val : ℂ) ≠ 0 := by exact_mod_cast d.pos.ne'
  have dd : ‖(d.val : ℂ)‖ ≤ exp d := by
    rw [Complex.norm_natCast]
    linarith only [add_one_le_exp (d : ℝ)]
  have di : ‖(d.val : ℂ)⁻¹‖ ≤ exp d := by
    rw [norm_inv, Complex.norm_natCast]
    exact (inv_le_one_of_one_le₀ d1).trans (one_le_exp (zero_le_one.trans d1))
  have swell : exp e ≤ exp (e + ((k + d) + log (Fintype.card (A ⟨n, t⟩)))) :=
    exp_le_exp.mpr (le_add_of_nonneg_right (add_nonneg (add_nonneg hk (zero_le_one.trans d1))
      (log_nonneg (by exact_mod_cast Fintype.card_pos))))
  refine ⟨⟨mix (E t) (d.val : ℂ) P.U M,
    (mix (E t) (d.val : ℂ)⁻¹ P.Vᵀ Nᵀ)ᵀ, P.R, P.T, fun i => u * P.w i, ?_, ?_,
    fun i j => (P.normR i j).trans swell, fun i j => (P.normT i j).trans swell, ?_,
    fun i j nz => mul_le_mul_of_nonneg_left (P.triR i j nz) ha,
    fun i j nz => mul_le_mul_of_nonneg_left (P.triT i j nz) ha, P.rt, ?_, ?_, ?_,
    fit t P.w P.bound P.zero P.fee⟩⟩
  · exact norm_mix _ dd P.normU (fun i j => (norm i j).1)
  · intro i j
    exact norm_mix (P := P.Vᵀ) (Q := Nᵀ) _ di (fun i j => P.normV j i)
      (fun i j => (norm j i).2) j i
  · intro i
    rw [abs_mul, abs_of_nonneg hu]
    exact mul_le_mul_of_nonneg_left (P.bound i) hu
  · exact inv_mix _ P.vu ((vh.map σ).mi _) (mul_inv_cancel₀ dn)
  · intro x
    dsimp only [Spin.card]
    change slab ((mix (E t) (d.val : K) (g.mat _) (h.mat _)).map σ) x = _
    rw [map_mix, slab_mix, slab_mix]
    refine (congrArg (fun A => left (E t) (d.val : ℂ) M x * A) P.eqn).trans ?_
    simp only [Matrix.mul_assoc, mul_assoc]
  · intro s D hs hd
    dsimp only [Spin.card]
    simpa only [mul_assoc] using Budget.lower hd (mul_nonneg hs ha) hu (fun _ h => P.sign h)

private lemma criterion [CharZero K] (vg : g.Valid) (lh : h.Light)
    {dg dh : ℕ+} (cg : g.Cleared dg) (ch : h.Cleared dh) (pp : g.Peels n u f c)
    (hb : ∀ y j, |h.score y j| ≤ b)
    (ha : 0 ≤ a) (hr : 0 ≤ r) (hu : 0 ≤ u) (hh : 0 < H) (nn : 0 ≤ budget)
    (fit : Fits g n H a r b budget u f c) :
    (g.card h n X E (dg * dh) H a r b budget).Cert := by
  classical
  let d := dg * dh
  have dd : (d.val : K) = dg.val * (dh.val : K) := Nat.cast_mul _ _
  refine ⟨hh, nn, A.small _, B.small _, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨M, hm⟩ := vg.bound
    refine ⟨a * M, fun t i => ?_⟩
    dsimp only [Spin.card]
    rw [abs_mul, abs_of_nonneg ha]
    exact mul_le_mul_of_nonneg_left (hm _ _) ha
  · intro t j
    obtain ⟨lo, hi⟩ := abs_le.mp (hb ⟨n, t⟩ j)
    dsimp only [Spin.card]
    exact ⟨mul_nonneg hr (by linarith only [lo]),
      mul_le_mul_of_nonneg_left (by linarith only [hi]) hr⟩
  · intro t j i
    have z := int_mix (A := g.mat ⟨n, t⟩) (B := h.mat ⟨n, t⟩) (E t)
      ((one_mul _).trans dd) (fun _ _ => (cg ..).1) (fun _ _ => (ch ..).1) j i
    rw [one_mul] at z
    exact z
  · refine ⟨d * d, ?_⟩
    dsimp only [Spin.card]
    intro t _ _
    have dn : (d.val : K) ≠ 0 := by exact_mod_cast d.pos.ne'
    refine ⟨_, inv_mix (E t) (vg.im _) (lh.mi _) (mul_inv_cancel₀ dn), fun i j => ?_⟩
    rw [transpose_apply]
    exact int_mix _ (by rw [PNat.mul_coe, Nat.cast_mul, mul_assoc, mul_inv_cancel₀ dn, mul_one, dd])
      (fun i j => (cg _ j i).2) (fun i j => (ch _ j i).2) j i
  · intro σ
    obtain ⟨e, he, ht, P⟩ := pp σ
    obtain ⟨k, hk, nk⟩ := lh.exp_bound σ
    refine ⟨u * c, fun t => e t + ((k + d) + log (Fintype.card (A ⟨n, t⟩))), ?_, ?_, ?_⟩
    · intro t
      exact add_nonneg (he _) (add_nonneg (by positivity)
        (log_nonneg (by exact_mod_cast Fintype.card_pos)))
    · have lim : Tendsto (fun t : ℕ+ => (k + d) / t) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_t
      simpa only [add_div, add_zero] using ht.add (lim.add (A.small.tiny n))
    exact fun t _ _ => normal fit ha hu d lh.toValid σ t hk (P t).some (nk _)

end

public theorem theory_of_cert
    (good : ∀ {K : Type} [Field K] [NumberField K] {C : Card K}, C.Cert → C.Good) :
    Theory := by
  constructor
  · intro K _ _ A B g h lg lh
    obtain ⟨dg, cg⟩ := lg.clear
    obtain ⟨dh, ch⟩ := lh.clear
    use dg * dh
    intro n X _ _ E H a r b hh hr hb
    apply good
    -- Absorb the arbitrary (possibly negative) multiplier into g's scores.
    rw [show g.card h n X E (dg * dh) H a r b 0 =
          (g.dilate a).card h n X E (dg * dh) H 1 r b 0 by
      simp [Spin.card, Spin.dilate]]
    have la := lg.dilate a
    refine criterion la.toValid lh cg ch (la.peels n 0) hb zero_le_one hr le_rfl hh le_rfl ?_
    intro t w _ _ _
    exact Or.inl (fun _ => zero_mul _)
  · intro K _ _ A B g h M f b pg lh hb
    obtain ⟨dg, cg⟩ := pg.clear
    obtain ⟨dh, ch⟩ := lh.clear
    obtain ⟨c, hc, pp⟩ := pg.peels
    obtain ⟨Z, hz⟩ := pg.valid.bound
    have bc : 0 ≤ 2 * b := mul_nonneg (by norm_num) ((abs_nonneg _).trans
      (hb (Classical.arbitrary _) (Classical.arbitrary _)))
    have nn := add_nonneg (Budget.loss_nonneg Z hc) bc
    refine ⟨dg * dh, _, nn, ?_⟩
    intro n X _ _ E s J L hs hs' hj hl
    have hu := unit_pos M hs n
    have hU := U_pos M n
    have jp := zero_lt_one.trans_le hj
    have lp := (sq_pos_of_pos jp).trans_le hl
    have hf := pg.nonneg
    refine good (criterion pg.valid lh cg ch (pp n) hb (by positivity) hu.le hU.le
      (by positivity) (by positivity) ?_)
    intro t w hw zero fee
    exact Or.inr (Budget.upper hU hs hs' hj hl bc hf (hz _) hw zero fee)

end OAI.NumberTheory.BSD.RADCOM.Charge
