module

public import OAI.NumberTheory.ABC.Split.Displacement
import OAI.NumberTheory.ABC.Residual.HassePower
public import Mathlib.RingTheory.Congruence.Defs
import OAI.NumberTheory.ABC.Split.Factor

/-!
# Transferring bulk degree into ordinary variables

Given a representative for a Witt jet with the right divisibility,
we need one of much lower Witt degree for coefficient pairing.
The bounds here apply to the
residual after removing prescribed powers. We separate bulk powers
from monomials in this residual, and these powers together with
the prescribed powers are expressed in terms of the ordinary
variables and a displacement. Truncate in the displacement,
retaining agreement on product jets, and use divisibility of low
Taylor coefficients.

The strengthened congruence in `DisplacementAgreement` specializes to
agreement on rectangular product jets by `DisplacementAgreement.rect`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ABC.Split

open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {σ K : Type*} [Field K] {s : ℕ} [NeZero s]

/-- Agreement modulo high displacement powers. -/
def DisplacementAgreement (p L : ℕ) (Φ Φ' : Mixed σ s K) : Prop :=
  ∀ c : RingCon (Mixed σ s K), (∀ k : σ →₀ ℕ, L < k.degree → c (displacement p s k) 0) →
    c Φ Φ'

/-- A low-degree representative for `Φ` modulo high displacement powers,
with prescribed divisor. The bounds are for the complementary
factor `B`. -/
def DisplacementEncoded (p L : ℕ) (h : MvPolynomial σ K) (wd : ℝ) (td : ℕ) (Φ : Mixed σ s K) : Prop :=
  ∃ B : Mixed σ s K, WittDeg p wd B ∧ B.totalDegree ≤ td ∧
    DisplacementAgreement p L (ordinary h * B) Φ

variable {p : ℕ} {h : MvPolynomial σ K} {wd : ℝ} {L td : ℕ}
  {Φ Φ' : Mixed σ s K}

theorem DisplacementEncoded.of_matches_zero (hΦ : DisplacementAgreement p L Φ 0) :
    DisplacementEncoded p L h wd td Φ :=
  ⟨0, .zero, by simp, fun c hc => by rw [mul_zero]; exact c.symm (hΦ c hc)⟩

theorem DisplacementEncoded.zero : DisplacementEncoded p L h wd td (0 : Mixed σ s K) :=
  DisplacementEncoded.of_matches_zero fun c _ => c.refl _

theorem DisplacementEncoded.add (hΦ : DisplacementEncoded p L h wd td Φ)
    (hΦ' : DisplacementEncoded p L h wd td Φ') :
    DisplacementEncoded p L h wd td (Φ + Φ') := by
  obtain ⟨B, hw, ht, hz⟩ := hΦ
  obtain ⟨B', hw', ht', hz'⟩ := hΦ'
  refine ⟨B + B', hw.add hw', (totalDegree_add ..).trans (max_le ht ht'), fun c hc => ?_⟩
  rw [mul_add]
  exact c.add (hz c hc) (hz' c hc)

theorem DisplacementEncoded.sum {ι : Type*} {t : Finset ι} {a : ι → Mixed σ s K}
    (ha : ∀ i ∈ t, DisplacementEncoded p L h wd td (a i)) :
    DisplacementEncoded p L h wd td (∑ i ∈ t, a i) :=
  Finset.sum_induction _ _ (fun _ _ => DisplacementEncoded.add) DisplacementEncoded.zero ha

/-- One term after separating base powers. Expand jointly with
the prescribed powers, discarding high displacement powers and
removing the divisor from low-order coefficients. -/
theorem displacementEncoded_term {m : WP σ s K} {w : ℝ} {r : MvPolynomial σ K}
    (hm : Deg (wt p) w m)
    (hw : w + P p s * L ≤ wd)
    (hr : r.totalDegree ≤ td)
    (hdiv : ∀ k : σ →₀ ℕ, k.degree ≤ L → h ∣ hasse k (h * r)) :
    DisplacementEncoded p L h wd td (C (m * aeval (basePow p s) (h * r))) := by
  rw [map_mul, taylor, Finset.mul_sum]
  refine DisplacementEncoded.sum fun k hk => ?_
  rw [← mul_assoc]
  rcases le_or_gt k.degree L with hk' | hk'
  · obtain ⟨q, hq⟩ := hdiv k hk'
    rw [hq, map_mul, mul_left_comm, mul_assoc]
    refine ⟨_, ?_, ?_, fun c _ => c.refl _⟩
    · refine (((WittDeg.C hm).mul (.ordinary q)).mul (degree_displacement k)).mono ?_
      rw [add_zero]
      refine le_trans ?_ hw
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hk') P_nonneg)
    · refine (totalDegree_mul ..).trans ?_
      refine le_trans (add_le_add ?_ (totalDegree_disp _ k))
        ((totalDegree_hasse_quot hk hq).trans hr)
      exact (totalDegree_mul ..).trans (by simpa using totalDegree_ordinary (s := s) q)
  · refine DisplacementEncoded.of_matches_zero fun c hc => ?_
    refine c.trans (c.mul (c.refl _) (hc k hk')) ?_
    rw [mul_zero]; exact c.refl _

/-- A prescribed polynomial factor `h*a` on base powers,
times a residual with bounds for both degree and energy.
We encode this with factor `h`. -/
theorem displacementEncoded_residual [Fact p.Prime] [Fintype σ]
    {M E : ℝ} {a : MvPolynomial σ K} {R : WP σ s K}
    (hM : Deg (wt p) (M * P p s) R)
    (hE : Deg (energy p) E R)
    (ht : a.totalDegree + M ≤ (td : ℝ))
    (hw : E + Fintype.card σ * P p s + P p s * L ≤ wd)
    (hdiv : ∀ (q : MvPolynomial σ K) (k : σ →₀ ℕ), k.degree ≤ L →
      h ∣ hasse k (h * a * q)) :
    DisplacementEncoded p L h wd td (C (aeval (basePow p s) (h * a) * R)) := by
  rw [R.as_sum, Finset.mul_sum, map_sum]
  refine DisplacementEncoded.sum fun m hm => ?_
  have wn (i : σ × Fin s) : 0 ≤ wt p i := pow_nonneg (Nat.cast_nonneg _) _
  have we (i : σ) (j : Fin s) (hj : j ≠ 0) :
      wt p (i, j) ≤ energy p (i, j) := by
    have hj' : 1 ≤ j.val := Nat.pos_of_ne_zero fun h' => hj (Fin.ext h')
    exact le_mul_of_one_le_left (wn _) (by exact_mod_cast hj')
  obtain ⟨k, r, hr, hk, heq⟩ := factor_base (P := p ^ (s-1))
    (pow_pos (Fact.out : p.Prime).pos _) (wt p) (energy p) wn
    (by simp [wt]) (by simp [energy]) we m (coeff m R)
  rw [heq]
  change DisplacementEncoded _ _ _ _ _ (C (_ * (_ * aeval (basePow p s) _)))
  rw [mul_left_comm, ← map_mul, mul_assoc h]
  rw [Nat.cast_pow] at hr hk
  refine displacementEncoded_term (Deg.monomial ?_) hw ?_ ?_
  · exact hr.trans (add_le_add (hE m hm) le_rfl)
  · have hk' : (k.degree : ℝ) ≤ M := by
      refine (mul_le_mul_iff_left₀ (P_pos (p := p) (s := s))).mp ?_
      rw [mul_comm]
      exact hk.trans (hM m hm)
    have ht' : (a.totalDegree : ℝ) + k.degree ≤ td := (add_le_add le_rfl hk').trans ht
    exact (totalDegree_mul ..).trans
      ((add_le_add le_rfl (totalDegree_monomial_le ..)).trans (by exact_mod_cast ht'))
  · simpa only [← mul_assoc] using hdiv (monomial k 1)

/-- Specialization to products of powers. -/
theorem displacementEncoded_prod [Fact p.Prime] [Fintype σ] {τ : Type*} [Fintype τ]
    {g : τ → MvPolynomial σ K} {b n : τ → ℕ} {R : WP σ s K}
    {M E : ℝ}
    (hg : ∀ e, (g e).totalDegree ≤ n e)
    (hM : Deg (wt p) ((M - ∑ e, (b e : ℝ) * n e) * P p s) R)
    (hE : Deg (energy p) E R)
    (hw : E + Fintype.card σ * P p s + P p s * L ≤ wd) :
    let b' (e : τ) := b e - L
    let H : ℕ := ∑ e, b' e * n e
    DisplacementEncoded p L (∏ e, g e ^ b' e) wd ⌈M - H⌉₊
      (C ((∏ e, aeval (basePow p s) (g e) ^ b e) * R)) := by
  intro b' H
  let h := ∏ e, g e ^ b' e
  let a := ∏ e, g e ^ (b e - b' e)
  have hb (e : τ) : b' e ≤ b e := Nat.sub_le ..
  have ha : h * a = ∏ e, g e ^ b e := by
    unfold h a
    simp only [← Finset.prod_mul_distrib, ← pow_add, Nat.add_sub_cancel' (hb _)]
  have ht : H + a.totalDegree ≤ ∑ e, b e * n e := by
    refine le_trans (add_le_add le_rfl (totalDegree_finsetProd ..)) ?_
    unfold H
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e _ => ?_
    refine le_trans (add_le_add le_rfl
      ((totalDegree_pow ..).trans (Nat.mul_le_mul_left _ (hg e)))) ?_
    rw [← add_mul, Nat.add_sub_cancel' (hb e)]
  simp only [← map_pow, ← map_prod, ← ha]
  refine displacementEncoded_residual hM hE ?_ hw ?_
  · have ht' : (H : ℝ) + a.totalDegree ≤ ∑ e, (b e : ℝ) * n e := by exact_mod_cast ht
    refine le_trans ?_ (Nat.le_ceil _)
    linarith only [ht']
  · intro q k hk
    rw [ha]
    exact Residual.dvd_hasse_prod_pow_mul _ _ _ _ _ hk

/-- The congruence `Rect` bundled. -/
def rectCon [Fact p.Prime] (z : σ → W p s K) (d : ℝ) (J : ℕ) :
    RingCon (Mixed σ s K) where
  r := Rect z d J
  iseqv := ⟨Rect.refl, Rect.symm, Rect.trans⟩
  add' := Rect.add
  mul' := Rect.mul

/-- Specialize to product jets, with ordinary center determined by
Frobenius on the base slots at the Witt center. -/
theorem DisplacementAgreement.rect [Fact p.Prime] [CharP K p] {d : ℝ} {J : ℕ}
    (h : DisplacementAgreement p (2 * J) Φ Φ') (hd : d < P p s * (J + 1)) (z : σ → W p s K) :
    Rect z d J (ordShift (center z) Φ) (ordShift (center z) Φ') := by
  refine h ((rectCon z d J).comap (ordShift (center z))) fun k hk => ?_
  rw [RingCon.comap_rel, map_zero]
  exact rect_displacement z hd hk

end OAI.NumberTheory.ABC.Split
