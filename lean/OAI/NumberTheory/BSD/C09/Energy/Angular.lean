module

public import OAI.NumberTheory.BSD.C07.Collision.Cross
public import OAI.NumberTheory.BSD.C09.Wave.Moments
public import OAI.NumberTheory.BSD.C09.Energy.Rectangle
import OAI.NumberTheory.BSD.C12.QBasisMore
import OAI.NumberTheory.RankCircuits.Cash

noncomputable section
open MeasureTheory Filter Set Real
open OAI.NumberTheory.RankCircuits.EC (Geo)
open scoped Quaternion RealInnerProductSpace

namespace OAI.NumberTheory.BSD.C09.Energy

/-! ## The correlation sum -/

public structure Law (G : PhaseGroup) where
  S : Set Nat.Primes
  cofinite : S ∈ Filter.cofinite
  μ : Nat.Primes → Measure G
  prob : ∀ p, IsProbabilityMeasure (μ p)

variable {G : PhaseGroup}

/-- The prime-power expectation. -/
@[expose] public def term (L : Law G) (P Q : Profile G) (p : Nat.Primes) (j : ℕ) : ℝ :=
  ∫ g, P.corr Q ((Z.mk (logp p) g)^j) ∂(L.μ p)

/-- The collision sum on a finite set of primes. -/
@[expose] public def R (L : Law G) (s : Finset Nat.Primes) (P Q : Profile G) : ℝ :=
  ∑ p ∈ s, logp p * ∑ j ∈ ({1,2} : Finset ℕ), term L P Q p j

attribute [local instance] Law.prob

section
variable (L : Law G) (s : Finset Nat.Primes) (P P' Q Q' : Profile G) (p : Nat.Primes) (j : ℕ)

private theorem corr_add_left (z : Z G) :
    (P+P').corr Q z = P.corr Q z + P'.corr Q z := by
  unfold Profile.corr
  rw [← integral_add (P.integrable_corr Q z) (P'.integrable_corr Q z)]
  simp only [Profile.add_apply, mul_add, add_mul]

private theorem corr_add_right (z : Z G) :
    P.corr (Q+Q') z = P.corr Q z + P.corr Q' z := by
  unfold Profile.corr
  rw [← integral_add (P.integrable_corr Q z) (P.integrable_corr Q' z)]
  simp only [Profile.add_apply, mul_add]

private theorem int_corr :
    Integrable (fun g => P.corr Q ((Z.mk (logp p) g)^j)) (L.μ p) :=
  Continuous.integrable_of_hasCompactSupport
    ((P.continuous_corr Q).comp (by fun_prop)) (.of_compactSpace _)

private theorem term_add_left :
    term L (P+P') Q p j = term L P Q p j + term L P' Q p j := by
  simp only [term, corr_add_left]
  exact integral_add (int_corr ..) (int_corr ..)

private theorem term_add_right :
    term L P (Q+Q') p j = term L P Q p j + term L P Q' p j := by
  simp only [term, corr_add_right]
  exact integral_add (int_corr ..) (int_corr ..)

public theorem R_add_left :
    R L s (P+P') Q = R L s P Q + R L s P' Q := by
  simp only [R, term_add_left, Finset.sum_add_distrib, mul_add]

public theorem R_add_right :
    R L s P (Q+Q') = R L s P Q + R L s P Q' := by
  simp only [R, term_add_right, Finset.sum_add_distrib, mul_add]

public theorem R_congr_ae (hP : ⇑P =ᵐ[κ G] P') (hQ : ⇑Q =ᵐ[κ G] Q') :
    R L s P Q = R L s P' Q' := by
  have e (z : Z G) : P.corr Q z = P'.corr Q' z := by
    apply integral_congr_ae
    have h : ∀ᵐ x ∂κ G, Q (x*z) = Q' (x*z) :=
      hQ.comp_tendsto (measurePreserving_mul_right (κ G) z).quasiMeasurePreserving.tendsto_ae
    filter_upwards [hP,h] with x hx hh
    rw [hx,hh]
  simp only [R, term, e]

/-- Vanishing whenever Q not too far to the right of P. -/
public theorem R_early (h : ∀ x y, P x ≠ 0 → Q y ≠ 0 → y.t < x.t + log 2) :
    R L s P Q = 0 := by
  have e (z : Z G) (hz : log 2 ≤ z.t) : P.corr Q z = 0 := by
    have f (x : Z G) : x.freq * P x * Q (x*z) = 0 := by
      by_cases hp : P x = 0
      · simp [hp]
      by_cases hq : Q (x*z) = 0
      · simp [hq]
      exact ((h x (x*z) hp hq).not_ge (by simpa)).elim
    simp [Profile.corr, f]
  apply Finset.sum_eq_zero
  intro p _
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro j hj
  have ht (g : G) : log 2 ≤ ((Z.mk (logp p) g)^j).t := by
    rw [Z.t_pow, Z.t_mk]
    have hp : log 2 ≤ logp p :=
      Real.log_le_log (by norm_num) (by exact_mod_cast p.property.two_le)
    exact hp.trans (logp_le_ppTime p (by simp at hj; omega))
  simp only [term, e _ (ht _), integral_zero]

end

/-! ## Computation on single waves -/

open WaveSum

section
variable (hG : G.Standard)
include hG

set_option backward.isDefEq.respectTransparency false in
private theorem corr_single (q r : ℍ)
    {a b c d : ℝ} (hab : 1 < b-a) (hcd : 1 < d-c) (z : Z G) :
    ((single q a b).profile G).corr ((single r c d).profile G) z =
      meetLen a b c d z.t / ((b-a)*(d-c)) / z.rho *
        ((8*‖q‖)*(8*‖r‖) + 4*⟪q, r * star (z.g : ℍ)⟫) := by
  let S := Ioo (max a (c-z.t)) (min b (d-z.t))
  have hS (t) : t ∈ S ↔ t ∈ Ioo a b ∧ t + z.t ∈ Ioo c d := by
    unfold S; simp only [mem_Ioo]; grind
  let r' := r * star (z.g : ℍ)
  have hnorm : ‖r'‖ = ‖r‖ := by simp [r']
  let K := ((8*‖q‖)*(8*‖r‖) + 4*⟪q, r'⟫)
  have e (x : Z G) :
      x.freq * (single q a b).profile G x * (single r c d).profile G (x*z) =
      if x.t ∈ S then harm q x.g * harm r' x.g / ((b-a)*(d-c)) / z.rho else 0 := by
    rw [profile_single_apply _ hab, profile_single_apply _ hcd, Z.t_mul]
    split
    next ha =>
      split
      next hb =>
        have e' : harm r (x*z).g = harm r' x.g :=
          harm_mul_right _ _ (z.g : UQuat)
        rw [ite_eq_left ((hS _).mpr ⟨ha,hb⟩), e', Z.rho_mul, ← x.rho_sq]
        field_simp [x.rho_ne]
      next hb => rw [ite_eq_right (by rwa [hS, and_iff_right ha]), mul_zero]
    next ha => simp [hS, ha]
  have k : ∫ t, S.indicator (fun _ => K / ((b-a)*(d-c)) / z.rho) t =
      meetLen a b c d z.t / ((b-a)*(d-c)) / z.rho * K := by
    rw [integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul,
      Real.volume_real_Ioo]
    unfold meetLen
    ring
  rw [← k, Profile.corr, Z.integral_κ (Profile.integrable_corr ..)]
  simp only [e, Z.t_mk, Z.g_mk]
  congr 1
  funext t
  by_cases ht : t ∈ S
  · simp only [ite_eq_left ht, indicator_of_mem ht, integral_div,
      integral_harm_mul_harm hG, hnorm, K]
  · simp [ht]

/-- Label of basis right rotation. -/
@[expose] public def rot (i : Fin 4) : Z G :=
  Z.mk 0 ⟨qbU i, hG.qb_mem i⟩

private theorem tr_rot_single (q : ℍ) (a b : ℝ) (i : Fin 4) :
    ((single q a b).profile G).tr (rot hG i) =
      (single (q * qb i) a b).profile G := by
  rw [← profile_tr, tr_single]
  simp only [rot, Z.t_mk, add_zero, Z.mark, Z.rho_mk, Z.g_mk, zero_div, exp_zero, one_smul]
  rfl

omit hG in
private theorem inner_qb (q r h : ℍ) :
    ∑ i, ⟪q * qb i, r * qb i * star h⟫ = 4 * h.re * ⟪q, r⟫ := by
  simp_rw [qinner_mul_right q, mul_assoc r]
  rw [← inner_sum, ← Finset.mul_sum, qb_sum_conj', Quaternion.re_star,
    show (4:ℍ) * h.re = ((4*h.re : ℝ):ℍ) by exact (Quaternion.coe_mul _ _).symm, Quaternion.mul_coe_eq_smul]
  rw [real_inner_smul_right]

private theorem rot_corr (q r : ℍ) {a b c d : ℝ} (hab : 1 < b-a) (hcd : 1 < d-c) (z : Z G) :
    ∑ i, (((single q a b).profile G).tr (rot hG i)).corr
        (((single r c d).profile G).tr (rot hG i)) z =
      4 * (meetLen a b c d z.t / ((b-a)*(d-c)) / z.rho *
        ((8*‖q‖)*(8*‖r‖) + 2*⟪q,r⟫*(2*(z.g:ℍ).re))) := by
  simp only [tr_rot_single, corr_single hG _ _ hab hcd, norm_mul, qb.norm_eq_one, mul_one]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum, inner_qb]
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  ring

end

@[expose] public def Law.Trace (L : Law G) (E : Geo) : Prop :=
  ∀ p ∈ L.S, ∀ᵐ g : G ∂(L.μ p), 2 * √p.val * (g:ℍ).re = frobTrace E p

private theorem re_sq (u : UQuat) :
    2 * ((u:ℍ)^2).re = (2*(u:ℍ).re)^2 - 2 := by
  have e : ((u:ℍ)^2) + 1 = (2*(u:ℍ).re) • (u:ℍ) := by
    rw [← Quaternion.mul_coe_eq_smul, ← Quaternion.self_add_star', mul_add,
      ← u.inv_eq_star, mul_inv_cancel₀ u.coe_ne_zero, sq]
  have h := congrArg (fun x : ℍ => x.re) e
  rw [Quaternion.re_add, Quaternion.re_one, Quaternion.re_smul, smul_eq_mul] at h
  linear_combination 2*h

private theorem trace_pow {L : Law G} {E : Geo} (ht : L.Trace E)
    {p} (hp : p ∈ L.S) {j} (hj : j ∈ ({1,2}:Finset ℕ)) :
    ∀ᵐ g : G ∂(L.μ p), 2 * ((g:ℍ)^j).re = frobPower E p j := by
  have hn : √p.val ≠ 0 :=
    (Real.sqrt_pos.mpr (by exact_mod_cast p.property.pos)).ne'
  filter_upwards [ht p hp] with g hg
  have h : 2*(g:ℍ).re = frobTrace E p / √p.val := by
    rw [eq_div_iff hn, ← hg]; ring
  simp at hj
  rcases hj with rfl|rfl
  · rw [pow_one, h, frobPower]
  · rw [re_sq, h, frobPower, frobPower, frobPower]; ring

/-- Average correlation sum over simultaneous right rotations. -/
@[expose] public def Ravg (hG : G.Standard) (L : Law G) (s : Finset Nat.Primes)
    (P Q : WaveSum) : ℝ :=
  (∑ i, R L s ((P.profile G).tr (rot hG i)) ((Q.profile G).tr (rot hG i))) / 4

private def termAvg (hG : G.Standard) (L : Law G) (P Q : WaveSum) (p : Nat.Primes) (j : ℕ) :=
  logp p * (∑ i, term L ((P.profile G).tr (rot hG i)) ((Q.profile G).tr (rot hG i)) p j) / 4

private theorem Ravg_sum (hG : G.Standard) (L : Law G) (s : Finset Nat.Primes)
    (P Q : WaveSum) :
    Ravg hG L s P Q = ∑ p ∈ s, ∑ j ∈ ({1,2}:Finset ℕ), termAvg hG L P Q p j := by
  unfold Ravg termAvg R
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum, Finset.sum_div]

section
variable (hG : G.Standard) {E : Geo} {L : Law G} (ht : L.Trace E)
    (q r : ℍ) {a b c d : ℝ} (hab : 1 < b-a) (hcd : 1 < d-c)
include ht hab hcd

private theorem termAvg_single {p} (hp : p ∈ L.S) {j} (hj : j ∈ ({1,2}:Finset ℕ)) :
    termAvg hG L (single q a b) (single r c d) p j =
      ppWeight p j * meetLen a b c d (ppTime p j) *
        ((8*‖q‖)*(8*‖r‖) + 2*⟪q,r⟫*frobPower E p j) / ((b-a)*(d-c)) := by
  let P i := ((single q a b).profile G).tr (rot hG i)
  let Q i := ((single r c d).profile G).tr (rot hG i)
  let z (g : G) := (Z.mk (logp p) g)^j
  let K := 4 * (meetLen a b c d (ppTime p j) / ((b-a)*(d-c)) / exp (ppTime p j/2) *
        ((8*‖q‖)*(8*‖r‖) + 2*⟪q,r⟫*frobPower E p j))
  have int : (∫ g, ∑ i, (P i).corr (Q i) (z g) ∂(L.μ p)) =
      ∫ _g, K ∂(L.μ p) := by
    apply integral_congr_ae
    filter_upwards [trace_pow ht hp hj] with g hg
    have he : 2*((z g).g:ℍ).re = frobPower E p j := hg
    unfold P Q
    rw [rot_corr hG _ _ hab hcd, he, Z.rho, show (z g).t = ppTime p j by simp [z,ppTime]]
  rw [integral_const, probReal_univ, one_smul] at int
  unfold termAvg term
  rw [← integral_finsetSum _ (fun i _ => int_corr L (P i) (Q i) p j), int]
  unfold ppWeight K
  rw [neg_div, exp_neg]
  ring

private theorem pair_single {s : Finset Nat.Primes} (hs : ↑s ⊆ L.S) :
    Ravg hG L s (single q a b) (single r c d) + Ravg hG L s (single r c d) (single q a b) =
      ((8*‖q‖)*(8*‖r‖)*bill s (fun _ _ => 1) a b c d +
        2*⟪q,r⟫*bill s (frobPower E) a b c d) / ((b-a)*(d-c)) := by
  rw [Ravg_sum, Ravg_sum]
  simp only [bill, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun j hj => ?_
  rw [termAvg_single hG ht _ _ hab hcd (hs hp) hj,
    termAvg_single hG ht _ _ hcd hab (hs hp) hj, real_inner_comm q r]
  ring

end

section
variable (hG : G.Standard) (L : Law G) (s : Finset Nat.Primes)

public theorem Ravg_add_left (P P' Q : WaveSum) :
    Ravg hG L s (P + P') Q = Ravg hG L s P Q + Ravg hG L s P' Q := by
  simp [Ravg, R_add_left, Finset.sum_add_distrib, add_div]

public theorem Ravg_add_right (P Q Q' : WaveSum) :
    Ravg hG L s P (Q + Q') = Ravg hG L s P Q + Ravg hG L s P Q' := by
  simp [Ravg, R_add_right, Finset.sum_add_distrib, add_div]

private theorem Ravg_zero_left (Q : WaveSum) : Ravg hG L s 0 Q = 0 := by
  simpa using Ravg_add_left hG L s 0 0 Q

private theorem Ravg_zero_right (P : WaveSum) : Ravg hG L s P 0 = 0 := by
  simpa using Ravg_add_right hG L s P 0 0

end

/-! ## Bilinear estimate -/

/-- The lower bound to be proved. -/
@[expose] public def Pays (hG : G.Standard) (L : Law G) (s : Finset Nat.Primes)
    (A : ℕ) (K : ℝ) (P Q : WaveSum) : Prop :=
  P.mass * Q.comass + Q.mass * P.comass - 2 * A * ⟪P.q,Q.q⟫ - K * P.err * Q.err ≤
    Ravg hG L s P Q + Ravg hG L s Q P

private theorem pair_est {x y z e a K U V P : ℝ}
    (hx : 0 < x) (hy : 0 < y)
    (q r : ℍ)
    (he : |e + a*x*y| ≤ K * (√x * √y))
    (hz : |z - P| ≤ K * (√x * √y))
    (hU : U = 8*‖q‖) (hV : V = 8*‖r‖) :
    U*V*P/(x*y) - 2*a*⟪q,r⟫ - (2*K)*(U/√x)*(V/√y) ≤
      (U*V*z + 2*⟪q,r⟫*e)/(x*y) := by
  have h : |2*⟪q,r⟫| ≤ U * V := by
    rw [hU,hV,abs_mul]
    cash only [abs_real_inner_le_norm q r]
  have hUV := (abs_nonneg _).trans h
  have e' : -(2*⟪q,r⟫*(e+a*x*y)) ≤ U*V*(K*(√x*√y)) := by
    apply (neg_le_abs _).trans
    rw [abs_mul]
    exact mul_le_mul h he (abs_nonneg _) hUV
  have z' := mul_le_mul_of_nonneg_left (neg_le_abs (z-P) |>.trans hz) hUV
  have es : 2*K*(U/√x)*(V/√y) = 2*U*V*(K*(√x*√y))/(x*y) := by
    field_simp
    rw [sq_sqrt hx.le, sq_sqrt hy.le]
    ring
  rw [es]
  cash only [hx,hy,e',z']

section
variable {hG : G.Standard} {L : Law G} {s : Finset Nat.Primes} {A : ℕ} {K : ℝ}

private theorem Pays.add {P P' Q : WaveSum}
    (h : Pays hG L s A K P Q) (h' : Pays hG L s A K P' Q) :
    Pays hG L s A K (P+P') Q := by
  unfold Pays at *
  rw [Ravg_add_left, Ravg_add_right, mass_add, comass_add, q_add, inner_add_left, err_add]
  linear_combination h + h'

private theorem Pays.symm {P Q : WaveSum} (h : Pays hG L s A K P Q) :
    Pays hG L s A K Q P := by
  unfold Pays at *
  rw [real_inner_comm]
  linear_combination h

private theorem Pays.zero (Q : WaveSum) : Pays hG L s A K 0 Q := by
  simp [Pays, Ravg_zero_left, Ravg_zero_right]

end

private theorem eventual_pays (hG : G.Standard) {E : Geo} {L : Law G}
    (ht : L.Trace E) {A : ℕ} {K : ℝ} {l : Filter (Finset Nat.Primes)}
    (hs : ∀ᶠ s in l, ↑s ⊆ L.S) (est : Estimates E A l K)
    (P Q : WaveSum) : ∀ᶠ s in l, Pays hG L s A (2*K) P Q := by
  induction P with
  | zero => exact .of_forall fun _ => .zero _
  | add _ _ ha hb => filter_upwards [ha,hb] with s h h' using h.add h'
  | single q a b hab _ =>
    induction Q with
    | zero => exact .of_forall fun _ => .symm (.zero _)
    | add _ _ ha hb => filter_upwards [ha,hb] with s h h' using (h.symm.add h'.symm).symm
    | single r c d hcd _ =>
      filter_upwards [hs, est hab.le hcd.le] with s hs h
      have em : (single q a b).mass * (single r c d).comass +
          (single r c d).mass * (single q a b).comass =
          (8*‖q‖)*(8*‖r‖)*pole a b c d / ((b-a)*(d-c)) := by
        rw [mass_single _ hab, comass_single _ hab, mass_single _ hcd, comass_single _ hcd]
        unfold pole
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring
      unfold Pays
      rw [em, q_single _ hab, q_single _ hcd, err_single _ hab, err_single _ hcd,
        pair_single hG ht _ _ hab hcd hs]
      exact pair_est (zero_lt_one.trans hab) (zero_lt_one.trans hcd) q r h.1 h.2 rfl rfl

/-- With a uniform constant, there is a finite set paying for the two
bilinear estimates needed when adding Q after P. -/
public theorem pay (hG : G.Standard) {E : Geo} {A : ℕ} (ha : AnalyticInput E A)
    {L : Law G} (ht : L.Trace E) :
    ∃ K, 0 ≤ K ∧ ∀ P Q : WaveSum, ∃ s : Finset Nat.Primes,
      ↑s ⊆ L.S ∧ Pays hG L s A K P Q ∧ Pays hG L s A K Q Q := by
  obtain ⟨l,K,hne,hK,hs,est⟩ := rectangle_estimates ha L.cofinite
  refine ⟨2*K, by positivity, fun P Q =>
    (hs.and ((eventual_pays hG ht hs est P Q).and (eventual_pays hG ht hs est Q Q))).exists⟩

end OAI.NumberTheory.BSD.C09.Energy
