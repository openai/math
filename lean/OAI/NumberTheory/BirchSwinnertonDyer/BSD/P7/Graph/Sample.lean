module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Graph.Allocation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Graph.Build
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Kick
import Mathlib.NumberTheory.Chebyshev


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Graph

open P2 Real

open NumberField Arch Filter

lemma logs {x : ℝ} (hx : 0 ≤ x) :
    ∑ q ∈ primes x, log (size q) ≤ log 4 * x := by
  refine le_trans (le_of_eq ?_) (Chebyshev.theta_le_log4_mul_x hx)
  unfold Chebyshev.theta
  refine Finset.sum_bij (fun q _ => q.1) ?_ ?_ ?_ ?_
  · exact fun q h => Finset.mem_filter.mpr ⟨Finset.mem_preimage.mp h,q.2⟩
  · exact fun _ _ _ _ => Subtype.ext
  · exact fun q h => ⟨⟨q,(Finset.mem_filter.mp h).2⟩,
      Finset.mem_preimage.mpr (Finset.mem_filter.mp h).1,rfl⟩
  · exact fun _ _ => rfl

variable {p : Plan} {c C : ℝ} {n : ℕ}
variable {pal : Palette p n c} (P : Layout pal C)

namespace Layout

/-! ## Sampling -/

variable (ψ : Fin p.u → ℝ → ℂ)

def sample (i) (z : P.Zf) := ψ i ((P.fside.cell (0,z)).mid - log (p.X n))

def coeff (i z) := (P.fside.ρ (0,z))⁻¹ • P.sample ψ i z

def target (i y) (q : Nat.Primes) :=
  ψ i ((P.s.cell y).mid + log (size q) - log (p.X n))

def project (i y q) :=
  ∑ z, P.gf.k q y (0,z) • P.sample ψ i z

variable (ι : p.E →+* ℂ)

/-- Response from sink coefficients before normalization. -/
def output (i y) :=
  ∑ z, P.gf.flow pal.bad y (0,z) • (ι (P.signal (P.time z) y) * P.coeff ψ i z)

def attempt (i y) :=
  primeTest (fun q => ι (pal.val q)) (p.X n)
    (fun r => ψ i (r - log (1 + P.coord y / p.R n)))

lemma output_eq (i y) :
    P.output ψ ι i y =
      ∑ q ∈ primes (C*p.X n), weight q • (ι (pal.val q) * P.project ψ i y q) := by
  unfold output Geom.flow Geom.step
  simp only [Finset.mul_sum, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl ?_).trans (Finset.sum_subset Finset.sdiff_subset ?_)
  · intro q hq
    rw [project, Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    rcases (P.gf.k_nonneg q y (0,z)).eq_or_lt with hk|hk
    · simp [← hk]
    rw [P.signal_eq ⟨(Finset.mem_sdiff.mp hq).2,hk⟩, coeff, mul_comm (P.fside.ρ _),
      mul_smul, mul_smul, mul_smul_comm, smul_inv_smul₀ (P.fside.pos _).ne', mul_smul_comm]
  · intro q hq hn
    have hb : q ∈ pal.bad := by simpa [hq] using hn
    rw [pal.zero q hb]
    simp

variable {ψ} (f : Fits ψ P)
include f

lemma coeff_le (i z) : ‖P.coeff ψ i z‖ ≤ C := by
  rw [coeff, norm_smul, norm_inv, Real.norm_of_nonneg (P.fside.pos _).le,
    inv_mul_le_iff₀ (P.fside.pos _)]
  exact f.thick _ _

variable (h : TestBounds c (p.R n) ψ)
include h

lemma reaches {i y q} (hn : P.target ψ i y q ≠ 0) (g : pal.F.G) :
    ∃ z, (P.fside.cell (0,z)).g = g ∧
      (P.s.cell y).Hit (P.fside.cell (0,z)) (log (size q)) := by
  obtain ⟨z,he,hz⟩ := f.covers g ((P.s.cell y).mid + log (size q))
    (abs_le.mpr (h.support i hn))
  exact ⟨z,he,P.gf.align _ _ _ ⟨_, (P.s.cell y).mid_box, hz⟩⟩

lemma attempt_eq (i y) :
    P.attempt ψ ι i y =
      ∑ q ∈ primes (C*p.X n), weight q • (ι (pal.val q) * P.target ψ i y q) := by
  calc
    _ = ∑ᶠ q : Nat.Primes, weight q • (ι (pal.val q) * P.target ψ i y q) := by
      refine finsum_congr (fun q => ?_)
      dsimp only
      rw [P.coord_eq, log_exp, log_div (size_pos q).ne' (p.X_pos n).ne', target,
        sub_neg_eq_add, add_comm, add_sub_assoc, mul_assoc, Complex.real_smul]
      rfl
    _ = _ := finsum_eq_sum_of_support_subset _ (by
      intro q hn
      have ht : P.target ψ i y q ≠ 0 := fun e => hn (by simp only [e,mul_zero,smul_zero])
      obtain ⟨_,_,hz⟩ := P.reaches f h ht 1
      exact mem_primes.mpr (P.gf.hit_bounds hz).2)

lemma difference (i y q) :
    P.project ψ i y q - P.target ψ i y q =
      ∑ z, P.gf.k q y (0,z) • (P.sample ψ i z - P.target ψ i y q) := by
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
  by_cases hn : P.target ψ i y q = 0
  · rw [hn, smul_zero]; rfl
  · rw [(P.gf.k_sum q y 0).2 (P.reaches f h hn), one_smul]; rfl

variable (hc : 0 ≤ c)
include hc

lemma lip {y q z} (hk : 0 < P.gf.k q y (0,z)) (i) :
    ‖P.sample ψ i z - P.target ψ i y q‖ ≤
      c * (√(p.R n) * p.R n) * (1/(p.X n)^p.K) := by
  rw [sample, target, ← dist_eq_norm]
  have := p.R_pos n
  refine (h.lip i _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [dist_sub_right, Real.dist_eq]
  let t := P.fside.cell (0,z)
  exact (t.abs_sub_le t.mid_box (t.sub (P.gf.hit_of_pos hk _ (P.s.cell y).mid_box))).trans
    (f.mesh z)

lemma weighted_error (i y q) :
    weight q * ‖P.project ψ i y q - P.target ψ i y q‖ ≤
      (log (size q) * (C/p.X n)) *
        (c * (√(p.R n) * p.R n) * (1/(p.X n)^p.K)) := by
  rw [P.difference f h]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le ..) (weight_pos q).le).trans ?_
  have hl := log_pos (one_lt_size q)
  have := p.X_pos n
  have := p.R_pos n
  have := P.gf.band.c0
  refine le_trans ?_ (mul_le_of_le_one_left (by positivity) (P.gf.k_sum q y 0).1)
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum (fun z _ => ?_)
  rw [norm_smul, Real.norm_of_nonneg (P.gf.k_nonneg ..), mul_left_comm]
  rcases (P.gf.k_nonneg q y (0,z)).eq_or_lt with hk|hk
  · rw [← hk, zero_mul, zero_mul]
  have hw : weight q ≤ log (size q) * (C/p.X n) := by
    rw [weight, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ hl.le
    rw [← inv_div]
    exact inv_anti₀ (by positivity) (P.gf.hit_bounds (P.gf.hit_of_pos hk)).1
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul hw (P.lip f h hc hk i) (norm_nonneg _) (by positivity)) hk.le

def err (p : Plan) (n : ℕ) (c C : ℝ) :=
  log 4 * (C*p.X n) *
    ((C/p.X n) * (c * (C*p.X n) ^ p.α p.star) *
      (c * (√(p.X n) * p.X n) * (1/(p.X n)^p.K)))

lemma output_error (hι : InfinitePlace.mk ι = p.star) (i y) :
    ‖P.output ψ ι i y - P.attempt ψ ι i y‖ ≤ err p n c C := by
  have := p.X_pos n
  have := p.R_pos n
  have := P.gf.band.c0
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (logs (by positivity)) (by positivity))
  rw [P.output_eq, P.attempt_eq ι f h, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine norm_sum_le_of_le _ (fun q hq => ?_)
  have hv : ‖ι (pal.val q)‖ ≤ c * (C*p.X n)^p.α p.star := by
    change InfinitePlace.mk ι (pal.val q) ≤ _
    rw [hι]
    exact (pal.bound q p.star).trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow (size_pos q).le (mem_primes.mp hq) (p.α_nonneg _)) hc)
  rw [← smul_sub, ← mul_sub, norm_smul, norm_mul, Real.norm_of_nonneg (weight_pos q).le,
    mul_left_comm]
  refine (mul_le_mul hv (P.weighted_error f h hc i y q)
    (mul_nonneg (weight_pos q).le (norm_nonneg _)) (by positivity)).trans ?_
  rw [mul_left_comm]
  simp only [mul_assoc]
  have := log_pos (one_lt_size q)
  have := r_le_x P.gn.band
  gcongr

end Layout

/-! ## Lifting the polynomial matrix -/

section

variable (φ : PlaceField p.star →ₐ[ℝ] ℂ)
variable (hφ : ∀ x, ‖φ x‖ = ‖x‖)
variable (A D : Matrix (Fin p.u) (Fin p.u) ℂ)
include hφ

private lemma lift_matrix (hC : 1 ≤ C)
    (ha : ∀ i j, ‖A i j‖ ≤ C) (h : ∀ i j, A i j ∈ Set.range φ) :
    ∃ M : Matrix (Fin p.u) (Fin p.u) (Arch p.E),
      (∀ i j, φ (M i j p.star) = A i j) ∧
      (∀ k, k ≠ p.star → ∀ i j, M i j k = if i = j then 1 else 0) ∧
      (∀ i j, ‖M i j‖ ≤ C) := by
  classical
  choose a he using h
  let M := Matrix.of fun i j =>
    Function.update (fun k => if i = j then (1 : PlaceField k) else 0) p.star (a i j)
  have hon (i j) : φ (M i j p.star) = A i j := by simp [M,he]
  have hoff (k) (hk : k ≠ p.star) (i j) : M i j k = if i = j then 1 else 0 := by simp [M,hk]
  refine ⟨M,hon,hoff,fun i j => (pi_norm_le_iff_of_nonneg (zero_le_one.trans hC)).mpr fun k => ?_⟩
  by_cases hk : k = p.star
  · subst k
    rw [← hφ, hon]
    exact ha ..
  rw [hoff k hk]
  split
  · rwa [norm_one]
  rw [norm_zero]
  exact zero_le_one.trans hC

private lemma lift_jet (hC : 1 ≤ C) (hinv : D * A = 1)
    (ha : ∀ i j, ‖A i j‖ ≤ C) (hd : ∀ i j, ‖D i j‖ ≤ C)
    (h : ∀ i j, A i j ∈ Set.range φ) (h' : ∀ i j, D i j ∈ Set.range φ) :
    ∃ m : Jet p C, ∀ (t : ℝ) i, φ (m.eval t i p.star) = ∑ j, A i j * (t : ℂ)^j.val := by
  obtain ⟨M,hM,hM',hm⟩ := lift_matrix φ hφ A hC ha h
  obtain ⟨N,hN,hN',hn⟩ := lift_matrix φ hφ D hC hd h'
  have hone (i j : Fin p.u) (k) :
      (1 : Matrix _ _ (Arch p.E)) i j k = if i=j then 1 else 0 := by
    rw [Matrix.one_apply]
    split <;> rfl
  have hmul : N * M = 1 := by
    ext i j k
    simp only [Matrix.mul_apply, Finset.sum_apply, Pi.mul_apply, hone]
    by_cases hk : k = p.star
    · subst k
      apply (show Function.Injective φ from φ.injective)
      simp only [map_sum, map_mul, hN, hM, apply_ite φ, map_one, map_zero]
      rw [← Matrix.mul_apply, hinv, Matrix.one_apply]
    · simp [hM' k hk, hN' k hk]
  refine ⟨⟨M,N,hmul,hm,hn⟩, fun t i => ?_⟩
  simp only [Jet.eval, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.mul_apply,
    map_sum, map_mul, hM]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  change A i j * φ (algebraMap ℝ (PlaceField p.star) (t^j.val)) = _
  rw [φ.commutes, map_pow]
  rfl

end

/-! ## Applying the allocation bound -/

variable {w s : Fin p.u → ℝ}

structure Strong (p : Plan) (n : ℕ) (c C : ℝ) (w s : Fin p.u → ℝ) : Prop where
  active : ∀ i, 0 < p.e n i → 0 < w i
  error : ∀ i, 0 < p.e n i →
    (p.X n)^(-s i) * Layout.err p n c C + c * p.X n ^ (-(2:ℝ)) ≤
      C / ((p.q : ℝ)^p.b n)^2
  speed : ∀ i, 0 < p.e n i →
    overhead p C * p.X n ^ p.α p.star * p.fee n i * ((p.X n)^(-s i) * C) ≤ p.vel n

lemma Strong.eventually (hc : 1 ≤ c) (hC : 1+c ≤ C)
    (strong : ∀ i, 0 < w i → p.α p.star - 1/2 + p.a/2 + w i < s i)
    (alloc : ∀ n i, 0 < p.e n i → 0 < w i ∧ p.fee n i ≤ p.X n ^ w i) :
    ∀ᶠ n in atTop, Strong p n c C w s := by
  have hC0 : 0 < C := by linarith only [hc,hC]
  have h : ∀ᶠ n in atTop, ∀ i, 0 < w i →
      (p.X n)^(-s i) * Layout.err p n c C ≤ p.X n ^ (-(2:ℝ)) := by
    refine eventually_all.mpr (fun i => eventually_imp_distrib_left.mpr (fun hi => ?_))
    have : 0 < log 4 := log_pos (by norm_num)
    unfold Layout.err
    monomial_speed p.scale [p.K_bound p.star,p.α_nonneg p.star,strong i hi,p.a_pos,hi]
  obtain ⟨d,hd,hr⟩ := p.R_bound
  have ho := overhead_pos p hC0
  have h' : ∀ᶠ n in atTop, ∀ i, 0 < w i →
      overhead p C * p.X n ^ p.α p.star * p.X n ^ w i * ((p.X n)^(-s i) * C) ≤
        √(p.X n / (d * p.X n ^ p.a)) / p.B n ^ 4 := by
    refine eventually_all.mpr (fun i => eventually_imp_distrib_left.mpr (fun hi => ?_))
    monomial_speed p.scale [strong i hi]
  filter_upwards [h,h'] with n h h'
  have hx := p.X_pos n
  refine ⟨fun i hi => (alloc n i hi).1, ?_, ?_⟩
  · intro i hi
    refine (add_le_add (h i (alloc n i hi).1) le_rfl).trans ?_
    rw [rpow_neg hx.le, rpow_two, ← one_add_mul, ← div_eq_mul_inv]
    have := zero_lt_one.trans p.one_lt_real
    gcongr
    exact p.pow_b_le n
  · intro i hi
    obtain ⟨hi,he⟩ := alloc n i hi
    have := p.R_pos n
    have := p.B_pos n
    refine le_trans ?_ ((h' i hi).trans ?_)
    · gcongr
    · unfold Plan.vel
      rw [show p.B n ^ 4 = p.B n * p.B n ^ 3 by ring]
      have := p.score_pos n
      gcongr
      · exact hr n
      · exact p.score_le n

variable {ψ : Fin p.u → ℝ → ℂ} {ι : p.E →+* ℂ}
variable {A D : Matrix (Fin p.u) (Fin p.u) ℂ}
variable (t : TestData p.star.IsReal w s (p.X n) (p.R n) c
  (primeTest (fun q => ι (pal.val q)) (p.X n)) A D ψ)

include t in
private lemma test_bounds : TestBounds c (p.R n) ψ :=
  ⟨t.support,t.sup,t.integral,t.lip⟩

include t in
lemma Layout.payment (f : Fits ψ P)
    (hι : InfinitePlace.mk ι = p.star)
    (hc : 1 ≤ c) (hC : c ≤ C) (h : Strong p n c C w s) :
    ∃ d : Responses P, d.Affordable := by
  obtain ⟨φ,hφ,hφ',hr⟩ := arch_lift _ _ hι
  obtain ⟨m,hm⟩ := lift_jet φ hφ' A D (hc.trans hC) t.inv
    (fun i j => (t.norm_P i j).trans hC)
    (fun i j => (t.norm_Q i j).trans hC)
    (fun i j => (hr _).mpr (fun h => t.real_P h i j))
    (fun i j => (hr _).mpr (fun h => t.real_Q h i j))
  let r i := p.X n ^ (-s i)
  have rp i : 0 < r i := rpow_pos_of_pos (p.X_pos n) _
  have hent i z : r i • P.coeff ψ i z ∈ Set.range φ := by
    refine (hr _).mpr (fun h => ?_)
    simp [Layout.coeff, Layout.sample, t.real_ψ h]
  choose a ha using hent
  refine ⟨⟨m,a,?_⟩,?_⟩
  · intro i hi y
    rw [← hφ', map_sub, hm, map_sum]
    have hout :
        (∑ z, φ (P.gf.flow pal.bad y (0,z) •
          (embed (P.signal (P.time z) y) p.star * a i z))) =
        r i • P.output ψ ι i y := by
      rw [Layout.output, Finset.smul_sum]
      refine Finset.sum_congr rfl (fun z _ => ?_)
      rw [show ∀ (r : ℝ) x, φ (r • x) = r • φ x from map_smul φ.toLinearMap,
        map_mul, hφ, ha, mul_smul_comm, smul_comm]
    rw [hout]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (r i • P.attempt ψ ι i y) _).trans
      (le_trans (add_le_add ?_ (t.response i (h.active i hi) _ (P.coord_le y))) (h.error i hi))
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (rp i).le]
    exact mul_le_mul_of_nonneg_left
      (P.output_error ι f (test_bounds t) (zero_le_one.trans hc) hι _ _) (rp i).le
  · intro i hi z
    have hx := p.X_pos n
    have ho := overhead_pos p P.gf.band.c0
    have := p.fee_ge n i
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) (h.speed i hi)
    change ‖a i z‖ ≤ _
    rw [← hφ', ha, norm_smul, Real.norm_of_nonneg (rp i).le]
    exact mul_le_mul_of_nonneg_left (P.coeff_le f _ _) (rp i).le

theorem bound (hι : InfinitePlace.mk ι = p.star) (hc : 1 ≤ c)
    (strong : ∀ i, 0 < w i → p.α p.star - 1/2 + p.a/2 + w i < s i)
    (alloc : ∀ n i, 0 < p.e n i → 0 < w i ∧ p.fee n i ≤ p.X n ^ w i) :
    ∀ᶠ n in atTop, ∀ pal : Palette p n c,
      ¬ Kicks p.star.IsReal w s (p.X n) (p.R n) c
          (primeTest (fun q => ι (pal.val q)) (p.X n)) := by
  obtain ⟨C,hC,h⟩ := layouts p hc (max 8 (1+c))
  rw [max_le_iff] at hC
  have hc' : c ≤ C := by linarith only [hC.2]
  filter_upwards [h, Strong.eventually hc hC.2 strong alloc, allocation p hc' hC.1]
    with n hl hs ha
  rintro pal ⟨_,_,_,t⟩
  obtain ⟨P,f⟩ := hl pal _ (test_bounds t)
  obtain ⟨d,hd⟩ := P.payment t f hι hc hc' hs
  obtain ⟨i,hi,z,hz⟩ := ha pal P d
  exact hz.not_ge (hd i hi z)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Graph
