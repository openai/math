module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Carleman.Game.Game
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Carleman.Trial

/-!
# Decoding one sample by the box program

Use sparse-error annihilation to locate the level, then solve.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Carleman

open Finset Game

section
open Polynomial

/-- Coefficient 1-norm. -/
private def massP (P : ℂ[X]) : ℝ :=
  ∑ i ∈ P.support, ‖P.coeff i‖

variable {P : ℂ[X]} {H : ℕ}

private theorem coeff_le (P : ℂ[X]) (i : ℕ) : ‖P.coeff i‖ ≤ massP P := by
  by_cases h : P.coeff i = 0
  · simpa [massP, h] using (sum_nonneg (s := P.support) fun i _ => norm_nonneg (P.coeff i))
  exact single_le_sum (fun i _ => norm_nonneg (P.coeff i)) (mem_support_iff.mpr h)

private theorem mass_range {n : ℕ} (h : P.natDegree < n) :
    massP P = ∑ i ∈ range n, ‖P.coeff i‖ := by
  apply sum_subset
  · exact fun i hi => mem_range.mpr ((le_natDegree_of_mem_supp i hi).trans_lt h)
  · simp

private theorem mass_C (c : ℂ) (P : ℂ[X]) : massP (C c * P) = ‖c‖ * massP P := by
  have h := P.natDegree.lt_succ_self
  rw [mass_range ((natDegree_C_mul_le c P).trans_lt h), mass_range h]
  simp only [coeff_C_mul, norm_mul, ← mul_sum]

private theorem eval_lip {z w : ℂ} (hd : P.natDegree ≤ H) (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    ‖P.eval z - P.eval w‖ ≤ massP P * (H:ℝ) * ‖z-w‖ := by
  rw [eval_eq_sum, eval_eq_sum, Polynomial.sum, Polynomial.sum,
    ← sum_sub_distrib, massP, sum_mul, sum_mul]
  refine norm_sum_le_of_le _ (fun i hi => ?_)
  rw [← mul_sub, ← geom_sum₂_mul, norm_mul, norm_mul, ← mul_assoc]
  gcongr
  refine (norm_sum_le_of_le _ (n := fun _ => 1) (fun j _ => ?_)).trans ?_
  · rw [norm_mul, norm_pow, norm_pow]
    exact _root_.le_trans (_root_.mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _) hz))
      (pow_le_one₀ (norm_nonneg _) hw)
  · simpa using (le_natDegree_of_mem_supp i hi).trans hd

section kill
open scoped ComplexOrder ComplexConjugate

private def Mix (P : ℂ[X]) : Prop :=
  (∀ i, 0 ≤ P.coeff i) ∧ P.eval 1 = 1

private theorem Mix.mass (h : Mix P) : massP P = 1 := by
  have e := h.2
  rw [eval_eq_sum, Polynomial.sum] at e
  apply Complex.ofReal_injective
  rw [massP, Complex.ofReal_sum, Complex.ofReal_one]
  refine Eq.trans (sum_congr rfl (fun i hi => ?_)) e
  obtain ⟨hr,hi'⟩ := Complex.nonneg_iff.mp (h.1 i)
  have r : ((P.coeff i).re : ℂ) = P.coeff i := Complex.ext rfl hi'
  rw [← r, Complex.norm_of_nonneg hr, one_pow, mul_one]

private theorem Mix.mul {S : ℂ[X]} (h : Mix P) (g : Mix S) : Mix (P*S) :=
  ⟨fun i => by rw [coeff_mul]; exact sum_nonneg fun _ _ => mul_nonneg (h.1 _) (g.1 _),
    by rw [eval_mul, h.2, g.2, mul_one]⟩

private theorem single_factor {a : ℂ} (ha : a.re ≤ 0) :
    ∃ P : ℂ[X], P.natDegree ≤ 2 ∧ Mix P ∧ P.eval a = 0 := by
  let b := -(2*a.re)
  let c := Complex.normSq a
  have hb : 0 ≤ b := neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (by norm_num) ha)
  have hc : 0 ≤ c := Complex.normSq_nonneg _
  have h : 0 < 1 + b + c := by positivity
  let p : ℂ[X] := X^2 + C (b:ℂ) * X + C (c:ℂ)
  refine ⟨C (((1+b+c)⁻¹:ℝ):ℂ) * p,
    (natDegree_C_mul_le _ p).trans ?_, ⟨fun i => ?_, ?_⟩, ?_⟩
  · exact natDegree_add_le_of_degree_le
      (natDegree_add_le_of_degree_le (by simp)
        ((natDegree_C_mul_le _ _).trans (by simp))) (by simp)
  · unfold p
    rw [coeff_C_mul, coeff_add, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    exact mul_nonneg (by positivity) (add_nonneg
      (add_nonneg (by split <;> norm_num) (mul_nonneg (by positivity) (by split <;> norm_num)))
      (by split <;> positivity))
  · simp only [p, eval_mul, eval_add, eval_C, eval_pow, eval_X, one_pow, mul_one]
    exact_mod_cast inv_mul_cancel₀ h.ne'
  · simp only [p, eval_mul, eval_add, eval_C, eval_pow, eval_X]
    rw [show (b : ℂ) = -(a + conj a) by rw [Complex.add_conj, ← Complex.ofReal_neg],
        show (c : ℂ) = a * conj a from (Complex.mul_conj a).symm]
    ring

private theorem away (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1/16) :
    Real.exp (-2.5*x) ≤ 1-2*x := by
  rw [neg_mul, Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  nlinarith [Real.add_one_le_exp (2.5*x)]

private theorem mix_kill {s : ℂ} (hs : ‖s‖ ≤ 1) (hs' : ‖s-1‖ ≤ 1/16)
    (K : Finset ℂ) (hl : ∀ a ∈ K, a.re ≤ 0) :
    ∃ P : ℂ[X], P.natDegree ≤ 2*K.card ∧ Mix P ∧
      (∀ a ∈ K, P.eval a = 0) ∧ Real.exp (-2.5*‖s-1‖*K.card) ≤ ‖P.eval s‖ := by
  induction K using Finset.induction with
  | empty => exact ⟨1, by simp, ⟨fun i => by rw [coeff_one]; split <;> norm_num,
      by simp⟩, by simp⟩
  | @insert a K ha ih =>
    rw [forall_mem_insert] at hl
    obtain ⟨P,dp,hp,u,h⟩ := ih hl.2
    obtain ⟨R,dr,hr,v⟩ := single_factor hl.1
    rw [card_insert_of_notMem ha]
    refine ⟨P*R, natDegree_mul_le.trans (by omega), hp.mul hr, ?_, ?_⟩
    · rw [forall_mem_insert]
      exact ⟨by rw [eval_mul, v, mul_zero], fun b hb => by rw [eval_mul, u b hb, zero_mul]⟩
    · rw [eval_mul, norm_mul, Nat.cast_add, Nat.cast_one, mul_add, mul_one, Real.exp_add]
      refine mul_le_mul h ((away _ (norm_nonneg _) hs').trans ?_) (Real.exp_pos _).le (norm_nonneg _)
      have l := eval_lip dr hs (w := 1) (by simp)
      rw [hr.mass, hr.2, one_mul] at l
      norm_num only [Nat.cast_ofNat] at l
      have h' := norm_le_norm_sub_add (1:ℂ) (R.eval s)
      rw [norm_one, norm_sub_rev] at h'
      linarith only [h',l]

private theorem kill (hH : 0 < (H:ℝ)) {s : ℂ} (hs : ‖s‖ ≤ 1) (hs' : ‖s-1‖ ≤ 1/16)
    (hslog : ‖s-1‖ * H ≤ 40000 * Real.log H)
    (K : Finset ℂ) (hk : K.card ≤ slots H) (hl : ∀ a ∈ K, a.re ≤ 0) :
    ∃ P : ℂ[X], P.natDegree ≤ 2*K.card ∧ massP P ≤ H ∧
      (∀ a ∈ K, P.eval a = 0) ∧ P.eval s = 1 := by
  obtain ⟨P,d,hp,u,h⟩ := mix_kill hs hs' K hl
  have hs0 := (Real.exp_pos _).trans_le h
  refine ⟨C (P.eval s)⁻¹ * P, (natDegree_C_mul_le _ _).trans d, ?_,
    fun a ha => by rw [eval_mul, u a ha, mul_zero],
    by rw [eval_mul, eval_C, inv_mul_cancel₀ (norm_pos_iff.mp hs0)]⟩
  rw [mass_C, hp.mass, mul_one, norm_inv]
  apply ((inv_le_inv₀ hs0 (Real.exp_pos _)).mpr h).trans
  rw [← Real.exp_neg, ← Real.le_log_iff_exp_le hH]
  have hcard : (K.card:ℝ) * 100000 ≤ H := by
    unfold slots at hk
    exact_mod_cast (show K.card * 100000 ≤ H by omega)
  linarith only [mul_le_mul_of_nonneg_left hcard (norm_nonneg (s-1)), hslog]

end kill

def shape (n : ℕ) (s : ℂ) (x : Action) (a : ℂ) :=
  1 + ∑ i ∈ range n, x i * (a^(i+1) - s^(i+1))

private lemma shape_eq {n : ℕ} (hd : P.natDegree ≤ n) {s : ℂ} (h : P.eval s = 1)
    (a : ℂ) :
    shape n s (fun i => P.coeff (i+1)) a = P.eval a := by
  have d := Nat.lt_succ_of_le hd
  rw [shape, ← h, eval_eq_sum_range' d, eval_eq_sum_range' d,
    sum_range_succ', sum_range_succ']
  simp_rw [mul_sub, sum_sub_distrib, pow_zero]
  ring

end

def aimAt (H N : ℕ) (v : ℂ → ℂ) (z : ℂ) :=
  glass H N (v z)

def mask (H N n : ℕ) (s : ℂ) (x : Action) (ζ : ℂ) :=
  shape n s x (glass H N ζ)

def blade (H N n : ℕ) (s : ℂ) (i : ℕ) (ζ : ℂ) : ℂ :=
  if i = n then 1 else glass H N ζ ^ (i+1) - s^(i+1)

lemma mask_sum (H N n : ℕ) (s : ℂ) (x : Action) :
    mask H N n s x =
      ∑ i ∈ range (n+1), vec n x i • blade H N n s i := by
  funext ζ
  rw [mask, shape, sum_range_succ, Pi.add_apply, Pi.smul_apply, blade, vec,
    ite_eq_left rfl, ite_eq_left rfl, one_smul, add_comm 1, Finset.sum_apply]
  congr 1
  exact sum_congr rfl (fun i hi => by
    simp [vec, blade, (mem_range.mp hi).ne])

lemma mask_one (H N n : ℕ) (v : ℂ → ℂ) (z : ℂ) (x : Action) :
    mask H N n (aimAt H N v z) x (v z) = 1 := by simp [mask, aimAt, shape]

variable {H N n k : ℕ} {v : ℂ → ℂ} {z : ℂ} {K : Finset ℂ}
  {x y : Action}

namespace Stage
variable (s : Stage H N v)
include s

lemma aim_bound (z : ℂ) : ‖aimAt H N v z‖ ≤ 1 :=
  s.glass_bound (s.nonneg z)

/-- Annihilation in the box, actually with coefficients of
modulus at most H (we'll use this stronger bound for the solver). -/
lemma mute_exists (hz : Far H N z)
    (hd : 2 * K.card ≤ n) (hc : K.card ≤ slots H) :
    ∃ x : Action, (∀ i, ‖x i‖ ≤ H) ∧ mute H v K (mask H N n (aimAt H N v z) x) := by
  have h := (le_div_iff₀ s.posH).mp (s.glass_near hz)
  change ‖aimAt H N v z - 1‖ * H ≤ _ at h
  obtain ⟨P,d,m,u,e⟩ := kill s.posH (s.aim_bound z)
    (le_of_mul_le_mul_right (h.trans (by linarith [s.slow, s.big])) s.posH) h
    (danger H N v K) (danger_card.trans hc) s.danger_left
  have dn := d.trans ((Nat.mul_le_mul_left 2 danger_card).trans hd)
  refine ⟨fun i => P.coeff (i+1), fun i => (coeff_le ..).trans m, fun w hw hχ => ?_⟩
  rw [mask, shape_eq dn e]
  exact u _ (mem_danger hw hχ)

private lemma mask_multi (hn : n ≤ H) (hx : x ∈ Box H) :
    Multiplier (mask H N n (aimAt H N v z) x) ((H:ℝ)^5) where
  analytic h := analyticAt_const.add (analyticAt_fun_sum _
    (fun i _ => analyticAt_const.mul (((s.glass_analytic h.le).pow _).sub analyticAt_const)))
  bound {ζ} h := by
    rw [mask, shape]
    apply (norm_add_le ..).trans
    rw [norm_one]
    refine (add_le_add (le_refl (1:ℝ)) (norm_sum_le_of_le _
      (n := fun _ => (2*(H:ℝ)^2) * (1+1)) (fun i _ => ?_))).trans ?_
    · rw [norm_mul]
      refine mul_le_mul (box_size hx i) ((norm_sub_le ..).trans ?_)
        (norm_nonneg _) (by positivity)
      rw [norm_pow, norm_pow]
      exact add_le_add (pow_le_one₀ (norm_nonneg _) (s.glass_bound h.le))
        (pow_le_one₀ (norm_nonneg _) (s.aim_bound z))
    · rw [sum_const, card_range, nsmul_eq_mul]
      have h1 := one_le_pow₀ s.oneH (n := 3)
      have h2 : 5 ≤ (H:ℝ)^2 := by nlinarith [s.big]
      have h3 := mul_le_mul_of_nonneg_right h2 (show (0:ℝ) ≤ H^3 by positivity)
      linarith [mul_le_mul_of_nonneg_right (show (n:ℝ) ≤ H by exact_mod_cast hn)
        (sq_nonneg (H:ℝ))]

lemma product_multi (hn : n ≤ H) (hx : x ∈ Box H) (hy : y ∈ Box H) :
    Multiplier (mask H N n (aimAt H N v z) x * mask H N n (aimAt H N v z) y)
      ((H:ℝ)^10) where
  analytic h := ((s.mask_multi hn hx).analytic h).mul ((s.mask_multi hn hy).analytic h)
  bound h := by
    rw [Pi.mul_apply, norm_mul, show 10=5+5 from rfl, pow_add]
    exact mul_le_mul ((s.mask_multi hn hx).bound h) ((s.mask_multi hn hy).bound h)
      (norm_nonneg _) (by positivity)

end Stage

/-! ## The program coefficients -/

def baseLog (N : ℕ) : ℝ := Real.log (max 2 (base N) : ℕ)

def weightN (N : ℕ) : ℝ := N * (baseLog N)⁻¹

def benchmark (T : Target) (N : ℕ) (z : ℂ) : ℝ :=
  debt (tr T) N N - weightN N * (Q T N z * boost N z).re

def sampleForm (t : ℕ → ℤ) (H N : ℕ) (v : ℂ → ℂ)
    (z : ℂ) (o : Obs) : (ℂ → ℂ) →ₗ[ℂ] ℂ where
  toFun F := F (v z) * debt t N N -
    weightN N * (reading H v z (seenList t H N o) F * boost N z)
  map_add' F G := by rw [Pi.add_apply, map_add]; ring
  map_smul' c F := by rw [RingHom.id_apply, Pi.smul_apply, map_smul]; simp only [smul_eq_mul]; ring

def program (t : ℕ → ℤ) (H N n : ℕ) (v : ℂ → ℂ)
    (z : ℂ) (o : Obs) : Table := fun i j =>
  sampleForm t H N v z o (blade H N n (aimAt H N v z) j * blade H N n (aimAt H N v z) i)

variable {T : Target} {t : ℕ → ℤ} {o : Obs}

lemma program_symm (i j : ℕ) : program t H N n v z o i j = program t H N n v z o j i :=
  congrArg (sampleForm ..) (mul_comm ..)

lemma program_pay :
    pay n (program t H N n v z o) x y =
      (sampleForm t H N v z o
        (mask H N n (aimAt H N v z) x * mask H N n (aimAt H N v z) y)).re := by
  rw [mask_sum, mask_sum, mul_sum, map_sum]
  refine congrArg Complex.re (sum_congr rfl (fun i _ => ?_))
  rw [mul_smul_comm, map_smul, smul_eq_mul, mul_comm _ (vec n y i),
    sum_mul, map_sum]
  congr 1
  exact sum_congr rfl (fun j _ => by rw [smul_mul_assoc, map_smul, smul_eq_mul, mul_comm]; rfl)

lemma baseLog_ge (N : ℕ) : 1/2 ≤ baseLog N :=
  (show (1:ℝ)/2 ≤ 2/3 by norm_num).trans (log_two_bound.trans
    (Real.log_le_log (by norm_num) (by exact_mod_cast le_max_left 2 (base N))))

lemma weight_nonneg (N : ℕ) : 0 ≤ weightN N := by
  have : 0 ≤ baseLog N := by linarith [baseLog_ge N]
  unfold weightN; positivity

lemma weight_le (N : ℕ) : weightN N ≤ N * (2:ℝ) :=
  mul_le_mul_of_nonneg_left
    (by simpa using inv_anti₀ (by norm_num) (baseLog_ge N)) (by positivity)

namespace Ready
variable (s : Ready T H N v) (hz : Far H N z)
    (ht : ∀ m < N, t m = tr T m)
include s hz ht

theorem accurate_pay (ho : Guard T H o K)
    (hn : n ≤ H) (hx : x ∈ Box H) (hy : y ∈ Box H)
    (hm : mute H v K (mask H N n (aimAt H N v z) x)) :
    |pay n (program t H N n v z o) x y - benchmark T N z| ≤ 1/(H:ℝ)^32 := by
  let F := mask H N n (aimAt H N v z) x * mask H N n (aimAt H N v z) y
  have hF : F (v z) = 1 := by simp [F, mask_one]
  have h := s.far_error hz ht ho (F := F) (s.product_multi hn hx hy) (fun w hw hc => by
    unfold F; rw [Pi.mul_apply]
    exact mul_eq_zero_of_left (hm w hw hc) _)
  rw [hF, one_mul, ← norm_mul, sub_mul] at h
  have d := (Complex.abs_re_le_norm _).trans h
  rw [Complex.sub_re] at d
  rw [program_pay, benchmark]
  change |(F (v z) * _ - weightN N * (_ * boost N z)).re - _| ≤ _
  rw [hF, one_mul, debt_congr ht, Complex.sub_re, Complex.intCast_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, sub_sub_sub_cancel_left,
    ← mul_sub, abs_mul, abs_of_nonneg (weight_nonneg N), abs_sub_comm]
  have w : weightN N ≤ (H:ℝ)^3 :=
    (weight_le _).trans (by rw [pow_succ]; gcongr; exact s.high; exact s.twoH)
  refine (mul_le_mul w d (abs_nonneg _) (by positivity)).trans ?_
  have hp := s.posH
  field_simp
  exact one_le_pow₀ s.oneH

theorem decode_ok (ho : Received T H k o) (hk : k ≤ slots H) :
    let n := 2*k
    let A := program t H N n v z o
    |level H n A - benchmark T N z| ≤ 1/(H:ℝ)^32 ∧
      ∀ B : Table, (∀ i j, B i j = B j i) →
        (∀ i j, ‖B i j - A i j‖ ≤ 1/(H:ℝ)^40) →
        |solve H n B - level H n A| ≤ 1/(H:ℝ)^12 := by
  intro n A
  obtain ⟨K,hK,g⟩ := ho.guard
  have hn : n+1 ≤ H := by
    have : 2 ≤ H := by exact_mod_cast s.twoH
    unfold slots at hk; unfold n; omega
  obtain ⟨u,h,m⟩ := s.mute_exists hz (show 2*K.card ≤ n from Nat.mul_le_mul_left _ hK)
    (hK.trans hk)
  have hu : u ∈ Box H := mem_box (fun i => (h i).trans (by nlinarith [s.twoH]))
  have r (y : Action) (hy : y ∈ Box H) :=
    s.accurate_pay hz ht g (by omega) hu hy m
  exact ⟨(level_value H n A).forced (fun _ _ => symmetric program_symm) hu r,
    fun _ hs he => solve_near s.twoH (by exact_mod_cast hn) hs he h r⟩

end Ready

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Carleman
