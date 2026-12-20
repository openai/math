module
public import OAI.NumberTheory.BSD.RADCOM.EC.Metric.PeakTrace

/-!
# Single Gaussian-peaked section

Project the Kummer pair onto the direction at an algebraic point.
By the chordal identity this costs a Gaussian in the product of
distances to ± that point. Multiply two such sections (one translated)
to remove the sign ambiguity. Centering near the maximal envelope
and taking high powers gives a peak.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Peak

open AG OAI.NumberTheory.RankCircuits.EC
open scoped ComplexConjugate

variable {E : Curve} (σ : Emb KB none)

private def X (P : E.Point KB) := P.toProj.x
private def Z (P : E.Point KB) := P.toProj.z ^ 2

private def env (P : E.Point KB) : ℝ :=
  E.greenV σ.av P ^ 4 * (σ.av.abs (X P) ^ 2 + σ.av.abs (Z P) ^ 2)


private lemma env_pos (P : E.Point KB) : 0 < env σ P := by
  unfold env
  refine mul_pos (pow_pos (E.greenV_pos ..) _) ?_
  induction P using E.cases (F := KB) with
  | zero => simp [X,Z]
  | affine =>
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (by simp [Z])

private def g (E : Curve) := E.geoSlack none
private lemma g_ge (E : Curve) : 1 ≤ g E := E.one_le_geoSlack _
private lemma g_pos (E : Curve) : 0 < g E := one_pos.trans_le (g_ge E)

private lemma env_le (P : E.Point KB) : env σ P ≤ 2 * g E ^ 2 := by
  have h := (E.greenV_xz σ.av P).1
  rw [← map_pow, mul_max_of_nonneg _ _ (sq_nonneg _), max_le_iff] at h
  unfold env
  rw [mul_add, show (4:ℕ) = 2*2 from rfl, pow_mul, ← mul_pow, ← mul_pow, two_mul]
  exact add_le_add
    (pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) (σ.av.abs.nonneg _)) h.1 _)
    (pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) (σ.av.abs.nonneg _)) h.2 _)

private lemma get_conj {K : Type} [Field K] [CharZero K] [Normal ℚ K]
    (f : K →+* ℂ) (x : K) : ∃ y, f y = conj (f x) := by
  let := f.toAlgebra
  exact ⟨_, (conj : ℂ →+* ℂ).toRatAlgHom.restrictNormal_commutes K x⟩


private lemma herm (a b x y : ℂ) :
    ‖conj a * x + conj b * y‖ ^ 2 + ‖x * b - a * y‖ ^ 2 =
      (‖a‖ ^ 2 + ‖b‖ ^ 2) * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_mul, ← Complex.mul_conj',
    map_add, map_mul, map_sub, starRingEnd_self_apply]
  ring

private lemma kernel (a : E.Point KB) :
    ∃ s : V E 2, ∀ P,
      E.greenV σ.av a ^ 4 * valNorm σ.av s P ^ 2 +
        (E.deltaV σ.av (P+a) * E.deltaV σ.av (P-a)) ^ 2 =
        env σ a * env σ P := by
  obtain ⟨x,hx⟩ := get_conj σ (X a)
  obtain ⟨z,hz⟩ := get_conj σ (Z a)
  let s : V E 2 := ⟨x • E.sx KB + z • (E.sz KB ^ 2), Submodule.add_mem _
    (Submodule.smul_of_tower_mem _ _ (E.sx_mem KB))
    (Submodule.smul_of_tower_mem _ _ (Line.pow_mem (E.sz_mem KB) 2))⟩
  refine ⟨s, fun P => ?_⟩
  have chord : E.greenV σ.av P ^ 2 * E.greenV σ.av a ^ 2 *
      σ.av.abs (X P * Z a - X a * Z P) =
      E.deltaV σ.av (P+a) * E.deltaV σ.av (P-a) := E.greenV_chord ..
  rw [valNorm_def, show ev P s = x * X P + z * Z P from rfl,
    Line.gauge_nsmul, E.gauge_theta, ← chord, env, env]

  simp only [Emb.abs_av, map_add, map_mul, map_sub, hx, hz]
  linear_combination E.greenV σ.av a ^ 4 * E.greenV σ.av P ^ 4 *
    herm (σ (X a)) (σ (Z a)) (σ (X P)) (σ (Z P))

private def k (E : Curve) := (4 * g E ^ 8)⁻¹

private lemma k_pos (E : Curve) : 0 < k E := by
  have := g_pos E
  unfold k
  positivity

private def d (P : E.Point KB) : ℝ := ‖E.arch σ P‖

private lemma dec (a P : E.Point KB) :
    env σ a * env σ P * (k E * d σ (P-a)^2 * d σ (P+a)^2) ≤
      (E.deltaV σ.av (P+a) * E.deltaV σ.av (P-a)) ^ 2 := by
  have gp := g_pos E
  have hd Q : d σ Q ^ 2 ≤ (g E * E.deltaV σ.av Q) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) ((E.arch_bound σ Q).2.trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (E.deltaV_nonneg ..))) 2
  calc
    _ ≤ (2 * g E^2) * (2 * g E^2) *
        (k E * (g E * E.deltaV σ.av (P-a)) ^ 2 * (g E * E.deltaV σ.av (P+a)) ^ 2) := by
      have := env_pos σ P
      have := k_pos E
      gcongr ?_ * ?_ * (_ * ?_ * ?_) <;> first | exact env_le .. | exact hd _
    _ = _ := by unfold k; field_simp; norm_num


private def q (a P : E.Point KB) := k E * d σ (P-a)^2 * d σ (P+a)^2

private lemma kernel_decay (a : E.Point KB) :
    ∃ (s : V E 2) (A : ℝ), 0 < A ∧
      valNorm σ.av s a ^ 2 = A * env σ a ∧
      ∀ P, valNorm σ.av s P ^ 2 ≤ A * env σ P * Real.exp (-q σ a P) := by
  obtain ⟨s,h⟩ := kernel σ a
  have hp := pow_pos (E.greenV_pos σ.av a) 4
  refine ⟨s, _⁻¹ * env σ a, mul_pos (inv_pos.mpr hp) (env_pos ..), ?_, fun P => ?_⟩
  · rw [mul_assoc, ← h, sub_self, E.deltaV_zero, mul_zero, zero_pow (by decide), add_zero,
      inv_mul_cancel_left₀ hp.ne']
  · rw [mul_assoc _ _ (env σ P), mul_assoc, le_inv_mul_iff₀ hp, eq_sub_iff_add_eq.mpr (h P)]

    apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _)
      (mul_nonneg (env_pos ..).le (env_pos ..).le))
    rw [add_comm _ 1, ← sub_eq_add_neg, mul_sub, mul_one]
    exact sub_le_sub_left (dec σ a P) _

private lemma tor4 (E : Curve) :
    ∃ R : E.Point KB, (4:ℕ) • R = 0 ∧ (2:ℕ) • R ≠ 0 := by
  by_contra! h
  have le : E.grid 4 ≤ E.grid 2 := fun R hr => E.mem_grid.mpr (h R (E.mem_grid.mp hr))
  have := Fintype.card_le_of_injective _ (AddSubgroup.inclusion_injective le)
  rw [E.card_grid, E.card_grid] at this
  omega

private lemma sep {R : E.Point KB} (h4 : (4:ℕ) • R = 0) (h2 : (2:ℕ) • R ≠ 0)
    (P : E.Point KB) :
    1/8 ≤ d σ P ^ 2 + d σ (P + 2 • R) ^ 2 := by
  have hd := norm_grid (n := 2) (x := E.arch σ (2 • R))
    (mem_grid.mpr (by rw [← map_nsmul, ← mul_smul, show (2:ℕ)*2=4 from rfl,
      h4, map_zero])) ((E.arch_eq_zero ..).not.mpr h2)
  have h := norm_sub_le (E.arch σ (P + 2 • R)) (E.arch σ P)
  rw [← map_sub, add_sub_cancel_left] at h
  push_cast at hd
  unfold d
  linear_combination hd / 4 + h / 2 +
    sq_nonneg (‖E.arch σ P‖ - 1/4) + sq_nonneg (‖E.arch σ (P + 2 • R)‖ - 1/4)


private lemma q_add {R : E.Point KB} (h4 : (4:ℕ) • R = 0) (h2 : (2:ℕ) • R ≠ 0)
    (a P : E.Point KB) :
    k E * d σ (P-a)^2 * (1/8) ≤ q σ a P + q σ (a+R) (P+R) := by
  rw [q, q, add_sub_add_right_eq_sub, show P+R+(a+R) = P+a+2•R by abel, ← mul_add]
  exact mul_le_mul_of_nonneg_left (sep σ h4 h2 _) (mul_nonneg (k_pos E).le (sq_nonneg _))

private lemma powered {m : ℕ} (a : E.Point KB) :
    ∃ (s : V E (2*m)) (A : ℝ), 0 < A ∧
      valNorm σ.av s a ^ 2 = A * env σ a ^ m ∧
      ∀ P, valNorm σ.av s P ^ 2 ≤ A * env σ P ^ m * Real.exp (-(m * q σ a P)) := by
  obtain ⟨s,A,hA,ea,hs⟩ := kernel_decay σ a
  have e : (2*m) • E.theta KB = m • 2 • E.theta KB := by rw [← mul_smul, mul_comm]

  let t : V E (2*m) := ⟨s.val ^ m, e.symm ▸ Line.pow_mem s.property m⟩
  have ht P : valNorm σ.av t P ^ 2 = (valNorm σ.av s P ^ 2)^m := by
    unfold valNorm
    rw [show t.val = s.val ^ m from rfl, e, Line.size_pow, pow_right_comm]
  refine ⟨t, A ^ m, pow_pos hA m, by rw [ht, ea, mul_pow], fun P => ?_⟩
  rw [ht, ← mul_pow, ← mul_neg, Real.exp_nat_mul, ← mul_pow]
  exact pow_le_pow_left₀ (sq_nonneg _) (hs P) m

private lemma center (m : ℕ) (R : E.Point KB) :
    ∃ a, ∀ P, env σ P ^ m * env σ (P+R) ^ m ≤
      2 * (env σ a ^ m * env σ (a+R) ^ m) := by
  let f P := env σ P ^ m * env σ (P+R) ^ m
  have b : BddAbove (Set.range f) := by
    let H := (2 * g E ^ 2)^m
    refine ⟨H * H, ?_⟩
    rintro _ ⟨P,rfl⟩
    have u Q : env σ Q ^ m ≤ H := pow_le_pow_left₀ (env_pos ..).le (env_le ..) m
    exact mul_le_mul (u P) (u _) (pow_nonneg (env_pos ..).le _) (by unfold H; positivity)
  have pos : 0 < ⨆ P, f P := lt_of_lt_of_le
    (mul_pos (pow_pos (env_pos ..) m) (pow_pos (env_pos ..) m)) (le_ciSup b 0)
  obtain ⟨a,h⟩ := exists_lt_of_lt_ciSup (half_lt_self pos)

  exact ⟨a, fun P => (le_ciSup b P).trans (show _ ≤ 2 * f a by linarith only [h])⟩

private lemma raw_peak [CubeLaw] {m n : ℕ} (hn : n = 4*m) (hm : 0 < m) (he : 2 ∣ m) :
    ∃ (s : V E n) (a : E.Point KB), 0 < valNorm σ.av s a ∧
      ∀ P, valNorm σ.av s P ^ 2 ≤
        2 * valNorm σ.av s a ^ 2 *
        Real.exp (-(k E / 64) * n * d σ (P-a)^2) ^ 2 := by
  obtain ⟨R,h4,h2⟩ := tor4 E
  have hR : (2*m) • R = 0 := by
    obtain ⟨u,hu⟩ := he
    rw [show 2*m = u*4 by omega, mul_smul, h4, smul_zero]
  obtain ⟨T,hT⟩ := shift_exists (by omega : 0 < 2*m) σ.av ⟨R,hR⟩
  obtain ⟨a,ha⟩ := center σ m R
  obtain ⟨s,A,hA,ea,hs⟩ := powered σ (m := m) a
  obtain ⟨t,B,hB,eb,ht⟩ := powered σ (m := m) (a+R)
  have e : n • E.theta KB = (2*m) • E.theta KB + (2*m) • E.theta KB := by
    rw [← add_smul, show 2*m + 2*m = n by omega]
  let u : V E n := ⟨s.val * (T t).val, e.symm ▸ Line.mul_mem s.property (T t).property⟩

  change Shift σ.av R T at hT
  have hu P : valNorm σ.av u P ^ 2 = valNorm σ.av s P ^ 2 * valNorm σ.av t (P+R) ^ 2 := by
    rw [← hT, valNorm, show u.val = s.val * (T t).val from rfl, e, Line.size_mul, mul_pow]
    rfl
  have eu : valNorm σ.av u a ^ 2 = A*B * (env σ a ^ m * env σ (a+R) ^ m) := by
    rw [hu, ea, eb, mul_mul_mul_comm]
  refine ⟨u,a,?_,fun P => ?_⟩
  · by_contra! h
    have hv : valNorm σ.av u a = 0 := h.antisymm (Line.size_nonneg ..)
    rw [hv, zero_pow (by decide)] at eu
    exact (mul_pos (mul_pos hA hB) (mul_pos (pow_pos (env_pos ..) _) (pow_pos (env_pos ..) _))).ne eu
  rw [hu P]
  refine (mul_le_mul (hs P) (ht _) (sq_nonneg _) ((sq_nonneg _).trans (hs P))).trans ?_
  rw [mul_mul_mul_comm, ← Real.exp_add, mul_mul_mul_comm A]
  apply mul_le_mul _ _ (Real.exp_pos _).le (by positivity)
  · rw [eu, mul_left_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left (ha P) (mul_pos hA hB).le
  · rw [← Real.exp_nat_mul, Real.exp_le_exp, hn]
    push_cast
    linear_combination (m:ℝ) * q_add σ h4 h2 a P


private lemma scale (v : Abs none) {x : ℝ} (hx : 0 < x) :
    ∃ c : KB, 1/2 ≤ v.abs c * x ∧ v.abs c * x ≤ 1 := by
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn ((div_lt_div_iff_of_pos_right hx).mpr
    (show (1/2:ℝ) < 1 by norm_num))
  refine ⟨q, ?_⟩
  rw [v.rat_none, abs_of_pos (lt_trans (by positivity) hq)]
  exact ⟨(div_le_iff₀ hx).mp hq.le, (le_div_iff₀ hx).mp hq'.le⟩

/-- A peaked section in each permitted degree and archimedean embedding. -/
public theorem single [CubeLaw] (E : Curve) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
      ∀ (n : ℕ), 0 < n → 8 ∣ n → ∀ σ : Emb KB none,
      ∃ (s : V E n) (a : E.Point KB), 1/2 ≤ valNorm σ.av s a ∧
        ∀ P, valNorm σ.av s P ≤
          2 * Real.exp (-c * n * dist (E.arch σ P) (E.arch σ a)^2) := by
  have k1 : k E ≤ 1 := inv_le_one_of_one_le₀
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (g_ge E)))
  refine ⟨k E / 64, div_pos (k_pos E) (by norm_num), by linarith,
    fun n hn hd σ => ?_⟩
  obtain ⟨s,a,hp,h⟩ := raw_peak (E := E) σ (show n = 4 * (n/4) by omega) (by omega) (by omega)
  obtain ⟨b,hl,hu⟩ := scale σ.av hp

  have hs P : valNorm σ.av (b • s) P = σ.av.abs b * valNorm σ.av s P := Line.size_smul ..
  refine ⟨b • s, a, by rwa [hs], fun P => ?_⟩
  rw [hs, dist_eq_norm, ← map_sub]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow (2:ℝ)]
  refine (mul_le_mul_of_nonneg_left (h P) (sq_nonneg _)).trans ?_
  rw [← mul_assoc, mul_left_comm _ (2:ℝ), ← mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  linarith [pow_le_pow_left₀ (mul_nonneg (σ.av.abs.nonneg b) hp.le) hu 2]

end OAI.NumberTheory.BSD.RADCOM.Peak
