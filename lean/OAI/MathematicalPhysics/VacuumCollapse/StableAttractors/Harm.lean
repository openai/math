module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereEigen
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereIBP
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereKernelDef

/-!
# Spherical kernel recurrence

On the d-variable sphere (d ≥ 2 for spectral results), normalize the polynomial approximate
identity `(1+t)^n`, where t is dot product. Its angular Laplacian is
`angEig d n` times the difference (previous term minus current term).
Taking integrals gives the ratio of normalizing factors and in particular the
variance. Hence the means converge. Applications of the recurrence:

* Taking paired integral against an eigenfunction gives a scalar
  recurrence. Its solution is explicit since the limit is known. At index l
  the mean reproduces degree l (up to scaling). In particular every
  eigenfunction of degree l agrees on the sphere with a homogeneous
  polynomial of degree l; so the restricted scalar eigenspace is
  finite dimensional and we obtain interpolation from finitely many
  samples.
* Solving triangularly, each kernel splits into eigenfunctions. Thus these
  are complete.
* In low dimensions the recurrence gives the Sobolev estimate
  controlling the sup by the L² norms of a function and its Laplacian.

This file contains the kernel proofs; see `Harmonic` for the API.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Harm

set_option autoImplicit false

open scoped Accelerate FastAdditive

open Filter Topology MeasureTheory

open HasIntegral.Extensions

variable {d l n : ℕ} {x y : X d} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : X d → E}

/-! ## Recurrence -/

private lemma one_add (hx : x ∈ shell d) (hy : y ∈ shell d) :
    1 + x ⬝ᵥ y ∈ Set.Icc (0 : ℝ) 2 := by
  have h := abs_le.mp (abs_dot_le x y)
  rw [len_of_mem_shell hx, len_of_mem_shell hy] at h
  constructor <;> linarith only [h.1, h.2]

lemma basepoint_mem (hd : 0 < d) : basepoint d ∈ shell d := by
  rw [basepoint, dite_eq_left hd]
  exact axis_mem_shell _

private lemma mass_pos (hx : x ∈ shell d) (n : ℕ) :
    0 < ∫ y, (1 + x ⬝ᵥ y)^n ∂(area d) := by
  have h : ContinuousOn (fun y => (1 + x ⬝ᵥ y)^n) (shell d) :=
    (continuous_const.add (X.dotL x).continuous).pow n |>.continuousOn
  have p : ∀ᵐ y ∂(area d), 0 ≤ (1 + x ⬝ᵥ y)^n :=
    (ae_area d).mono fun _ hy => pow_nonneg (one_add hx hy).1 _
  refine lt_of_le_of_ne (integral_nonneg_of_ae p) (Ne.symm fun e => ?_)
  have s := eqOn_of_ae_area h continuousOn_const
    ((integral_eq_zero_iff_of_nonneg_ae p (integrable_area h)).mp e) hx
  change (1 + x ⬝ᵥ x)^n = 0 at s
  rw [dot_of_mem_shell hx] at s
  exact ne_of_gt (by positivity) s

lemma factor_pos (hd : 0 < d) (n : ℕ) : 0 < factor d n :=
  inv_pos.mpr (mass_pos (basepoint_mem hd) n)

lemma kernel_nonneg (hx : x ∈ shell d) (hy : y ∈ shell d) (n : ℕ) :
    0 ≤ kernel n x y :=
  mul_nonneg (factor_pos (pos_dim_of_shell hx) n).le (pow_nonneg (one_add hx hy).1 n)

lemma kernel_le (hx : x ∈ shell d) (hy : y ∈ shell d) (n : ℕ) :
    kernel n x y ≤ factor d n * 2^n :=
  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (one_add hx hy).1 (one_add hx hy).2 n)
    (factor_pos (pos_dim_of_shell hx) n).le

lemma kernel_c (n : ℕ) (x : X d) : COn 2 (kernel n x) (shell d) := by
  intro y _
  unfold CAt kernel
  fun_prop

lemma kernel_int (hx : x ∈ shell d) (n : ℕ) :
    HasIntegral (area d) (kernel n x) 1 := by
  refine ⟨integrable_area (kernel_c n x).continuousOn, ?_⟩
  have hb := basepoint_mem (pos_dim_of_shell hx)
  obtain ⟨U, hU, e⟩ := exists_map_of_len ((len_of_mem_shell hb).trans (len_of_mem_shell hx).symm)
  rw [← integral_area_comp U hU, ← e]
  simp only [kernel, dot_map_of_len U hU, integral_const_mul]
  exact inv_mul_cancel₀ (mass_pos hb n).ne'

lemma mean_int (n : ℕ) (x : X d) (hf : ContinuousOn f (shell d)) :
    HasIntegral (area d) (fun y => kernel n x y • f y) (mean n f x) :=
  ⟨integrable_area ((kernel_c n x).continuousOn.smul hf), rfl⟩

private lemma lap_raw (hx : x ∈ shell d) (hy : y ∈ shell d) (n : ℕ) :
    angLap (kernel (n+1) x) y + angEig d (n+1) * kernel (n+1) x y =
      factor d (n+1) * ((n : ℝ)+1) * (2*n+d-1) * (1 + x ⬝ᵥ y)^n := by
  let a (t : ℝ) := factor d (n+1) * (1+t)^(n+1)
  have da : deriv a = fun t => factor d (n+1) * (((n : ℝ)+1) * (1+t)^n) := by
    funext t
    simpa only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, mul_one] using
      ((((hasDerivAt_id' t).const_add 1).fun_pow (n+1)).const_mul (factor d (n+1))).deriv
  have dda (t) : (1+t) * deriv (deriv a) t = n * deriv a t := by
    rw [da]
    rw [((((hasDerivAt_id' t).const_add 1).fun_pow n).const_mul ((n : ℝ)+1) |>.const_mul _).deriv]
    cases n with
    | zero => simp
    | succ n =>
      rw [Nat.succ_sub_one]
      ring
  have reg : CAt 2 a (x ⬝ᵥ y) := by unfold CAt a; fun_prop
  change angLap (fun y => a (x ⬝ᵥ y)) y + _ = _
  rw [angLap_zonal _ reg, len_of_mem_shell hx, len_of_mem_shell hy]
  let t := x ⬝ᵥ y
  have diff : (1 : ℝ)^2 * 1^2 - t^2 = (1-t)*(1+t) := by ring
  rw [diff, smul_eq_mul, mul_assoc, dda, da]
  simp only [smul_eq_mul, kernel, angEig, Nat.cast_add, Nat.cast_one, pow_succ]
  ring

lemma factor_rec (hd : 0 < d) (n : ℕ) :
    factor d (n+1) * (2*n+d-1) = factor d n * (n+d-1) := by
  let x := basepoint d
  have hx : x ∈ shell d := basepoint_mem hd
  have hl : HasIntegral (area d) (angLap (kernel (n+1) x)) 0 :=
    ⟨integrable_area ((kernel_c _ x).angLap (l := 0) le_rfl).continuousOn,
      integral_angLap (kernel_c _ x)⟩
  have ha := (hl.add ((kernel_int hx (n+1)).smul (angEig d (n+1)))).smul (factor d n)
  have hb := (kernel_int hx n).smul (factor d (n+1) * (2*n+d-1) * ((n : ℝ)+1))
  have e := hb.unique (ha.congr (by
    filter_upwards [ae_area d] with y hy
    simp only [smul_eq_mul]
    rw [lap_raw hx hy, kernel]
    ring))
  apply mul_right_cancel₀ (show (n : ℝ)+1 ≠ 0 by positivity)
  simp only [smul_eq_mul, angEig, Nat.cast_add, Nat.cast_one, mul_one, zero_add] at e
  linear_combination e

lemma lap_kernel (hx : x ∈ shell d) (hy : y ∈ shell d) (n : ℕ) :
    angLap (kernel (n+1) x) y =
      angEig d (n+1) * (kernel n x y - kernel (n+1) x y) := by
  rw [mul_sub, eq_sub_iff_add_eq, lap_raw hx hy, mul_right_comm _ ((n : ℝ)+1),
    factor_rec (pos_dim_of_shell hx)]
  simp only [kernel, angEig, Nat.cast_add, Nat.cast_one]
  ring

/-! ## Approximate identity -/

-- Multiplication of the kernel by 1 + x·y shifts the index,
-- so the integral against 1 - x·y is known.

private lemma variance (hx : x ∈ shell d) (hn : 0 < n) :
    HasIntegral (area d) (fun y => kernel n x y * (1 - x ⬝ᵥ y)) ((d-1)/(n+d-1)) := by
  have hd := pos_dim_of_shell hx
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hnd : (n : ℝ)+d-1 ≠ 0 :=
    (sub_pos_of_lt (hd'.trans_lt (lt_add_of_pos_left _ (by positivity)))).ne'
  let t := ((2 : ℝ)*n+d-1)/(n+d-1)
  have e : ((d : ℝ)-1)/(n+d-1) = (2 : ℝ) • (1 : ℝ) - t • (1 : ℝ) := by
    unfold t; simp only [smul_eq_mul]; field_simp; ring
  rw [e]
  refine (((kernel_int hx n).smul (2 : ℝ)).sub ((kernel_int hx (n+1)).smul t)).congr ?_
  refine Eventually.of_forall fun y => ?_
  have a : t * factor d (n+1) = factor d n := by
    rw [mul_comm]; unfold t
    rw [← mul_div_assoc, factor_rec hd, mul_div_cancel_right₀ _ hnd]
  simp only [kernel, smul_eq_mul]
  rw [← mul_assoc t, a, pow_succ]
  ring

omit [NormedSpace ℝ E] in
private lemma modulus (hx : x ∈ shell d) (hf : ContinuousOn f (shell d))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ y ∈ shell d, ‖f y - f x‖ ≤ ε + C * (1 - x ⬝ᵥ y) := by
  obtain ⟨δ, hδ, h⟩ := Metric.continuousWithinAt_iff.mp (hf x hx) ε hε
  obtain ⟨M, b⟩ := (isCompact_shell d).exists_bound_of_continuousOn
    (hf.sub (continuousOn_const (c := f x)))
  have hM : 0 ≤ M := (norm_nonneg _).trans (b x hx)
  refine ⟨2 * (M / δ^2), fun y hy => ?_⟩
  have e : 2 * (1 - x ⬝ᵥ y) = len (x-y)^2 := by
    rw [len_sub_sq, len_of_mem_shell hx, len_of_mem_shell hy]
    ring
  rw [mul_comm 2, mul_assoc, e]
  rcases lt_or_ge (dist y x) δ with l | l
  · rw [← dist_eq_norm]
    exact (h hy l).le.trans (le_add_of_nonneg_right (by positivity))
  rw [dist_comm, dist_eq_norm] at l
  have k := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hδ.le (l.trans (norm_le_len _)) 2)
    (show 0 ≤ M / δ^2 by positivity)
  rw [div_mul_cancel₀ _ (by positivity)] at k
  exact ((b y hy).trans k).trans (le_add_of_nonneg_left hε.le)

private lemma cast_add_limit (a : ℝ) :
    Tendsto (fun n : ℕ => (n : ℝ) + a) atTop atTop :=
  tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

lemma mean_limit [CompleteSpace E] (hx : x ∈ shell d) (hf : ContinuousOn f (shell d)) :
    Tendsto (fun n => mean n f x) atTop (𝓝 (f x)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨C, b⟩ := modulus hx hf (half_pos hε)
  have q : Tendsto (fun n : ℕ => C * ((d-1)/(n+d-1))) atTop (𝓝 (0 : ℝ)) := by
    simp only [add_sub_assoc]
    simpa using ((cast_add_limit ((d : ℝ)-1)).const_div_atTop ((d : ℝ)-1)).const_mul C
  filter_upwards [eventually_gt_atTop 0, q.eventually (gt_mem_nhds (half_pos hε))] with n hn k
  have hi := (mean_int n x hf).sub ((kernel_int hx n).smul_right (f x))
  rw [one_smul] at hi
  have hj := ((kernel_int hx n).smul (ε/2)).add ((variance hx hn).smul C)
  rw [smul_eq_mul, mul_one] at hj
  rw [dist_eq_norm]
  refine hi.norm_le.trans_lt ((integral_mono_ae hi.int.norm hj.int ?_).trans_lt ?_)
  · filter_upwards [ae_area d] with y hy
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (kernel_nonneg hx hy n)]
    refine (mul_le_mul_of_nonneg_left (b y hy) (kernel_nonneg hx hy n)).trans ?_
    rw [smul_eq_mul, smul_eq_mul]; exact le_of_eq (by ring)
  · rw [hj.eq, smul_eq_mul]
    exact (add_lt_add_of_le_of_lt le_rfl k).trans_le (add_halves ε).le

/-! ## Integration by parts, decomposition and completeness -/

lemma mean_shift (x : X d) (n : ℕ) (hf : COn 2 f (shell d)) (a : ℝ) :
    mean n (fun y => angLap f y + a • f y) x =
      mean n (angLap f) x + a • mean n f x := by
  have hf' := (hf.angLap (l := 0) le_rfl).continuousOn
  refine (HasIntegral.congr
    ((mean_int n x hf').add ((mean_int n x hf.continuousOn).smul a)) ?_).eq
  exact Eventually.of_forall fun y => by dsimp only; rw [smul_add, smul_comm a]

lemma mean_lap (hx : x ∈ shell d) (hf : COn 2 f (shell d)) (n : ℕ) :
    mean (n+1) (angLap f) x = angEig d (n+1) • (mean n f x - mean (n+1) f x) := by
  unfold mean
  rw [← integral_angLap_smul (kernel_c _ x) hf]
  refine (HasIntegral.congr
    (((mean_int n x hf.continuousOn).sub (mean_int (n+1) x hf.continuousOn)).smul _) ?_).eq
  filter_upwards [ae_area d] with y hy
  rw [lap_kernel hx hy, mul_smul, sub_smul]

lemma eig_pair_lap {g : X d → ℝ} (hg : IsAngEig l g)
    (hf : COn 2 f (shell d)) :
    ∫ y, g y • angLap f y ∂(area d) =
      (-angEig d l) • ∫ y, g y • f y ∂(area d) := by
  rw [← integral_angLap_smul hg.reg hf, ← integral_smul]
  refine integral_congr_ae ?_
  filter_upwards [ae_area d] with y hy
  rw [hg.lap y hy, smul_eq_mul, mul_smul]

lemma eig_pair_zero (hd : 2 ≤ d) {g : X d → ℝ} (hg : IsAngEig l g)
    {m : ℕ} (hf : IsAngEig m f) (h : l ≠ m) :
    ∫ y, g y • f y ∂(area d) = 0 := by
  have e : (-angEig d l) • ∫ y, g y • f y ∂(area d) =
      (-angEig d m) • ∫ y, g y • f y ∂(area d) := by
    rw [← eig_pair_lap hg hf.reg, ← integral_smul]
    refine integral_congr_ae ?_
    filter_upwards [ae_area d] with y hy
    rw [hf.lap y hy, smul_comm]
  rw [← sub_eq_zero, ← sub_smul] at e
  refine (smul_eq_zero.mp e).resolve_left ?_
  exact sub_ne_zero.mpr (neg_injective.ne ((angEig_strictMono hd).injective.ne h))

/-- Solve (Δ + λₙ) on modes < n, returning a sum on the same modes. -/
lemma solve_low (hd : 2 ≤ d) {g : ℕ → X d → ℝ} (hg : ∀ i < n, IsAngEig i (g i)) (b : ℝ) :
    ∃ p : ℕ → X d → ℝ,
      let v y := ∑ i ∈ Finset.range n, p i y
      (∀ i < n, IsAngEig i (p i)) ∧ COn 2 v (shell d) ∧
      ∀ y ∈ shell d, angLap v y + angEig d n * v y = b * ∑ i ∈ Finset.range n, g i y := by
  let p i y := (b / (angEig d n - angEig d i)) * g i y
  have hp (i) (hi : i < n) : IsAngEig i (p i) := (hg i hi).smul _
  have h y (hy : y ∈ shell d) i (hi : i ∈ Finset.range n) :=
    (hp i (Finset.mem_range.mp hi)).reg y hy
  refine ⟨p, hp, fun y hy => .sum (h y hy), fun y hy => ?_⟩
  rw [angLap_sum (h y hy), Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi := Finset.mem_range.mp hi
  rw [(hp i hi).lap y hy, smul_eq_mul, ← add_mul, add_comm, ← sub_eq_add_neg]
  unfold p
  rw [← mul_assoc, mul_div_cancel₀ _ (sub_ne_zero.mpr (angEig_strictMono hd hi).ne')]

lemma kernel_split (hd : 2 ≤ d) (hx : x ∈ shell d) (n : ℕ) :
    ∃ g : ℕ → X d → ℝ, (∀ i < n+1, IsAngEig i (g i)) ∧
      ∀ y, kernel n x y = ∑ i ∈ Finset.range (n+1), g i y := by
  induction n with
  | zero =>
    refine ⟨fun _ _ => factor d 0, ?_, fun _ => by simp [kernel]⟩
    rintro _ h
    rw [Nat.lt_one_iff.mp h]
    exact IsAngEig.const _
  | succ n ih =>
    obtain ⟨g, hg, e⟩ := ih
    let c := angEig d (n+1)
    -- Solve (Δ + c) v = c * kernel n using the decomposition.
    obtain ⟨p, hp, hv, solve⟩ := solve_low hd hg c
    let v y := ∑ i ∈ Finset.range (n+1), p i y
    let z y := kernel (n+1) x y - v y
    have hz : IsAngEig (n+1) z := by
      refine ⟨fun _ h => (kernel_c _ _ _ h).sub (hv _ h), fun y hy => ?_⟩
      have eq : angLap v y + c * v y = c * kernel n x y := by
        rw [e]; exact solve y hy
      unfold z
      rw [angLap_sub (kernel_c _ x y hy) (hv y hy), lap_kernel hx hy, smul_eq_mul]
      linear_combination -eq
    refine ⟨fun i => if i = n+1 then z else p i, ?_, fun y => ?_⟩
    · intro i hi
      dsimp only
      split
      · subst i; exact hz
      · exact hp i (by omega)
    · dsimp only
      have e' : ∑ i ∈ Finset.range (n + 1), (if i = n+1 then z else p i) y = v y :=
        Finset.sum_congr rfl fun i hi => by rw [ite_eq_right (Finset.mem_range.mp hi).ne]
      rw [Finset.sum_range_succ, ite_eq_left rfl, e']
      exact (add_sub_cancel _ _).symm

private lemma mean_zero (hd : 2 ≤ d) (hx : x ∈ shell d)
    (hf : ContinuousOn f (shell d))
    (ho : ∀ i < n+1, ∀ g : X d → ℝ, IsAngEig i g → ∫ y, g y • f y ∂(area d) = 0) :
    mean n f x = 0 := by
  obtain ⟨g, hg, e⟩ := kernel_split hd hx n
  simp only [mean, e, Finset.sum_smul]
  rw [integral_finsetSum]
  · exact Finset.sum_eq_zero fun i hi =>
      ho i (Finset.mem_range.mp hi) _ (hg i (Finset.mem_range.mp hi))
  · exact fun i hi => integrable_area ((hg i (Finset.mem_range.mp hi)).continuousOn.smul hf)

lemma mean_zero_lt (hd : 2 ≤ d) (hx : x ∈ shell d) (hf : IsAngEig l f) (hn : n < l) :
    mean n f x = 0 :=
  mean_zero hd hx hf.continuousOn fun _ hi _ hg => eig_pair_zero hd hg hf (by omega)

lemma completeness [CompleteSpace E] (hd : 2 ≤ d) (hf : ContinuousOn f (shell d))
    (ho : ∀ (l : ℕ) (g : X d → ℝ), IsAngEig l g → ∫ y, g y • f y ∂(area d) = 0)
    (hx : x ∈ shell d) : f x = 0 :=
  tendsto_nhds_unique (mean_limit hx hf)
    (tendsto_const_nhds.congr fun _ => (mean_zero hd hx hf fun i _ => ho i).symm)

/-! ## Telescoping and reproduction -/

lemma boost_pos (hd : 2 ≤ d) (hl : l ≤ n) : 0 < boost d l n := by
  have d' : (1 : ℝ) < d := by exact_mod_cast hd
  refine Finset.prod_pos fun i hi => div_pos ?_ (sub_pos.mpr ?_)
  · have : (1 : ℝ) < n+d := d'.trans_le (le_add_of_nonneg_left (by positivity))
    positivity
  · exact Nat.cast_lt.mpr ((Finset.mem_range.mp hi).trans_le hl)

lemma boost_limit (d l : ℕ) : Tendsto (boost d l) atTop (𝓝 1) := by
  unfold boost
  conv_rhs => rw [show (1 : ℝ) = ∏ _ ∈ Finset.range l, (1 : ℝ) by simp]
  refine tendsto_finsetProd _ fun i _ => ?_
  have e := ((cast_add_limit (-i)).const_div_atTop ((d : ℝ) - 1 + i + i)).const_add 1
  rw [add_zero] at e
  apply e.congr'
  filter_upwards [eventually_gt_atTop i] with n hn
  rw [← sub_eq_add_neg]
  have h : (n : ℝ)-i ≠ 0 := (sub_pos.mpr (Nat.cast_lt.mpr hn)).ne'
  field_simp
  ring

private lemma boost_len (d l n : ℕ) :
    boost d (l+1) n = boost d l n * (((n : ℝ)+d-1+l)/(n-l)) :=
  Finset.prod_range_succ _ _

lemma boost_rec (d : ℕ) (hl : l ≤ n) :
    angEig d (n+1) * boost d l (n+1) =
      (angEig d (n+1) - angEig d l) * boost d l n := by
  induction l with
  | zero => simp [boost]
  | succ l ih =>
    rw [boost_len, boost_len d _ n, ← mul_assoc, ih (le_of_lt hl)]
    rw [angEig_sub, angEig_sub]
    push_cast
    have p : (l : ℝ) < n := Nat.cast_lt.mpr hl
    have a := (sub_pos.mpr p).ne'
    have b := (sub_pos.mpr (p.trans (lt_add_one _))).ne'
    field_simp
    ring

/-- Telescoping resolvent identity. -/
lemma telescoping (hd : 2 ≤ d) (hx : x ∈ shell d)
    (hf : COn 2 f (shell d)) (hl : l ≤ n) :
    (-(boost d l (n+1) / (angEig d (n+1) - angEig d l))) •
        mean (n+1) (fun y => angLap f y + angEig d l • f y) x =
      boost d l (n+1) • mean (n+1) f x - boost d l n • mean n f x := by
  rw [mean_shift _ _ hf, mean_lap hx hf]
  have p : angEig d (n+1) - angEig d l ≠ 0 :=
    (sub_pos.mpr (angEig_strictMono hd (Nat.lt_succ_of_le hl))).ne'
  rw [← (div_eq_iff p).mpr ((boost_rec d hl).trans (mul_comm _ _))]
  match_scalars <;> field_simp
  all_goals ring

lemma boosted_limit [CompleteSpace E] (hx : x ∈ shell d) (hf : ContinuousOn f (shell d)) (l : ℕ) :
    Tendsto (fun n => boost d l n • mean n f x) atTop (𝓝 (f x)) := by
  simpa only [one_smul] using (boost_limit d l).smul (mean_limit hx hf)

lemma reproduce [CompleteSpace E] (hd : 2 ≤ d) (hx : x ∈ shell d)
    (hf : IsAngEig l f) (hl : l ≤ n) :
    boost d l n • mean n f x = f x := by
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) (boosted_limit hx hf.continuousOn l)
  filter_upwards [eventually_ge_atTop n] with k hk
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [ih]
    symm
    rw [← sub_eq_zero, ← telescoping hd hx hf.reg (hl.trans hk)]
    apply smul_eq_zero_of_right
    refine (integral_congr_ae ?_).trans (integral_zero _ _)
    filter_upwards [ae_area d] with y hy
    rw [hf.lap y hy, neg_smul, neg_add_cancel, smul_zero]

/-! ## Monomials -/

-- Rewrite the reproducing formula using the kernel (x·y)^l instead:
-- lower terms are orthogonal.

private lemma mass_dot (hd : 2 ≤ d) (hx : x ∈ shell d) (hf : IsAngEig l f) :
    mean l f x = factor d l • ∫ y, (x ⬝ᵥ y)^l • f y ∂(area d) := by
  have hd0 := pos_dim_of_shell hx
  let c i := (-1 : ℝ)^(l-i) * (l.choose i : ℝ) * (factor d l / factor d i)
  have cl : c l = 1 := by simp [c, (factor_pos hd0 l).ne']
  have expn (y : X d) :
      factor d l * (x ⬝ᵥ y)^l =
      ∑ i ∈ Finset.range (l+1), c i * kernel i x y := by
    conv_lhs => rw [show x ⬝ᵥ y = 1 + x ⬝ᵥ y + -1 by ring, add_pow]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [kernel]
    dsimp only [c]
    rw [← mul_assoc _ (factor d i), mul_assoc _ _ (factor d i),
      div_mul_cancel₀ _ (factor_pos hd0 i).ne']
    ring
  have e : ∑ i ∈ Finset.range (l+1), c i • mean i f x = mean l f x := by
    rw [Finset.sum_range_succ, cl, one_smul]
    rw [Finset.sum_eq_zero (fun i hi => by
      rw [mean_zero_lt hd hx hf (Finset.mem_range.mp hi), smul_zero]), zero_add]
  rw [← integral_smul, ← e]
  symm
  refine (HasIntegral.congr
    (HasIntegral.sum fun i _ => (mean_int i x hf.continuousOn).smul (c i)) ?_).eq
  filter_upwards with y
  simp only [smul_smul]
  rw [expn, Finset.sum_smul]

lemma eig_solid_eq [CompleteSpace E] (hd : 2 ≤ d) (hx : x ∈ shell d)
    (hf : IsAngEig l f) :
    solidExt l f x = f x := by
  rw [solidExt, mul_smul, ← mass_dot hd hx hf]
  exact reproduce hd hx hf le_rfl

private def monoTerm (w : Fin l → Fin d) (x : X d) : ℝ := ∏ i, x (w i)

private lemma mono_smooth (w : Fin l → Fin d) : ContDiff ℝ ⊤ (monoTerm w) := by
  unfold monoTerm; fun_prop

private lemma solid_sum (l : ℕ) (hf : ContinuousOn f (shell d)) :
    ∃ c : (Fin l → Fin d) → E,
      ∀ x, solidExt l f x = ∑ w, monoTerm w x • c w := by
  let B := boost d l l * factor d l
  refine ⟨fun w => B • ∫ y, monoTerm w y • f y ∂(area d), fun x => ?_⟩
  simp only [smul_comm _ B, ← Finset.smul_sum, solidExt]
  refine congrArg (B • ·) ?_
  have h (w : Fin l → Fin d) : Integrable (fun y => monoTerm w y • f y) (area d) :=
    integrable_area ((mono_smooth w).continuous.continuousOn.smul hf)
  refine (HasIntegral.congr
    (HasIntegral.sum fun w _ => (h w).hasIntegral.smul (monoTerm w x)) ?_).eq
  filter_upwards with y
  have e : (x ⬝ᵥ y)^l = ∑ w : Fin l → Fin d, monoTerm w x * monoTerm w y := by
    simpa only [dotProduct, monoTerm, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_mul_distrib] using Fintype.prod_sum (fun (_ : Fin l) i => x i * y i)
  simp only [e, Finset.sum_smul, smul_smul]

lemma smooth_solid (l : ℕ) (hf : ContinuousOn f (shell d)) :
    ContDiff ℝ ⊤ (solidExt l f) := by
  obtain ⟨c, e⟩ := solid_sum l hf
  rw [funext e]
  exact ContDiff.sum fun w _ => (mono_smooth w).smul contDiff_const

/-! ## Finite interpolation -/

private def restricted (d l : ℕ) : Submodule ℝ ((shell d) → ℝ) where
  carrier := {f | ∃ g : X d → ℝ, IsAngEig l g ∧ ∀ x : shell d, g x = f x}
  zero_mem' := ⟨_, IsAngEig.zero, fun _ => rfl⟩
  add_mem' := by
    rintro f f' ⟨_, h, e⟩ ⟨_, h', e'⟩
    exact ⟨_, h.add h', fun x => congrArg₂ _ (e x) (e' x)⟩
  smul_mem' := by
    rintro c f ⟨_, h, e⟩
    exact ⟨_, h.smul c, fun x => congrArg _ (e x)⟩

private lemma finite_restricted (hd : 2 ≤ d) (l : ℕ) :
    FiniteDimensional ℝ (restricted d l) := by
  let A : ((Fin l → Fin d) → ℝ) →ₗ[ℝ] ((shell d) → ℝ) := {
    toFun c x := ∑ w, monoTerm w x • c w
    map_add' := fun _ _ => by ext; simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
    map_smul' := fun r _ => by
      ext; simp only [Pi.smul_apply, RingHom.id_apply, smul_comm _ r, Finset.smul_sum]
  }
  have h : restricted d l ≤ LinearMap.range A := by
    rintro f ⟨g, hg, e⟩
    obtain ⟨c, hc⟩ := solid_sum l hg.continuousOn
    exact ⟨c, funext fun x => (hc x).symm.trans ((eig_solid_eq hd x.2 hg).trans (e x))⟩
  exact FiniteDimensional.of_injective (Submodule.inclusion h) (Submodule.inclusion_injective h)

/-- In finite dimensions, any collection of linear tests can be reduced to
a finite subcollection. -/
lemma finite_tests {α V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (v : α → V →ₗ[ℝ] ℝ) :
    ∃ s : Finset α, ∀ f, (∀ y ∈ s, v y f = 0) → ∀ y, v y f = 0 := by
  classical
  let K (s : Finset α) := ⨅ y ∈ s, LinearMap.ker (v y)
  obtain ⟨s, -, minimal⟩ := (InvImage.wf
    (fun s => Module.finrank ℝ (K s)) wellFounded_lt).has_min Set.univ ⟨∅, Set.mem_univ _⟩
  have ks (y : α) : K s ≤ LinearMap.ker (v y) := by
    have sub : K (insert y s) ≤ K s :=
      le_iInf₂ fun _ h => iInf₂_le _ (Finset.mem_insert_of_mem h)
    have e := Submodule.eq_of_le_of_finrank_le sub
      (le_of_not_gt (minimal _ (Set.mem_univ _)))
    rw [← e]
    exact iInf₂_le _ (Finset.mem_insert_self ..)
  refine ⟨s, fun f h y => LinearMap.mem_ker.mp (ks y ?_)⟩
  simpa only [K, Submodule.mem_iInf, LinearMap.mem_ker]

private lemma interp {α : Type} (W : Submodule ℝ (α → ℝ)) [FiniteDimensional ℝ W] :
    ∃ (n : ℕ) (x : Fin n → α) (g : Fin n → W),
      ∀ f : W, ∀ y, ∑ i, (g i).1 y * f.1 (x i) = f.1 y := by
  let v (y : α) : W →ₗ[ℝ] ℝ := (LinearMap.proj y).comp W.subtype
  obtain ⟨s, hs⟩ := finite_tests v
  let x : Fin s.card → α := fun i => s.equivFin.symm i
  let sample := LinearMap.pi fun i => v (x i)
  have inj : LinearMap.ker sample = ⊥ := by
    refine eq_bot_iff.mpr fun f hf => ?_
    change f = 0
    refine Subtype.ext (funext (hs f ?_))
    intro y hy
    obtain ⟨i, hi⟩ := s.equivFin.symm.surjective ⟨y, hy⟩
    rw [← show x i = y from congrArg Subtype.val hi]
    exact congrFun (LinearMap.mem_ker.mp hf) i
  -- A left inverse to sampling gives the interpolating functions.
  obtain ⟨L, hL⟩ := sample.exists_leftInverse_of_injective inj
  refine ⟨_, x, fun i => L (axis _ i), fun f y => ?_⟩
  have t : v y (L (sample f)) = v y f :=
    congrArg (v y) (DFunLike.congr_fun hL f)
  rw [← X.sum_axis (sample f), map_sum, map_sum] at t
  simp only [map_smul, smul_eq_mul] at t
  refine (Finset.sum_congr rfl fun i _ => mul_comm _ _).trans t

lemma samples (hd : 2 ≤ d) (l : ℕ) :
    ∃ (n : ℕ) (x : Fin n → X d) (g : Fin n → X d → ℝ),
      (∀ i, x i ∈ shell d) ∧ (∀ i, IsAngEig l (g i)) ∧
      ∀ {V : Type} [AddCommGroup V] [Module ℝ V] {f : X d → V}, IsHarm l f →
        ∀ y ∈ shell d, ∑ i, g i y • f (x i) = f y := by
  have := finite_restricted hd l
  obtain ⟨n, x, G, h⟩ := interp (restricted d l)
  choose g ge gv using show ∀ i, ∃ z : X d → ℝ, IsAngEig l z ∧
    ∀ y : shell d, z y = (G i).1 y from fun i => (G i).2
  refine ⟨n, fun i => x i, g, fun i => (x i).2, ge, ?_⟩
  intro V _ _ f hf y hy
  -- Test the interpolation relation (samples together with y).
  have xmem (i : Fin (n+1)) : Fin.cons (α := fun _ => X d) y (fun i => (x i).1) i ∈ shell d := by
    cases i using Fin.cases
    · exact hy
    · rw [Fin.cons_succ]
      exact (x _).2
  have z := hf Finset.univ _ (Fin.cons (-1) (fun i => g i y)) (fun i _ => xmem i)
  simp only [Fin.sum_univ_succ, Fin.cons_succ, Fin.cons_zero, neg_one_smul,
    neg_add_eq_zero] at z
  symm
  refine z fun v hv => ?_
  have t := h ⟨fun q => v q, v, hv, fun _ => rfl⟩ ⟨y, hy⟩
  simp only [← gv] at t
  exact t.symm

/-! ## Sobolev estimate via the kernel recurrence

Telescoping means: mean₀ bounded by L² of function, successive
differences by L² of Laplacian times sizeₙ / angEigₙ (`mean_lap`,
`mean_norm`). Here sizeₙ is sqrt of the max of the kernel; by
`factor_rec` it grows at most as n^(3/4) when 2 ≤ d ≤ 4. For the
resulting summability we just give an explicit supersolution
(`tailCost`).
-/

private def size (d n : ℕ) := √(factor d n * 2^n)

private lemma size_pos (hd : 0 < d) (n : ℕ) : 0 < size d n :=
  Real.sqrt_pos.2 (mul_pos (factor_pos hd n) (by positivity))

private lemma size_sq (hd : 0 < d) (n : ℕ) : (size d n)^2 = factor d n * 2^n :=
  Real.sq_sqrt (mul_nonneg (factor_pos hd n).le (by positivity))

private lemma mean_norm (hx : x ∈ shell d) (hf : ContinuousOn f (shell d)) (n : ℕ) :
    ‖mean n f x‖ ≤ size d n * √(∫ y, ‖f y‖^2 ∂(area d)) := by
  have hd := pos_dim_of_shell hx
  let m := ‖mean n f x‖
  let q := size d n
  have qm := size_pos hd n
  apply le_of_sq_le_sq _ (mul_nonneg qm.le (Real.sqrt_nonneg _))
  rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  -- Jensen with the kernel as probability density:
  -- m² ≤ mean ‖f‖² ≤ q² ∫ ‖f‖². Linearize with 2*m.
  suffices 2*m*m ≤ q^2 * (∫ y, ‖f y‖^2 ∂(area d)) + m^2 by
    change m^2 ≤ q^2 * _
    linear_combination this
  have i := mean_int n x hf
  refine (mul_le_mul_of_nonneg_left i.norm_le (mul_nonneg (by norm_num) (norm_nonneg _))).trans ?_
  have l := i.int.norm.hasIntegral.smul (2*m)
  have u := ((integrable_area (hf.norm.pow 2)).hasIntegral.smul (q^2)).add
    ((kernel_int hx n).smul (m^2))
  rw [smul_eq_mul, smul_eq_mul, mul_one] at u
  rw [smul_eq_mul] at l
  simp only [Pi.pow_apply] at u
  rw [← u.eq, ← l.eq]
  refine integral_mono_ae l.int u.int ?_
  filter_upwards [ae_area d] with y hy
  have hk := kernel_nonneg hx hy n
  have hk' : kernel n x y ≤ q^2 := (kernel_le hx hy n).trans_eq (size_sq hd n).symm
  simp only [smul_eq_mul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hk]
  linear_combination
    (mul_nonneg hk (sq_nonneg (‖f y‖ - m))) + (mul_le_mul_of_nonneg_right hk' (sq_nonneg ‖f y‖))

private lemma size_shift (hd : 2 ≤ d) (hd' : d ≤ 4) (n : ℕ) :
    ((n : ℝ)+1) * (size d (n+1) - size d n) ≤ 3/4 * size d n := by
  let w := (2 : ℝ)*n + d - 1
  have hn : 0 ≤ (n : ℝ) := by positivity
  have d1 : (1 : ℝ) < d := by exact_mod_cast hd
  have d4 : (d : ℝ) ≤ 4 := by exact_mod_cast hd'
  have d0 : 0 < d := by omega
  have wp : 0 < w := by dsimp [w]; linarith only [hn, d1]
  let a := size d n
  let b := size d (n+1)
  have ap : 0 < a := size_pos d0 n
  have e : w * b^2 = (w+d-1) * a^2 := by
    dsimp [a, b, w]
    rw [size_sq d0, size_sq d0, pow_succ]
    linear_combination 2^n*2 * factor_rec d0 n
  have m : (n+1) * ((d : ℝ)-1) ≤ 3/2 * w := by
    dsimp [w]
    linear_combination (mul_le_mul_of_nonneg_left d4 hn) + d1.le/2
  -- Tangent inequality for sqrt: b-a ≤ (b²-a²)/(2a).
  change ((n : ℝ)+1) * (b-a) ≤ 3/4 * a
  apply le_of_mul_le_mul_right _ (show 0 < 2*w*a by positivity)
  linear_combination
    (n+1)*w * (sq_nonneg (b-a)) + (n+1) * e + a^2 * m

private def tailCost (d n : ℕ) := 4 * size d (n+1) / (n+1)

private lemma tail_nonneg (hd : 0 < d) (n : ℕ) : 0 ≤ tailCost d n := by
  have := size_pos hd (n+1)
  unfold tailCost; positivity

private lemma tail_step (hd : 2 ≤ d) (hd' : d ≤ 4) (n : ℕ) :
    size d (n+1) / angEig d (n+1) ≤ tailCost d n - tailCost d (n+1) := by
  have low : ((n : ℝ)+1)^2 ≤ angEig d (n+1) := by
    unfold angEig
    push_cast
    have l : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linear_combination (n+1)*l
  have hs := size_pos (d := d) (by omega) (n+1)
  have p := size_shift hd hd' (n+1)
  refine (div_le_div_of_nonneg_left hs.le (by positivity) low).trans ?_
  unfold tailCost
  push_cast at p ⊢
  rw [sq, div_mul_eq_div_div, le_sub_comm, ← sub_div, sub_div' (by positivity), ← div_mul_eq_div_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < (n : ℝ)+2 by positivity)
  linear_combination 4*(n+1)^2 * p + (2*n+1) * hs.le

/-- Telescoping a sequence of approximations with a step budget. -/
lemma tail_bound {G : Type*} [SeminormedAddCommGroup G]
    {u : ℕ → G} {x} (h : Tendsto u atTop (𝓝 x)) (c : ℕ → ℝ) (hc : ∀ n, 0 ≤ c n)
    (hs : ∀ n, ‖u n - u (n+1)‖ ≤ c n - c (n+1)) :
    ‖u 0 - x‖ ≤ c 0 := by
  simp only [← dist_eq_norm] at hs ⊢
  refine le_of_tendsto' (tendsto_const_nhds.dist h) fun n =>
    (dist_le_range_sum_of_dist_le n fun {k} _ => hs k).trans ?_
  rw [Finset.sum_range_sub']
  exact sub_le_self _ (hc _)

lemma kernel_sobolev (hd : 2 ≤ d) (hd' : d ≤ 4) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
        {f : X d → V}, COn 2 f (shell d) →
        ∀ x ∈ shell d, ‖f x‖ ^ 2 ≤ C * ∫ y, ‖f y‖ ^ 2 + ‖angLap f y‖ ^ 2 ∂(area d) := by
  have hd0 : 0 < d := by omega
  let C := size d 0 + tailCost d 0
  have cp : 0 < C := add_pos_of_pos_of_nonneg (size_pos hd0 _) (tail_nonneg hd0 _)
  refine ⟨C^2, by positivity, ?_⟩
  intro V _ _ _ f hf x hx
  have hl := (hf.angLap (l := 0) le_rfl).continuousOn
  rw [integral_add]
  case hf => exact integrable_area (hf.continuousOn.norm.pow 2)
  case hg => exact integrable_area (hl.norm.pow 2)
  let A := ∫ y, ‖f y‖ ^ 2 ∂(area d)
  let B := ∫ y, ‖angLap f y‖ ^ 2 ∂(area d)
  let r := √(A+B)
  have ap : 0 ≤ A := by unfold A; positivity
  have bp : 0 ≤ B := by unfold B; positivity
  have rp : 0 ≤ r := Real.sqrt_nonneg _
  rw [← Real.sq_sqrt (add_nonneg ap bp), ← mul_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ((norm_le_norm_add_norm_sub (mean 0 f x) _).trans ?_) _
  unfold C
  rw [add_mul]
  apply add_le_add
  · exact (mean_norm hx hf.continuousOn 0).trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (le_add_of_nonneg_right bp)) (size_pos hd0 _).le)
  · refine tail_bound (mean_limit hx hf.continuousOn) (fun n => tailCost d n * r)
      (fun n => mul_nonneg (tail_nonneg hd0 n) rp) fun n => ?_
    rw [← sub_mul]
    have h := mean_norm hx hl (n+1)
    have ep := angEig_pos hd (Nat.succ_pos n)
    rw [mean_lap hx hf, norm_smul, Real.norm_eq_abs, abs_of_pos ep] at h
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (tail_step hd hd' n) rp)
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀' ep).mpr (h.trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (le_add_of_nonneg_left ap)) (size_pos hd0 _).le))

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Harm
