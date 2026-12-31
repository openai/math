module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.SpectralCounts
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Spectral.Split
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.ProfileClasses
import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Spectral.Real

open scoped OAI.Analysis.NormEstimates


/-!
# Spectrum of one return (Lemma 7.3)

Compact perturbation of a contraction; spectral dichotomy; counting
and its invariance using continuous-time transport.
-/

public noncomputable section
namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Spectral
open scoped Analysis.NormEstimates.FastNormed Analysis.VectorCalculus.FastVector
  Analysis.HeatKernel.FastLp Analysis.Fourier.WeightedSobolev.FastSob FastSpace
open Real (exp log)

/-!
## Transport of the spectrum

Use the semigroup of maps `closedReturn s Q` (even when not a return).
For a pose and its image after such a step, the step derivative transports
the high spectral space. In fact, it intertwines the two monodromies;
furthermore we can complete the step to an iterate of the first return,
and in the opposite order get an iterate of the second.
-/

section

variable {y z : E} {D s t : ℝ} {g g' Q : O3}

section
variable [SpaceTheory]

theorem close_fix (h : Returns y D g) : closedReturn D g y = y := by
  rw [closedReturn, h.2, rotate_inv_rotate]

theorem close_one (t : ℝ) : closedReturn t 1 = F t := by
  ext1
  rw [closedReturn, inv_one, rotate_one]

variable [FlowTheory]

theorem close_pose (hy : IsReturning y) (s : ℝ) (Q : O3) :
    IsReturning (closedReturn s Q y) :=
  (hy.shift s).rotated _

theorem close_add (hs : 0 ≤ s) (ht : 0 ≤ t) (Q R : O3) (x : E) :
    closedReturn (s + t) (Q * R) x = closedReturn t R (closedReturn s Q x) := by
  unfold closedReturn
  rw [F_add hs ht, F_rotate ht, rotate_rotate, mul_inv_rev]
end

variable [FlowTheory]

theorem close_analytic (hs : Regular s y) (Q : O3) :
    AnalyticAt ℝ (closedReturn s Q) y :=
  ((rotate Q⁻¹).analyticAt _).comp hs.analyticAt

theorem monodromy_eq (hs : Regular s y) (Q : O3) :
    monodromy y s Q = rotate Q⁻¹ ∘L fderiv ℝ (F s) y :=
  ((rotate Q⁻¹).hasFDerivAt.comp _ hs.analyticAt.differentiableAt.hasFDerivAt).fderiv

theorem monodromy_physical (hs : Regular s y) (Q : O3) :
    monodromy y s Q =
      (rotate Q⁻¹ ∘L dilate (Real.exp (-s))) ∘L fderiv ℝ (S (elapsed s)) y := by
  let L := rotate Q⁻¹ ∘L dilate (Real.exp (-s))
  have hc : closedReturn s Q = L ∘ S (elapsed s) :=
    funext fun x => by rw [closedReturn, F_of_nonneg hs.1]; rfl
  rw [monodromy, hc]
  exact (L.hasFDerivAt.comp _ (FlowTheory.analytic_S hs.2).differentiableAt.hasFDerivAt).fderiv

variable [SpaceTheory]

theorem monodromy_add (hy : IsReturning y) (hs : 0 ≤ s) (ht : 0 ≤ t) (Q R : O3) :
    monodromy y (s + t) (Q * R) =
      monodromy (closedReturn s Q y) t R * monodromy y s Q := by
  have a := (close_analytic (hy.regular _ hs) Q).differentiableAt
  have b := (close_analytic ((close_pose hy s Q).regular _ ht) R).differentiableAt
  have he : closedReturn (s + t) (Q * R) = closedReturn t R ∘ closedReturn s Q :=
    funext (close_add hs ht Q R)
  rw [monodromy, he]
  exact fderiv_comp _ b a

omit [FlowTheory] [SpaceTheory] in
private theorem nonneg (h : Returns y D g) (n : ℕ) : 0 ≤ n * D :=
  mul_nonneg (Nat.cast_nonneg _) h.1.le

theorem close_pow (h : Returns y D g) (n : ℕ) :
    closedReturn (n * D) (g ^ n) y = y := by
  induction n with
  | zero => simp [close_one]
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, pow_succ, close_add (nonneg h n) h.1.le,
      ih, close_fix h]

theorem monodromy_pow (hy : IsReturning y) (h : Returns y D g) (n : ℕ) :
    monodromy y (n * D) (g ^ n) = monodromy y D g ^ n := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_mul, pow_zero, pow_zero, monodromy, close_one,
      show F 0 = id from funext F_zero, fderiv_id]
    rfl
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, pow_succ, monodromy_add hy (nonneg h n) h.1.le,
      close_pow h, ih, pow_succ']

/-- Step derivative identifies the high spaces. -/
theorem transport (hy : IsReturning y) (h : Returns y D g) (h' : Returns z D g')
    (hs : 0 ≤ s) (hz : closedReturn s Q y = z) (hq : g * Q = Q * g')
    {k : Cut} (d : Split (monodromy y D g) k) (d' : Split (monodromy z D g') k) :
    Set.BijOn (monodromy y s Q) d.Z d'.Z := by
  -- intertwining
  have ha := monodromy_add hy h.1.le hs g Q
  rw [close_fix h, add_comm, hq, monodromy_add hy hs h.1.le, hz] at ha
  -- completion
  obtain ⟨n, hn⟩ := exists_nat_gt (s / D)
  let t := n * D - s
  let R := Q⁻¹ * g ^ n
  have ht : 0 ≤ t := sub_nonneg.mpr ((div_lt_iff₀ h.1).mp hn).le
  have hs' : s + t = n * D := add_sub_cancel _ _
  have hr : Q * R = g ^ n := mul_inv_cancel_left _ _
  have hr' : R * Q = g' ^ n := by
    have he : g' = Q⁻¹ * g * Q⁻¹⁻¹ := by rw [inv_inv, mul_assoc, hq, inv_mul_cancel_left]
    rw [he, conj_pow, inv_inv]
  have hc : closedReturn t R z = y := by
    rw [← hz, ← close_add hs ht, hs', hr, close_pow h]
  refine d.bijOn_Z d' (DFunLike.congr_fun ha.symm) n (monodromy z t R) ?_ ?_
  · have he := monodromy_add hy hs ht Q R
    rw [hz, hs', hr, monodromy_pow hy h] at he
    exact DFunLike.congr_fun he.symm
  · have hz' : IsReturning z := hz ▸ close_pose hy s Q
    have he := monodromy_add hz' ht hs R Q
    rw [hc, add_comm, hs', hr', monodromy_pow hz' h'] at he
    exact DFunLike.congr_fun he.symm

theorem transport_F (hy : IsReturning y) (h : Returns y D g)
    (hs : 0 ≤ s) {k : Cut} (d : Split (monodromy y D g) k)
    (d' : Split (monodromy (F s y) D g) k) :
    Set.BijOn (fderiv ℝ (F s) y) d.Z d'.Z := by
  have hb := transport hy h (h.shift hy s) hs (Q := 1) (by rw [close_one]) (by simp) d d'
  rwa [monodromy, close_one] at hb

/-! ## Two-sided orbit -/

/-- Explicit two-sided orbit. -/
@[expose] def orbitAt (y : E) (g : O3) (p : O3 × ℝ) (j : ℤ) :=
  rotate ((g ^ j)⁻¹ * p.1 * g ^ j) (F p.2 y)

omit [FlowTheory] [SpaceTheory] in
theorem orbit_zero (y : E) (g : O3) (p : O3 × ℝ) :
    orbitAt y g p 0 = rotate p.1 (F p.2 y) := by simp [orbitAt]

theorem orbit_step (hy : IsReturning y) (h : Returns y D g)
    (p : O3 × ℝ) (j : ℤ) :
    closedReturn D g (orbitAt y g p j) = orbitAt y g p (j+1) := by
  unfold closedReturn orbitAt
  rw [F_rotate h.1.le, (h.shift hy p.2).2, rotate_rotate, rotate_rotate, zpow_add, zpow_one,
    mul_inv_rev]
  simp only [mul_assoc]
end

/-!
## The low subspace via continuous evolution

Growth or decay bounds for a monodromy are equivalent to bounds
along the full positive scale flow. Thus the low subspace is intrinsic:
for the all cut, exponentially decaying directions; for the plus cut,
directions growing at most subexponentially.
-/

section

variable {y : E} {D t : ℝ} {g : O3} {k : Cut}

/-- Continuous exponential growth bound on a direction. -/
@[expose] def ScaleRate (y x : E) (a : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → ‖fderiv ℝ (F t) y x‖ ≤ C * exp (a * t)

@[expose] def ScaleSlow (k : Cut) (y x : E) : Prop :=
  match k with
  | .all => ∃ a < 0, ScaleRate y x a
  | .plus => ∀ a : ℝ, 0 < a → ScaleRate y x a

theorem period_split (hD : 0 < D) (ht : 0 ≤ t) :
    ∃ n : ℕ, ∃ s ∈ Set.Icc 0 D, t = n * D + s := by
  have h₁ := (le_div_iff₀ hD).mp (Nat.floor_le (div_nonneg ht hD.le))
  have h₂ := (div_lt_iff₀ hD).mp (Nat.lt_floor_add_one (t / D))
  rw [add_mul, one_mul] at h₂
  exact ⟨_, _, ⟨sub_nonneg.mpr h₁, sub_le_iff_le_add'.mpr h₂.le⟩, (add_sub_cancel _ _).symm⟩

theorem period_exp (a D s : ℝ) (n : ℕ) :
    exp (a * (n * D + s)) = exp (a * D) ^ n * exp (a * s) := by
  rw [mul_add, mul_left_comm a (n : ℝ), Real.exp_add, Real.exp_nat_mul]

variable [SpaceTheory] [FlowTheory]

private theorem norm_monodromy (hy : IsReturning y) (ht : 0 ≤ t) (Q : O3) (x : E) :
    ‖fderiv ℝ (F t) y x‖ = ‖monodromy y t Q x‖ := by
  rw [monodromy_eq (hy.regular _ ht), ContinuousLinearMap.comp_apply, norm_rotate]

theorem scale_rate_iff (hy : IsReturning y) (h : Returns y D g) (x : E) (a : ℝ) :
    ScaleRate y x a ↔ Rate (fun n => (monodromy y D g ^ n) x) (exp (a * D)) := by
  have hnn (n : ℕ) : 0 ≤ n * D := mul_nonneg (Nat.cast_nonneg _) h.1.le
  constructor
  · rintro ⟨C, hC, hb⟩
    refine ⟨C, hC, fun n => ?_⟩
    specialize hb _ (hnn n)
    rw [norm_monodromy hy (hnn n) (g ^ n), monodromy_pow hy h, mul_left_comm a (n : ℝ),
      Real.exp_nat_mul] at hb
    exact hb
  · rintro ⟨C, hC, hb⟩
    obtain ⟨K, _, hu, hk⟩ := (hy.regular _ h.1.le).lipschitz_F
    refine ⟨K * C * exp (|a| * D), by positivity, fun t ht => ?_⟩
    obtain ⟨n, s, hs, rfl⟩ := period_split h.1 ht
    rw [norm_monodromy hy ht (g ^ n * 1), monodromy_add hy (hnn n) hs.1,
      close_pow h, monodromy_pow hy h, mul_apply_eq_comp, ← norm_monodromy hy hs.1]
    have hd := norm_fderiv_le_of_lipschitzOn ℝ hu (hk s hs).2
    refine ((fderiv ℝ (F s) y).le_opNorm _).trans
      ((mul_le_mul hd (hb n) (norm_nonneg _) (by positivity)).trans ?_)
    rw [← mul_assoc, mul_assoc ((K : ℝ) * C), ← Real.exp_add, ← Real.exp_nat_mul]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    rw [mul_add, mul_left_comm a, add_left_comm, le_add_iff_nonneg_right]
    rw [← neg_le_iff_add_nonneg, ← neg_mul]
    exact mul_le_mul (neg_le_abs a) hs.2 hs.1 (abs_nonneg _)

theorem low_intrinsic (hy : IsReturning y) (h : Returns y D g)
    (d : Split (monodromy y D g) k) (x : E) :
    x ∈ d.S ↔ ScaleSlow k y x := by
  rw [d.mem_S_iff]
  cases k
  · constructor
    · rintro ⟨r, hr, hr', hb⟩
      refine ⟨log r / D, div_neg_of_neg_of_pos (Real.log_neg hr hr') h.1, ?_⟩
      rwa [scale_rate_iff hy h, div_mul_cancel₀ _ h.1.ne', Real.exp_log hr]
    · rintro ⟨a, ha, hb⟩
      exact ⟨_, Real.exp_pos _, Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos ha h.1),
        (scale_rate_iff hy h _ _).mp hb⟩
  · constructor
    · exact fun hb a ha => (scale_rate_iff hy h x a).mpr
        (hb _ (Real.one_lt_exp_iff.mpr (mul_pos ha h.1)))
    · intro hb r hr
      specialize hb _ (div_pos (Real.log_pos hr) h.1)
      rwa [scale_rate_iff hy h, div_mul_cancel₀ _ h.1.ne',
        Real.exp_log (zero_lt_one.trans hr)] at hb

theorem same_rank (hy : IsReturning y) {D' : ℝ} {g' : O3}
    (h : Returns y D g) (d : Split (monodromy y D g) k)
    (h' : Returns y D' g') (d' : Split (monodromy y D' g') k) : d.rank = d'.rank := by
  have he : d.S = d'.S :=
    SetLike.ext fun x => (low_intrinsic hy h d x).trans (low_intrinsic hy h' d' x).symm
  rw [d.rank_eq_codim, d'.rank_eq_codim, he]
end

/-!
## Splitting and invariance

Find a dichotomy, for either cut. The high projection complexifies to one
onto the sum of high generalized eigenspaces. Its rank is the eigenvalue
count for the monodromy; by transport and the continuous-time criterion,
this is independent of choices and agrees with `ProfileClass.spectralCount`.
-/

variable [SpaceTheory] [FlowTheory] {y : E} {D : ℝ} {g : O3}

/-- Compact perturbation of rotated dilated heat. -/
theorem qc (hy : IsReturning y) (h : Returns y D g) :
    ∃ H, ‖H‖ ≤ exp (-D) ^ (1/4 : ℝ) ∧ IsCompactOperator ⇑(monodromy y D g - H) := by
  have ht := hy.regular _ h.1.le
  have he := elapsed_pos.mpr h.1
  let L := rotate g⁻¹ ∘L dilate (exp (-D))
  have hm := monodromy_physical ht g
  have hl : ‖L‖ ≤ exp (-D) ^ (1/4 : ℝ) := by
    refine L.opNorm_le_bound (by positivity) (fun x => ?_)
    simp only [L, ContinuousLinearMap.comp_apply, norm_rotate, norm_dilate (Real.exp_pos _).le,
      le_refl]
  refine ⟨L * heatE (elapsed D), ?_, ?_⟩
  · exact (norm_mul_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (SpaceTheory.norm_heatE_le_one he.le)).trans hl)
  · rw [hm]
    change IsCompactOperator ⇑(L * _ - L * _)
    rw [← mul_sub]
    exact (FlowTheory.compact_fderiv he ht.2).clm_comp L

theorem split_return (hy : IsReturning y) (h : Returns y D g) (k : Cut) :
    Nonempty (Split (monodromy y D g) k) ∧ CountFinite (monodromy y D g) k ∧
    ∀ d : Split (monodromy y D g) k,
      (cx d.P).range = highSpace (cx (monodromy y D g)) k ∧
      d.rank = count (monodromy y D g) k := by
  obtain ⟨_, hh, hc⟩ := qc hy h
  have hr : exp (-D) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos h.1)
  exact split_real (hh.trans_lt (Real.rpow_lt_one (Real.exp_pos _).le hr (by norm_num))) hc k

variable {P : ProfileClass}

/-- Count independence. -/
theorem count_return (hy : y ∈ P.poses) (h : Returns y D g) (k : Cut) :
    count (monodromy y D g) k = P.spectralCount k := by
  obtain ⟨z, hz, D', g', h', e⟩ : ∃ z ∈ P.poses, ∃ D' g', Returns z D' g' ∧
      count (monodromy z D' g') k = P.spectralCount k :=
    Classical.epsilon_spec (p := fun n => ∃ z ∈ P.poses, ∃ D' g', Returns z D' g' ∧
      count (monodromy z D' g') k = n) ⟨_, y, hy, D, g, h, rfl⟩
  obtain ⟨R, s, hs, hstep⟩ := P.relate_period hy h hz
  have hy' := P.returning hy
  have hz' := P.returning hz
  have hr : Returns z D (R*g*R⁻¹) :=
    hstep ▸ (h.shift hy' s).rotated (hy'.shift s) R
  obtain ⟨⟨d⟩, _, hd⟩ := split_return hy' h k
  obtain ⟨⟨d'⟩, _, hd'⟩ := split_return hz' h' k
  obtain ⟨w⟩ := (split_return hz' hr k).1
  have hm := transport hy' h hr hs.1 (Q := R⁻¹)
    (by rwa [closedReturn, inv_inv]) (by simp [mul_assoc]) d w
  rw [← e, ← (hd d).2, ← (hd' d').2, d.rank_eq_of_bijOn w hm]
  exact same_rank hz' hr w h' d'

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Spectral
