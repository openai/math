module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Dipole.Statement
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Dipole.Potential
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Dipole.Move
import Mathlib.Analysis.Complex.RemovableSingularity


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Dipole
open Ad.RS Set Metric Filter Topology

/-! ## Taylor polynomial and factored remainder -/

section Factor

def head (f : ℂ → ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  ∑ i ∈ Finset.range n, (taylor 0 f).coeff i * z^i

private lemma split_step {s : Set ℂ} {f : ℂ → ℂ} (hs : 0 ∈ s)
    (hf : AnalyticOnNhd ℂ f s) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g s ∧ (∀ z, f z = f 0 + z * g z) ∧
      ∀ n, (taylor 0 f).coeff (n+1) = (taylor 0 g).coeff n := by
  let g := dslope f 0
  have hg : AnalyticOnNhd ℂ g s := by
    have ho := isOpen_analyticAt ℂ f
    have hd := (Complex.differentiableOn_dslope (ho.mem_nhds (hf _ hs))).mpr
      (AnalyticOnNhd.differentiableOn (f:=f) (fun _ h ↦ h))
    exact (hd.analyticOnNhd ho).mono hf
  have he (z) : f z = f 0 + z * g z := by
    have : z * g z = f z - f 0 := by simpa [smul_eq_mul] using sub_smul_dslope f 0 z
    rw [this]; ring
  refine ⟨g, hg, he, fun n ↦ ?_⟩
  have ha := hg _ hs
  have t : taylor 0 f = PowerSeries.C (f 0) + PowerSeries.X * taylor 0 g := by
    conv_lhs => rw [show f = (fun _ ↦ f 0) + id * g from funext he]
    rw [taylor_add analyticAt_const (analyticAt_id.mul ha), taylor_const,
      taylor_mul analyticAt_id ha, taylor_id, map_zero, zero_add]
  simp [t, PowerSeries.coeff_succ_X_mul]

lemma split_remainder {s : Set ℂ} (hs : 0 ∈ s) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f s) (n : ℕ) :
    ∃ L, AnalyticOnNhd ℂ L s ∧ ∀ z, f z = head f n z + z^n * L z := by
  induction n generalizing f with
  | zero => exact ⟨f,hf,by simp [head]⟩
  | succ n ih =>
    obtain ⟨g,hg,e,c⟩ := split_step hs hf
    obtain ⟨L,hL,eg⟩ := ih hg
    refine ⟨L,hL,fun z ↦ ?_⟩
    have t : head f (n+1) z = head g n z * z + f 0 := by
      unfold head
      rw [Finset.sum_range_succ']
      simp_rw [c, pow_succ, ← mul_assoc, ← Finset.sum_mul]
      simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    rw [e z, eg z, t]
    ring

lemma head_bound {f : ℂ → ℂ} {s : ℕ} {J : ℝ}
    (h : ∀ i ≤ s, ‖(taylor 0 f).coeff i‖ ≤ J)
    {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖head f (s+1) z‖ ≤ (s+1 : ℝ)*J := by
  unfold head
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ Finset.range (s+1), J := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg _) hz)).trans (h i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
    _ = _ := by simp

lemma scaled_norm {r : ℝ} (hr : 0 ≤ r) (z : ℂ) : ‖(r : ℂ)*z‖ = r*‖z‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr]

lemma scaled_le {r : ℝ} (hr : 0 ≤ r) {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖(r : ℂ)*z‖ ≤ r := by
  rw [scaled_norm hr]
  exact mul_le_of_le_one_right hr hz

lemma split_scaled {r : ℝ} (hr : 0 ≤ r) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 r)) (n : ℕ) :
    ∃ L, AnalyticOnNhd ℂ L (closedBall 0 1) ∧
      ∀ z, f (r*z) = head f n (r*z) + z^n * L z := by
  obtain ⟨L,hL,e⟩ := split_remainder (mem_closedBall_self hr) hf n
  refine ⟨fun z ↦ (r : ℂ)^n * L (r*z), ?_, ?_⟩
  · intro z hz
    have h := hL _ (mem_closedBall_zero_iff.mpr (scaled_le hr (mem_closedBall_zero_iff.mp hz)))
    exact analyticAt_const.mul (h.comp (analyticAt_const.fun_mul analyticAt_id))
  · intro z
    rw [e (r*z), mul_pow]
    ring

end Factor

/-! ## Adjusted norms and the remainder estimate -/

section Weight

open Real (exp log)

variable {X : Type} [TopologicalSpace X] [Surface X]

private lemma exp_tangent (t s : ℝ) : exp t * (s - t + 1) ≤ exp s :=
  (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos t).le).trans
    (by rw [← Real.exp_add, add_sub_cancel])

/-- Subharmonicity of adjusted norms: support exponential by
a tangent line near nonzeros; at zeros compare with zero. -/
lemma adjusted_sub {u : X → ℝ} {g : X → ℂ} {s : Set X}
    (hu : HarmOn u s) (hg : HolOn g s) :
    SubOn (fun x ↦ ‖g x‖ * exp (u x)) s := by
  intro x hx
  filter_upwards [(hu x hx).eventually, (hg x hx).eventually] with y uhy ghy
  have hc : ∀ᶠ z in 𝓝 y, ContinuousAt (fun z ↦ ‖g z‖ * exp (u z)) z := by
    filter_upwards [uhy.eventually, ghy.eventually] with z uz gz using
      gz.continuousAt.norm.mul uz.continuousAt.rexp
  by_cases h : g y = 0
  · exact (subAt_const (r:=0)).touch hc (by simp [h])
      (.of_forall fun _ ↦ mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
  let p := fun z ↦ log ‖g z‖ + u z
  have hp : HarmAt p y := (ghy.log_norm h).add uhy
  have he (z) (hz : g z ≠ 0) : exp (p z) = ‖g z‖ * exp (u z) := by
    unfold p
    rw [Real.exp_add, Real.exp_log (norm_pos_iff.mpr hz)]
  have hs : HarmAt (fun z ↦ exp (p y) * (p z - p y + 1)) y :=
    ((hp.sub harmAt_const).add harmAt_const).smul _
  refine hs.1.touch hc (by simpa using he y h) ?_
  filter_upwards [ghy.continuousAt.eventually_ne h] with z hz
  exact (exp_tangent _ _).trans (he z hz).le

lemma disk_norm_bound {f : ℂ → ℂ} {r B : ℝ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 r))
    (hb : ∀ z ∈ sphere 0 r, ‖f z‖ ≤ B) :
    ∀ z ∈ closedBall 0 r, ‖f z‖ ≤ B := by
  have hg : HolOn f (closedBall 0 r) := fun _ h ↦ holAt_complex.mpr (hf _ h)
  have hs := adjusted_sub (harmOn_const (r:=0)) hg
  simp only [Real.exp_zero, mul_one] at hs
  exact (hs.mono ball_subset_closedBall).disk_max hs.continuousOn hb

/-- Adjusted norm of a frame on a punctured disk; q is
the regular part of its log norm. -/
def gauge (q : ℂ → ℝ) (s : ℕ) (z : ℂ) : ℝ := exp (q z - s * log ‖z‖)

variable {q : ℂ → ℝ} {s : ℕ} {f : ℂ → ℂ} {D C J r : ℝ}

lemma adjusted_head (hr : 0 < r) (hr' : r ≤ 1)
    (hs : (s : ℝ) ≤ D) (hJ : 0 ≤ J)
    (hj : ∀ i ≤ s, ‖(taylor 0 f).coeff i‖ ≤ J)
    {z : ℂ} (hz : 1/2 ≤ ‖z‖) (hz' : ‖z‖ ≤ 1) (hq : q z ≤ C) :
    ‖head f (s+1) (r*z)‖ * gauge q s z ≤ exp (C+2*D) * J := by
  have hp : ‖head f (s+1) (r*z)‖ ≤ exp D * J :=
    (head_bound hj ((scaled_le hr.le hz').trans hr')).trans
      (mul_le_mul_of_nonneg_right
        ((add_le_add_left hs _).trans (Real.add_one_le_exp _)) hJ)
  have hlog := half_lower hz
  have hq : gauge q s z ≤ exp (C+D) := by
    apply Real.exp_le_exp.mpr
    linarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α:=ℝ) s)]
  refine (mul_le_mul hp hq (Real.exp_pos _).le (by positivity)).trans ?_
  rw [show C+2*D = D+(C+D) by ring, Real.exp_add D]
  exact le_of_eq (by ring)

lemma adjusted_tail (q : ℂ → ℝ) (s : ℕ) {z : ℂ} (hz : 0 < ‖z‖) (t : ℂ) :
    ‖z^(s+1) * t‖ * gauge q s z = (‖t‖ * exp (q z)) * ‖z‖ := by
  rw [gauge, Real.exp_sub, Real.exp_nat_mul, Real.exp_log hz, norm_mul, norm_pow, pow_succ]
  field_simp

/-- If the adjusted norm is at most R on the outer circle, bound
it at half radius. The Taylor remainder survives with a gain of 1/2. -/
lemma half_bound (hr : 0 < r) (hr' : r ≤ 1)
    (hs : (s : ℝ) ≤ D) (hJ : 0 ≤ J)
    (hj : ∀ i ≤ s, ‖(taylor 0 f).coeff i‖ ≤ J)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 r))
    (hq : HarmOn q (closedBall 0 1)) (hC : ∀ z, ‖z‖ ≤ 1 → q z ≤ C)
    {R : ℝ} (ho : ∀ z, ‖z‖ = 1 → ‖f (r*z)‖ * gauge q s z ≤ R)
    {z : ℂ} (hz : ‖z‖ = 1/2) :
    ‖f (r*z)‖ * gauge q s z ≤
      exp (C+2*D) * J + (R + exp (C+2*D) * J) * ‖z‖ := by
  let B := exp (C+2*D) * J
  obtain ⟨L,hL,e⟩ := split_scaled hr.le hf (s+1)
  have sub := adjusted_sub (g:=L) hq (fun _ h ↦ holAt_complex.mpr (hL _ h))
  have circle (y) (hy : ‖y‖ = 1) : ‖L y‖ * exp (q y) ≤ R+B := by
    have ey : y^(s+1) * L y = f (r*y) - head f (s+1) (r*y) := by rw [e y]; ring
    have he := adjusted_tail q s (z:=y) (hy ▸ one_pos) (L y)
    rw [hy, mul_one, ey] at he
    rw [← he]
    refine (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (Real.exp_pos _).le).trans ?_
    rw [add_mul]
    exact add_le_add (ho y hy) (adjusted_head hr hr' hs hJ hj (by linarith) hy.le (hC y hy.le))
  have hz' : ‖z‖ ≤ 1 := by linarith
  have b := (sub.mono ball_subset_closedBall).disk_max sub.continuousOn
    (fun y hy ↦ circle y (by simpa using hy)) z (mem_closedBall_zero_iff.mpr hz')
  rw [e z]
  have nn : 0 ≤ gauge q s z := (Real.exp_pos _).le
  refine (mul_le_mul_of_nonneg_right (norm_add_le _ _) nn).trans ?_
  rw [add_mul, adjusted_tail q s (by linarith)]
  exact add_le_add (adjusted_head hr hr' hs hJ hj hz.ge hz' (hC z hz'))
    (mul_le_mul_of_nonneg_right b (norm_nonneg _))

end Weight

/-! ## Proof of deep recovery estimate -/

section Proof

open Real (exp log)

variable {X : Type} [TopologicalSpace X] [Surface X] {ι : Type}
variable {H : Config X ι}
  {μ D r : ℝ} {d w : ι → ℕ}

/-- Match the adjusted norm of a section in the punctured frame (g)
with that in the disk frame (f). The frame norm is now singular
with coefficient minus the *new* depth. -/
private lemma adjust_identity {r : ℝ} (hr : 0 < r)
    {z : ℂ} (hz : 0 < ‖z‖)
    {d w : ℕ} {f g : ℂ} (hf : f = g * (r*z)^d)
    {u v : ℝ} (hu : u = (d - (w : ℝ))*log ‖z‖ + v) :
    ‖f‖ * exp (v - d*log r - w*log ‖z‖) = ‖g‖ * exp u := by
  rw [hf, norm_mul, norm_pow, scaled_norm hr.le,
    ← Real.exp_log (pow_pos (mul_pos hr hz) d), mul_assoc, ← Real.exp_add,
    Real.log_pow, Real.log_mul hr.ne' hz.ne', hu]
  ring_nf

variable [T2Space X] [CompactSpace X] [ConnectedSpace X] [Fintype ι]

lemma recovers [Nonempty ι] (hr : 0 < r) (hr' : r ≤ 1)
    (hd : ∀ i, (d i : ℝ) ≤ D) (hw : ∀ i, (w i : ℝ) ≤ D)
    (p : Pay H (fun i ↦ d i - (w i : ℝ)) μ)
    {L : ℝ} (hL : 2 + (2 - log r)*D + 2*μ ≤ L) :
    Recovers H r d w L := by
  obtain ⟨u,hu⟩ := p
  intro g f hg hf e J hJ hj
  let C := μ - D*log r
  let B := exp (C+2*D) * J
  let W := fun x ↦ ‖g x‖ * exp (u x)
  have hW : SubOn W (exterior H (1/2)) :=
    (adjusted_sub hu.harm hg).mono (exterior_punctured H (by norm_num))
  obtain ⟨i,z,hz,m⟩ := exterior_max H (by norm_num) (by norm_num) hW
  let R := W ((H.hole i).map z)
  have hcircle (j : ι) (y : ℂ) (hy : ‖y‖ = 1) : W ((H.hole j).map y) ≤ R :=
    m _ (outside_exterior H (by norm_num) (H.edge_subset j ⟨y,by simpa,rfl⟩))
  have hb : R ≤ 3*B := by
    obtain ⟨v,hv,bv,ev⟩ := hu.regular i
    let q y := v y - d i * log r
    have hq : HarmOn q (closedBall 0 1) := hv.sub harmOn_const
    have hC (y) (hy : ‖y‖ ≤ 1) : q y ≤ C :=
      sub_le_sub (le_of_abs_le (bv y hy))
        (mul_le_mul_of_nonpos_right (hd i) (Real.log_nonpos hr.le hr'))
    have eqn (y) (hy : 0 < ‖y‖) (hy' : ‖y‖ ≤ 1) :
        ‖f i (r*y)‖ * gauge q (w i) y = W ((H.hole i).map y) :=
      adjust_identity hr hy (e i y (norm_pos_iff.mp hy) hy') (ev y (norm_pos_iff.mp hy) hy')
    have ineq : R ≤ B + (R+B) * (1/2) := by
      have h := half_bound hr hr' (hw i) hJ (hj i) (hf i) hq hC (R:=R)
        (fun y hy ↦ (eqn y (hy ▸ one_pos) hy.le).le.trans (hcircle i y hy)) hz
      rw [eqn z (by linarith) (by linarith), hz] at h
      exact h
    linarith
  -- Recover the ordinary frame values on the full disks.
  intro j
  apply disk_norm_bound (hf j)
  intro t ht
  have ht : ‖t‖ = r := by simpa using ht
  obtain ⟨y,hy,rfl⟩ : ∃ y, ‖y‖ = 1 ∧ t = r*y := by
    have ne : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    exact ⟨t/r, by rw [norm_div,ht,Complex.norm_real,Real.norm_of_nonneg hr.le,div_self hr.ne'],
      (mul_div_cancel₀ _ ne).symm⟩
  let x := (H.hole j).map y
  have bu : |u x| ≤ μ := hu.bound _ (H.edge_subset j ⟨y,by simpa,rfl⟩)
  calc
    _ ≤ ‖g x‖ := by
      rw [e j y (norm_pos_iff.mp (hy ▸ one_pos)) hy.le, norm_mul, norm_pow, ht]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hr.le hr')
    _ = W x * exp (-u x) := by
      rw [show W x = ‖g x‖ * exp (u x) from rfl, mul_assoc, ← Real.exp_add,
        add_neg_cancel, Real.exp_zero, mul_one]
    _ ≤ (exp 2 * B) * exp μ :=
      mul_le_mul (((hcircle j y hy).trans hb).trans (mul_le_mul_of_nonneg_right
        (by linarith [Real.add_one_le_exp 2]) (by unfold B; positivity)))
        (Real.exp_le_exp.mpr <| neg_le.mp (abs_le.mp bu).1) (Real.exp_pos _).le
        (by unfold B; positivity)
    _ = exp (2 + (C+2*D) + μ) * J := by unfold B; simp only [Real.exp_add]; ring
    _ ≤ exp L * J := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by unfold C; linarith)) hJ

variable {K M F a : ℝ}

theorem recover_proof {H : Config X ι} (hc : ConnectedHarnack H K)
    (hK : 1 ≤ K) (hM : 1 ≤ M) (hr : 0 < r) (hr' : r ≤ 1)
    (hF : 1 ≤ F) (ha : 1 ≤ a)
    (hd : ∀ i, a ≤ d i) (hd' : ∀ i, (d i : ℝ) ≤ M * a)
    (o : ι) (k : ℕ) (hk : (k : ℝ) ≤ F * M * a) :
    ∃ s : ι → ℕ, ∑ i, s i = ∑ i, d i ∧
      (k ≤ s o ∨ s o = ∑ i, d i) ∧
      Recovers H r d s (fee K M r * F^2 * a) := by
  have : Nonempty ι := ⟨o⟩
  obtain ⟨w,h_sum,h_o,hd,hw,p⟩ := hc.move hK hM hF ha hd hd' o k hk
  refine ⟨w,h_sum,h_o,recovers hr hr' hd hw p ?_⟩
  have hlog : 0 ≤ 2 - log r := by linarith [Real.log_nonpos hr.le hr']
  have apos : 0 ≤ a := zero_le_one.trans ha
  have hf : F ≤ F^2 := by nlinarith
  have hon : 1 ≤ F^2*a := one_le_mul_of_one_le_of_one_le (hF.trans hf) ha
  calc
    _ ≤ 2*(F^2*a) + (2 - log r)*(2*M^2*F^2*a) + 2*(4*K*M^3*F^2*a) :=
      add_le_add (add_le_add (le_mul_of_one_le_right (by norm_num) hon) (by gcongr)) le_rfl
    _ = _ := by unfold fee; ring

end Proof

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Dipole
