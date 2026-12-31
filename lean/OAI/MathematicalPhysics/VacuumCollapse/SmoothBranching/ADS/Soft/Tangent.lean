module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.CapsTangent
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.CapsRaysTransport
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.CapsRaysZ
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APICone
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APISymbolPi
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSymbolAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSymbolAlgebraAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsPairAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSpectralAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Triad
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Transient calibration

Here we prove `TangentAPI` (`makeTangentAPI`). After the first response
(conormal solve), the remaining small localized packet has a controlled
low-frequency net. We replay that part with its own localized forcing and
issue a second retarded response to remove the low discrepancy.
Thus the final kick really does mirror the probe test; only small
tails, test errors and now affordable perturbation errors remain.

## First retarded solve: `conormal`

The empty first-order retarded solve on an integral-radius cylinder with
zero resonant component of the forcing. To impose zero data, the homogeneous
solution from one slice uses a delta injection followed by resonant projection.
We only need a crude polynomial bound (with loss of derivatives) here.
All the spectral formulas use the two commuting degrees.

On waves localized to one galaxy, we have a Poincaré estimate at
moderate cost for free dispersion. It applies also after Sobolev
weighting; the weight is arranged to preserve this localization via
deep locality.

The resonant-source-free solver preserves the localization as well:
energy remains negligible along arcs away from that galaxy since the
data are zero at the antipode. Thus its cost at low orders is governed
by Poincaré, despite the small divisors of the periodic problem.

Finally, `conormal`: charge a parcel modulo its free transient. For this, we need conormal
control of the response itself. Here is the symbol calculation:

* Boost momenta commute with the free dispersion modulo a zeroth-order
  multiple of it and a zeroth-order remainder.
* The perturbation of dispersion factors in terms of boosts and the
  free dispersion, again modulo order zero; all at kit cost.

The first uses the empty conformal formula and the second uses exact
ray division (transport contracts). Only the second requires the calculus
of operators furnished with completions at the mirror.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Tangent

set_option autoImplicit false

noncomputable section
open scoped RM.Wprice
section

open RM Micro Action
open scoped ComplexConjugate
open scoped FastInstances FastInstances.Normed

variable [Period]

/-- Resonant days have integral period parameter. -/
private def IntegralDays : Prop := ∃ z : ℤ, Period.rad = z

private def line : COp WaveIx WaveIx := senseTau - waveOp

private def energy (s : Sense) (l : ℤ) (n : ℕ) : ℝ := s.val * tau l - n

private theorem line_eq [JointAPI] :
    line = csp (fun s l n => (energy s l n : ℂ)) := by
  unfold line
  joint_norm
  apply cjoint_congr
  intros
  simp [energy]

private theorem cone_energy (s : Sense) (l : ℤ) (n : ℕ) :
    coneOK 0 s l n ↔ energy s l n = 0 := by simp [coneOK, energy]

private theorem root (hd : IntegralDays) (s : Sense) (n : ℕ) :
    ∃ k : ℤ, ∀ l, coneOK 0 s l n ↔ l = k := by
  rcases hd with ⟨z, hz⟩
  have h := Period.rad_pos
  rw [hz] at h
  cases s
  · refine ⟨-(n * z), fun l => ?_⟩
    rw [cone_energy, energy, tau, hz, Sense.val, one_mul, sub_eq_zero, div_eq_iff h.ne',
      neg_eq_iff_eq_neg]
    norm_cast
  · refine ⟨n * z, fun l => ?_⟩
    rw [cone_energy, energy, tau, hz, Sense.val, neg_one_mul, neg_div, neg_neg, sub_eq_zero,
      div_eq_iff h.ne']
    norm_cast

private theorem inv_energy (hd : IntegralDays) (s : Sense) (l : ℤ) (n : ℕ) :
    |(energy s l n)⁻¹| ≤ Period.rad := by
  obtain ⟨k, hk⟩ := root hd s n
  have h := (cone_energy ..).mp ((hk k).mpr rfl)
  have hu : energy s l n = s.val * tau (l - k) := by
    unfold energy at *
    rw [tau_sub]
    linarith
  rw [hu, tau, abs_inv, abs_mul, Sense.abs_val, one_mul, abs_div, abs_neg,
    abs_of_pos Period.rad_pos, inv_div]
  by_cases he : l - k = 0
  · simpa [he] using Period.rad_pos.le
  · apply div_le_self Period.rad_pos.le
    exact_mod_cast (show 1 ≤ |l - k| by have := abs_pos.mpr he; omega)

section Resonance
/-! ### Delta injection and resonant data -/

private def delta (t : ℝ) (x : SField WaveIx) : Wave :=
  (Period.len : ℂ) • adj (LinearMap.proj t ∘ₗ atTime) x

private def shoot (t : ℝ) (x : SField WaveIx) : Wave := coneCut 0 (delta t x)

private theorem fiber_delta [TimeAPI] (t : ℝ) (l : ℤ) (x : SField WaveIx) :
    tmode l t • fiber l (delta t x) = x := by
  unfold delta
  funext p
  rw [map_smul, Pi.smul_apply, Pi.smul_apply, fiber_apply, adj_apply,
    LinearMap.comp_apply, LinearMap.proj_apply, atTime_unit]
  rw [pair_smul_left, pair_unit_left, smul_eq_mul, smul_eq_mul, mul_left_comm, ← mul_assoc _ _ (x _),
    Complex.mul_conj', ← mul_assoc, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
  have h := Period.len_pos
  simp [tmode, Real.sq_sqrt h.le, h.ne']

variable [JointAPI] [BaseAPI]

private theorem focus (s : Sense) (m j : ℕ) (k : ℤ)
    (hk : ∀ l, coneOK 0 s l (waveFreq m j) ↔ l = k) (x : Wave) :
    fiberOp (fun _ => jointProj s m j) (coneCut 0 x) =
      inject k (jointProj s m j (fiber k x)) := by
  apply fiber_ext
  intro l
  rw [fiber_fiberOp (.of_rowFin (rowFin_jointDegree _)),
    coneCut, spectralCut, csp_eq, cjoint_def, fiber_fiberOp (.of_rowFin (rowFin_jointDegree _))]
  have row : (jointProj s m j).RowFin := rowFin_jointDegree _
  rw [← row.mul_ap]
  by_cases hl : l = k
  · subst l; rw [fiber_inject]
    congr 2
    joint_norm
    apply jointDegree_congr
    intro s' m' j' _
    by_cases h : (s', m', j') = (s, m, j)
    · cases h; simp [hk]
    · simp only [ite_eq_right h, zero_mul]
  · rw [fiber_inject_ne hl, ← MatOp.zero_ap (fiber l x)]
    congr 2
    joint_norm
    apply jointDegree_congr
    intro s' m' j' _
    by_cases h : (s', m', j') = (s, m, j)
    · cases h; simp [hk, hl]
    · simp only [ite_eq_right h, zero_mul]

variable [TimeAPI]

private theorem data (hd : IntegralDays) (t : ℝ) (x : SField WaveIx) :
    atTime (shoot t x) t = x := by
  apply jointProj_ext
  intro s m j _
  obtain ⟨k, hk⟩ := root hd s (waveFreq m j)
  have row : (jointProj s m j).RowFin := rowFin_jointDegree _
  rw [← atTime_rowFin row, shoot, focus s m j k hk, atTime_inject,
    ← map_smul, fiber_delta]

/-- No resonant field with zero data except zero. This needs no regularity,
even for the totalized slice operator, thanks to joint-degree projection. -/
private theorem no_resonance (hd : IntegralDays) {x : Wave} (hx : InCone 0 x)
    {t : ℝ} (h : atTime x t = 0) : x = 0 := by
  apply fiber_ext
  intro l
  apply jointProj_ext
  intro s m j _
  obtain ⟨k, hk⟩ := root hd s (waveFreq m j)
  have row : (jointProj s m j).RowFin := rowFin_jointDegree _
  unfold InCone at hx
  have a := focus s m j k hk x
  rw [hx] at a
  have u : jointProj s m j (atTime x t) = 0 := by rw [h, map_zero]
  rw [← atTime_rowFin row, a, atTime_inject] at u
  have hn : tmode k t ≠ 0 := by
    exact div_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos_of_pos Period.len_pos).ne')
  have b := congrArg (fiber l) a
  rw [fiber_fiberOp (.of_rowFin row), (smul_eq_zero.mp u).resolve_left hn] at b
  simpa using b

end Resonance

/-! ### The zero slice solve and its symmetries -/

private def inverse : COp WaveIx WaveIx :=
  csp fun s l n => ((energy s l n : ℂ))⁻¹

/-- Solve with zero data at `t` for nonresonant forcing `f`. -/
private def retarded (t : ℝ) (f : Wave) : Wave :=
  inverse f - shoot t (atTime (inverse f) t)

section Solve
variable [JointAPI]

private theorem rowLine : line.RowFin := by
  unfold line; joint_norm; apply rowFin_cjoint

private theorem rowInv : inverse.RowFin := by
  unfold inverse; joint_norm; apply rowFin_cjoint

private theorem kernel {x : Wave} (h : line x = 0) : InCone 0 x := by
  have hi : inverse ⊚ line = 1 - coneCut 0 := by
    rw [inverse, line_eq]; joint_norm
    apply cjoint_congr
    intros
    simp only [cone_energy]
    split_ifs with h <;> simp [h]
  have u := rowInv.mul_ap line x
  rw [hi, MatOp.sub_ap, MatOp.one_ap, h, map_zero] at u
  exact (sub_eq_zero.mp u).symm

private theorem unique [TimeAPI] [BaseAPI] (hd : IntegralDays) {x y : Wave}
    (h : line x = line y) {t : ℝ} (ht : atTime x t = atTime y t) : x = y := by
  apply sub_eq_zero.mp
  exact no_resonance hd (kernel (by rw [map_sub, h, sub_self])) (t := t) (by simp [ht])

private theorem at_retarded [TimeAPI] [BaseAPI] (hd : IntegralDays) (t : ℝ) (f : Wave) :
    atTime (retarded t f) t = 0 := by simp [retarded, data hd]

private theorem line_coneZero : line ⊚ coneCut 0 = 0 := by
  rw [line_eq]; joint_norm
  apply cjoint_congr
  intros
  simp only [cone_energy]
  split_ifs with h <;> simp [h]

private theorem line_retarded (t : ℝ) {f : Wave} (h : coneCut 0 f = 0) :
    line (retarded t f) = f := by
  have hi : line ⊚ inverse = 1 - coneCut 0 := by
    rw [inverse, line_eq]; joint_norm
    apply cjoint_congr
    intros
    simp only [cone_energy]
    split_ifs with h <;> simp [h]
  rw [retarded, shoot, map_sub, ← rowLine.mul_ap, hi, MatOp.sub_ap, MatOp.one_ap, h,
    ← rowLine.mul_ap, line_coneZero, MatOp.zero_ap, sub_zero, sub_zero]

private theorem cone_retarded {r : ℝ} (hr : 0 ≤ r) (t : ℝ) {f : Wave} (hf : InCone r f) :
    InCone r (retarded t f) := (hf.map_csp _).sub ((inCone_coneCut _ _).mono hr)

variable [BaseAPI] [TimeAPI]

private theorem stable (hd : IntegralDays) {x f : Wave} (hx : line x = f)
    {t : ℝ} (ht : atTime x t = 0) {T : COp WaveIx WaveIx} {S : SOp WaveIx WaveIx}
    (he : T = fiberOp fun _ => S) (row : S.RowFin) (row' : T.RowFin)
    (hc : T ⊚ line = line ⊚ T) (hf : T f = f) : T x = x := by
  apply unique hd (t := t)
  · rw [← rowLine.mul_ap, ← hc, row'.mul_ap, hx, hf]
  · rw [he, atTime_rowFin row, ht, map_zero]

private theorem musical_retarded (hd : IntegralDays) {r : ℝ} (hr : 0 ≤ r) (t : ℝ) {f : Wave}
    (hf : Musical r f) (h : coneCut 0 f = 0) (hs : Fits 1 (retarded t f)) :
    Musical r (retarded t f) := by
  have hx := line_retarded t h
  have ht := at_retarded hd t f
  constructor
  · exact cone_retarded hr _ hf.cone
  · apply stable hd hx ht (T := projectTT) (S := sprojectTT) rfl (rowFin_jointDegree _)
      rowFin_projectTT ?_ hf.tt
    unfold line; joint_norm; apply cjoint_congr; intros; apply mul_comm
  · apply stable hd hx ht (T := reflectWave .wall) (S := sreflectWave .wall) rfl
      (rowFin_sreflectWave _) (rowFin_reflectWave _) ?_ hf.mirror
    rw [line_eq, reflectWave_mul_csp]
  · apply unique hd (t := t)
    · have hc : cbarMat line = line := by
        rw [line_eq]; joint_norm
        apply cjoint_congr; intros; simp [energy]
      rw [hx, ← hc, cbarMat_ap_cbar (.of_rowFin rowLine), hx, hf.real]
    · rw [slice_bar hs, ht, map_zero]

end Solve

/-! ### Spectral bounds -/

omit [Period] in
private theorem freq_lower {l : S3.Freq} {k : ℕ} (hk : degreeOK (S3.deg l) k) :
    slam l ≤ 3 * (waveFreq (S3.deg l) k : ℝ) := by
  unfold slam; norm_cast
  have := (degreeOK_waveFreq hk).2.2
  have := one_le_waveFreq (S3.deg l) k
  omega

private theorem cone_tau {r : ℝ} (hr : r ≤ 1) {s : Sense} {l : ℤ} {n : ℕ} (h : coneOK r s l n) :
    |tau l| ≤ 2 * n := tau_le_cone (h.mono hr)

private theorem lam_cone {r : ℝ} (hr : r ≤ 1) {p : CIdx} {s : Sense} {k : ℕ}
    (hk : degreeOK (S3.deg p.2) k) (hc : coneOK r s p.1 (waveFreq (S3.deg p.2) k)) :
    lam p ≤ 7 * slam p.2 := by
  have : |tau p.1| ≤ 6 * slam p.2 := by linarith [cone_tau hr hc, vol_le_slam hk]
  have hh := sq_le_sq' (abs_le.mp this).1 (abs_le.mp this).2
  have := slam_pos p.2
  nlinarith [lam_sq p]

private theorem lam_same {q p : CIdx} (hl : q.1 = p.1) (hd : S3.deg q.2 = S3.deg p.2) :
    lam q = lam p := by simp only [lam, lamAt, slam, hl, hd]

variable [JointAPI]

section

private theorem mbd_csp {f : Sense → ℤ → ℕ → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ s l n, 1 ≤ n → ‖f s l n‖ ≤ B) (r : ℝ) :
    MBd (full r) (full r) (csp f) B := by
  joint_norm
  apply mbd_cjoint _ hB
  intro q p k hqp _ hdeg _
  rw [full_apply, full_apply, lam_same hqp hdeg, mul_comm B]
  exact mul_le_mul_of_nonneg_left (h _ _ _ (one_le_waveFreq ..)) (Real.rpow_nonneg (lam_pos _).le _)

private theorem mbd_inverse (hd : IntegralDays) (r : ℝ) :
    MBd (full r) (full r) inverse Period.rad :=
  mbd_csp Period.rad_pos.le (fun s l n _ => by
    simpa [← Complex.ofReal_inv] using inv_energy hd s l n) r

private theorem mbd_resonance {r : ℝ} (hr : 0 ≤ r) :
    MBd (spread (spat (r + 1))⁻¹ * temp 1)⁻¹ (full r) (coneCut 0) (7 ^ (r + 1)) := by
  joint_norm
  apply mbd_cjoint _ (by positivity)
  intro q p k hqp _ hdeg hk
  split_ifs with hc
  · have hu := lam_cone zero_le_one hk hc
    rw [norm_one, mul_one, full_apply, lam_same hqp hdeg,
      Wt.inv_apply, Wt.mul_apply, spread_apply, Wt.inv_apply, spat_apply, temp_apply,
      Real.rpow_one, mul_inv, inv_inv, ← mul_assoc, ← div_eq_mul_inv,
      le_div_iff₀ (tlam_pos _), ← Real.mul_rpow (by norm_num) (slam_pos _).le]
    calc
      _ ≤ lam p.1 ^ r * lam p.1 :=
        mul_le_mul_of_nonneg_left (tlam_le_lam _) (Real.rpow_nonneg (lam_pos _).le r)
      _ ≤ _ := by
        rw [← Real.rpow_add_one (lam_pos _).ne']
        exact Real.rpow_le_rpow (lam_pos _).le hu (by positivity)
  · rw [norm_zero, mul_zero]
    exact mul_nonneg (by positivity) (Wt.pos ..).le

variable [TimeAPI]

private theorem ball_shoot {r : ℝ} (hr : 0 ≤ r) {x : SField WaveIx} {A : ℝ}
    (hx : Ball (spat (r + 1)) x A) (t : ℝ) :
    Ball (full r) (shoot t x) (7 ^ (r + 1) * (Period.len * (4 * A))) := by
  apply (mbd_resonance hr).ap
  have h := (bd_atTime (I := WaveIx) (spat (r + 1))⁻¹ t).adj
  rw [inv_inv] at h
  simpa [delta, abs_of_pos Period.len_pos] using (h.ap hx).smul (Period.len : ℂ)

/-- Crude bound for the zero-data solve. Sharper low Sobolev costs will come
from localization and energy instead, not from the inverse multiplier. -/
private theorem ball_retarded (hd : IntegralDays) {r : ℝ} (hr : 0 ≤ r) {f : Wave} {A : ℝ}
    (hf : Ball (full (r + 2)) f A) (t : ℝ) :
    Ball (full r) (retarded t f)
      (Period.rad * A + 7 ^ (r + 1) * (Period.len * (4 * (4 * (Period.rad * A))))) := by
  rw [show r + 2 = (r + 1) + 1 by ring] at hf
  have h := (mbd_inverse hd _).ap hf
  exact (h.wmono (full.mono (by linarith))).sub
    (ball_shoot hr (ball_atTime_spat (by positivity) h t) t)

end

/-! ### Comparison with flattened dispersion -/

omit [Period] [JointAPI] in
private theorem unflatten {t h : ℝ} (hh : 0 < h) (ht : |t| ≤ 3 * h) (s : Sense) :
    freeDisp s t h = s.val * t - h := by
  have : 1 ≤ 4 - |t| / h := by linarith [(div_le_iff₀ hh).mpr ht]
  simp only [freeDisp, ite_eq_left hh, Real.smoothTransition.one_of_one_le this, one_mul]

omit [Period] [JointAPI] in
private theorem flatten_cost {t h : ℝ} (hh : 0 < h) (s : Sense) :
    |s.val * t - h| ≤ 2 * |freeDisp s t h| := by
  by_cases ht : |t| ≤ 3 * h
  · rw [unflatten hh ht]; linarith [abs_nonneg (s.val * t - h)]
  have e : |s.val * t| = |t| := by simp [abs_mul]
  have b : |t| - h ≤ |freeDisp s t h| := by
    simp only [freeDisp, ite_eq_left hh]
    apply le_trans _ (abs_sub_abs_le_abs_sub ..)
    rw [e, abs_of_nonneg (mul_nonneg (Real.smoothTransition.nonneg _) hh.le)]
    gcongr
    exact mul_le_of_le_one_left hh.le (Real.smoothTransition.le_one _)
  apply (abs_sub _ _).trans
  rw [e, abs_of_pos hh]
  linarith

private theorem opD_eq {r : ℝ} (hr : r ≤ 1) {x : Wave} (hx : InCone r x) :
    opD x = line x := by
  have row : opD.RowFin := by unfold opD; joint_norm; exact rowFin_cjoint _
  unfold InCone at hx
  rw [← hx, ← row.mul_ap, ← rowLine.mul_ap]
  congr 2
  rw [line_eq, opD]
  joint_norm
  apply cjoint_congr
  intro s l m k _
  split_ifs with hc
  · have hp : 0 < (waveFreq m k : ℝ) := by exact_mod_cast one_le_waveFreq m k
    rw [unflatten hp (by linarith [cone_tau hr hc])]
    rfl
  · rw [mul_zero, mul_zero]

private theorem ball_line {x : Wave} {r A : ℝ} (hx : Ball (full r) (opD x) A) :
    Ball (full r) (line x) (2 * A) := by
  let p (s : Sense) (l : ℤ) (n : ℕ) := freeDisp s (tau l) n
  have cost s l n (hn : 1 ≤ n) : |energy s l n| ≤ 2 * |p s l n| :=
    flatten_cost (by exact_mod_cast hn) s
  let V := csp fun s l n => ((energy s l n / p s l n : ℝ) : ℂ)
  have row : V.RowFin := by unfold V; joint_norm; apply rowFin_cjoint
  have eq : V ⊚ opD = line := by
    rw [opD, line_eq]
    unfold V
    joint_norm
    apply cjoint_congr
    intro s l m k _
    rw [← Complex.ofReal_mul]
    congr 1
    by_cases h : p s l (waveFreq m k) = 0
    · have c := cost s l _ (one_le_waveFreq m k)
      rw [h, abs_zero, mul_zero, abs_nonpos_iff] at c
      rw [c, zero_div, zero_mul]
    · exact div_mul_cancel₀ _ h
  rw [← eq, row.mul_ap]
  exact (mbd_csp (by norm_num) (fun s l n hn => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div]
    rcases (abs_nonneg (p s l n)).eq_or_lt with h | h
    · rw [← h, div_zero]; norm_num
    · exact (div_le_iff₀ h).mpr (cost s l n hn)) r).ap hx

private theorem mbd_line : MBd (full 2) (full 1) line 4 := by
  rw [line_eq]; joint_norm
  apply mbd_cjoint _ (by norm_num)
  intro q p k hl _ hd hk
  rw [full_apply, full_apply, lam_same hl hd, Real.rpow_one, Real.rpow_two,
    sq, mul_left_comm 4]
  apply mul_le_mul_of_nonneg_left _ (lam_pos _).le
  rw [Complex.norm_real, Real.norm_eq_abs, energy]
  apply (abs_sub ..).trans
  rw [abs_mul, Sense.abs_val, one_mul, abs_of_nonneg (Nat.cast_nonneg _ : (0 : ℝ) ≤ _)]
  linarith [(abs_tau_le _).trans (tlam_le_lam p.1), vol_le_slam hk, slam_le_lam p.1]

private theorem fits_line {x : Wave} (hx : Fits (full 2) x) :
    Fits (temp 1) (line x) :=
  (mbd_line.maps.ap hx).wmono (temp_le_full zero_le_one)

private theorem line_weight (x : Wave) (r : ℝ) :
    line (MatOp.weight (full r) x) = MatOp.weight (full r) (line x) := by
  let f (_ : Sense) (l : ℤ) (m : ℕ) : ℂ :=
    ((Real.sqrt (tau l ^ 2 + ((m : ℝ) + 1)^2) ^ r : ℝ) : ℂ)
  have e : MatOp.weight (full r) = cjoint fun s l m _ => f s l m := by
    rw [cjoint_right]; rfl
  rw [e, ← rowLine.mul_ap, ← (rowFin_cjoint _).mul_ap]
  congr 2
  rw [line_eq]; joint_norm
  apply cjoint_congr; intros; apply mul_comm

/-! ### Slice energy identity -/

private def phase (s : Sense) : ℂ := -Complex.I * s.val
private def turn : SOp WaveIx WaveIx := RM.sp fun s _ => phase s
private def drift : SOp WaveIx WaveIx := RM.sp fun s n => phase s * n

omit [Period] [JointAPI] in
private theorem norm_phase (s : Sense) : ‖phase s‖ = 1 := by simp [phase]

omit [Period] in
private theorem drift_dag : drift† = -drift := by
  unfold drift; joint_norm
  apply jointDegree_congr
  intros
  simp [phase]

omit [Period] in
private theorem mbd_turn : MBd 1 1 turn 1 := by
  unfold turn; joint_norm
  apply mbd_jointDegree _ zero_le_one
  intros; simp [norm_phase]

omit [Period] in
private theorem mbd_drift : MBd (spat 1) 1 drift 3 := by
  unfold drift; joint_norm
  apply mbd_jointDegree _ (by norm_num)
  intro q p k _ _ hk
  simpa [spat_apply, norm_phase] using vol_le_slam hk

omit [Period] in
private theorem drift_zero {v : SField WaveIx} (hv : Fits (spat 1) v) :
    (pair v (drift v)).re = 0 := by
  have hv' := hv.wmono (spat.one_le zero_le_one)
  have h := mbd_drift.maps.law hv (show Fits (1 : Wt _)⁻¹ v by rwa [inv_one])
  rw [drift_dag, MatOp.neg_ap, pair_neg_right, ← conj_pair] at h
  have h := congrArg Complex.re h
  rw [Complex.conj_re, Complex.neg_re] at h
  linarith

variable [TimeAPI]

private theorem dt (x : Wave) (t : ℝ) :
    atTime (frameOp 0 x) t = drift (atTime x t) + turn (atTime (line x) t) := by
  have hd : drift.RowFin := by unfold drift; joint_norm; apply rowFin_jointDegree
  have ht : turn.RowFin := by unfold turn; joint_norm; apply rowFin_jointDegree
  rw [← atTime_rowFin hd, ← atTime_rowFin ht, ← Pi.add_apply, ← map_add]
  have e : (fiberOp fun _ => drift) = csp fun s _ n => phase s * n := by unfold drift csp; rfl
  have f : (fiberOp fun _ => turn) = csp fun s _ _ => phase s := by unfold turn csp; rfl
  have row : (fiberOp fun _ => turn).RowFin := by rw [f, csp_eq]; exact rowFin_cjoint _
  rw [← row.mul_ap, ← MatOp.add_ap, e, f, frameOp_zero,
    ← cjoint_right (fun _ l _ => -Complex.I * tau l)]
  apply congrArg (fun M : COp WaveIx WaveIx => atTime (M x) t)
  unfold line
  joint_norm
  apply cjoint_congr
  intro s l m k _
  cases s <;> simp [phase, Sense.val] <;> ring

/-- Pointwise slice energy inequality. -/
private theorem deriv_slice {x : Wave} (hx : Fits (full 2) x) (t : ℝ) :
    ∃ v, HasDerivAt (fun s => wnorm 1 (atTime x s) ^ 2) v t ∧
      |v| ≤ 2 * (wnorm 1 (atTime x t) * wnorm 1 (atTime (line x) t)) := by
  refine ⟨_, deriv_wnorm_sq_atTime_one (hx.wmono (temp_le_full (by norm_num))) t, ?_⟩
  have hv := fits_atTime_spat zero_le_one (by norm_num; exact hx) t
  rw [dt, pair_add_right, Complex.add_re, drift_zero hv, zero_add, abs_mul,
    show |(2 : ℝ)| = 2 by norm_num]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (Complex.abs_re_le_norm _).trans
  apply (hv.wmono (spat.one_le zero_le_one)).self.pair_le_one
  simpa only [one_mul] using mbd_turn.ap (fits_atTime_one (fits_line hx) t).self

end

/-! ## Short-lived fields -/

section
open RM Ultra Micro Action Years
open scoped FastInstances FastInstances.Normed

/-! ### Integrated energy -/

section
open MeasureTheory intervalIntegral

private theorem compare {f g : ℝ → ℝ} {a b : ℝ}
    (h : ∀ t, ∃ v, HasDerivAt f v t ∧ |v| ≤ g t)
    (hg : Continuous g) (hab : a ≤ b) :
    f b ≤ f a + ∫ t in a..b, g t := by
  choose v hd hv using h
  have p := monotone_of_hasDerivAt_nonneg
    (fun t => (hg.integral_hasStrictDerivAt a t).hasDerivAt.sub (hd t))
    (fun t => sub_nonneg.mpr (le_of_abs_le (hv t))) hab
  simp only [Pi.sub_apply, integral_same] at p
  linarith

private theorem point {f g : ℝ → ℝ} (h : ∀ t, ∃ v, HasDerivAt f v t ∧ |v| ≤ g t)
    (a b : ℝ) : ∃ c ∈ Set.uIcc a b, |f b - f a| ≤ g c * |b - a| := by
  wlog hab : a ≤ b generalizing a b
  · rw [Set.uIcc_comm]
    obtain ⟨c, hc, ht⟩ := this b a (le_of_not_ge hab)
    rw [abs_sub_comm, abs_sub_comm a] at ht
    exact ⟨c, hc, ht⟩
  rcases hab.eq_or_lt with rfl | hab'
  · exact ⟨a, Set.left_mem_uIcc, by simp⟩
  choose v hd hv using h
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope f v hab'
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
  rw [Set.uIcc_of_le hab]
  refine ⟨c, Set.Ioo_subset_Icc_self hc, ?_⟩
  rw [← (eq_div_iff (sub_pos.mpr hab').ne').mp he, abs_mul]
  exact mul_le_mul_of_nonneg_right (hv c) (abs_nonneg _)

variable [Period] [TimeAPI]

private theorem slice_cross {x y : Wave} (hx : Fits (temp 1) x) (hy : Fits (temp 1) y)
    {a b : ℝ} (hb : b ≤ a + Period.len) :
    ∫ t in a..b, wnorm 1 (atTime x t) * wnorm 1 (atTime y t) ≤
      wnorm 1 x * wnorm 1 y := by
  have hc := continuous_wnorm_atTime_one hx
  have hd := continuous_wnorm_atTime_one hy
  have hf : Continuous (fun t => wnorm 1 (atTime x t) * wnorm 1 (atTime y t)) := hc.mul hd
  calc
    _ ≤ ∫ t in a..a + Period.len, wnorm 1 (atTime x t) * wnorm 1 (atTime y t) := by
      rw [← integral_add_adjacent_intervals (hf.intervalIntegrable a b)
        (hf.intervalIntegrable b (a + Period.len))]
      exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg hb fun _ _ =>
        mul_nonneg (wnorm_nonneg ..) (wnorm_nonneg ..))
    _ ≤ _ := by
      rw [time_integral _ (memLp_one_iff_integrable.mp (memLp_timeVol hf))]
      · apply (integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
          (ae_of_all _ fun _ => wnorm_nonneg ..) (ae_of_all _ fun _ => wnorm_nonneg ..)
          (memLp_timeVol hc) (memLp_timeVol hd)).trans
        simp only [Real.rpow_two, ← Real.sqrt_eq_rpow,
          ← wnorm_sq_eq_atTime_one (hx.wmono (temp.one_le zero_le_one)),
          ← wnorm_sq_eq_atTime_one (hy.wmono (temp.one_le zero_le_one)),
          Real.sqrt_sq (wnorm_nonneg ..), le_refl]
      · intro; dsimp only; rw [atTime_per, atTime_per]

private theorem envelope [JointAPI] {x : Wave} (hx : Fits (full 2) x) (a : ℝ) :
    ∃ S : ℝ, 0 ≤ S ∧ wnorm 1 x ^ 2 ≤ S * calories x ∧
      S ^ 2 ≤ wnorm 1 (atTime x a) ^ 2 + 2 * (wnorm 1 x * wnorm 1 (line x)) := by
  have ha := le_add_of_nonneg_right (a := a) Period.len_pos.le
  have hu := hx.wmono ((temp_le_full zero_le_one).trans (full.mono (by norm_num)))
  have hc := continuous_wnorm_atTime_one hu
  obtain ⟨b, hb, hm⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr ha) hc.continuousOn
  refine ⟨_, wnorm_nonneg 1 (atTime x b), ?_, ?_⟩
  · rw [calories_eq hu a, wnorm_sq_eq_interval (hu.wmono (temp.one_le zero_le_one)) a,
      ← intervalIntegral.integral_const_mul]
    exact integral_mono_on ha ((hc.pow 2).intervalIntegrable _ _)
      ((hc.intervalIntegrable _ _).const_mul _) fun t ht =>
        (sq _).trans_le (mul_le_mul_of_nonneg_right (hm ht) (wnorm_nonneg ..))
  · apply (compare (deriv_slice hx) (continuous_const.mul
      (hc.mul (continuous_wnorm_atTime_one (fits_line hx)))) hb.1).trans
    rw [intervalIntegral.integral_const_mul]
    gcongr
    exact slice_cross hu (fits_line hx) hb.2

end

section
open RM.Period
variable [Period]

private def antipode (s : ℝ) : ℝ := s + len / 2

private theorem arc_antipode (s : ℝ) : len / 2 ≤ arc (antipode s) s := by
  unfold antipode
  apply abs_fold_ge <;> linarith

private theorem arc_aux (s b : ℝ) (hb : b ∈ Set.Ico s (s + len)) (c : ℝ)
    (hc : c ∈ Set.uIcc (antipode s) b) : arc b s ≤ arc c s := by
  have ha : antipode s ∈ Set.Icc (s + arc b s) (s + len - arc b s) := by
    unfold antipode
    constructor <;> linarith [arc_bound b s]
  have hl := arc_le b s
  rw [abs_of_nonneg (sub_nonneg.mpr hb.1)] at hl
  have hr := arc_le b (s + len)
  rw [arc_periodic_right b s, abs_of_neg (sub_neg.mpr hb.2)] at hr
  obtain ⟨u, v⟩ := Set.uIcc_subset_Icc ha ⟨by linarith, by linarith⟩ hc
  exact abs_fold_ge (by linarith) (by linarith)

/-- Energy cost along an arc going out from the antipode. -/
private theorem outward [JointAPI] [TimeAPI] {x f : Wave}
    (hx : Fits (full 2) x) (he : line x = f)
    (s : ℝ) (ha : atTime x (antipode s) = 0) (t : ℝ) :
    ∃ c, arc t s ≤ arc c s ∧
      wnorm 1 (atTime x t) ^ 2 ≤
        2 * (wnorm 1 (atTime x c) * wnorm 1 (atTime f c)) * len := by
  obtain ⟨n, hn⟩ := (existsUnique_add_zsmul_mem_Ico len_pos t s).exists
  obtain ⟨c, hc, hg⟩ := point (deriv_slice hx) (antipode s) (t + n • len)
  refine ⟨c, ((arc_periodic_left s).zsmul n t).ge.trans (arc_aux s _ hn c hc), ?_⟩
  rw [ha, (atTime_per x).zsmul n t, wnorm_zero, zero_pow (by norm_num), sub_zero, he] at hg
  apply (le_of_abs_le hg).trans
  exact mul_le_mul_of_nonneg_left
    (by unfold antipode; obtain ⟨l, r⟩ := hn; rw [abs_le]; constructor <;> linarith)
    (mul_nonneg (by norm_num) (mul_nonneg (wnorm_nonneg ..) (wnorm_nonneg ..)))

end

private theorem ob_iff {b : Budget} {w : Hy (Wt (RM.CIdx × WaveIx))}
    {x : Hy Wave} {A : Hy ℝ} :
    OBall b w x A ↔ ∃ s : Hy ℝ, Ev (Ball w x s) ∧ s ≲[b] A := .rfl

private theorem lighten {b : Budget} {w v : Hy (Wt (RM.CIdx × WaveIx))}
    {x : Hy Wave} {A : Hy ℝ} (hx : OBall b w x A) (hle : ∀ [UIdx], v ≤ w) :
    OBall b v x A := by
  obtain ⟨s, hs, hc⟩ := hx
  exact ⟨s, hs.mono fun h => h.wmono hle, hc⟩

variable [Request] [Design] [Scene] {x f : Hy Wave} {i : HPane} {A : Hy ℝ}
open scoped Bay

private theorem temp_cost (hx : OBall coarse (full 2) x 1) :
    OBall coarse (temp 1) x 1 :=
  lighten hx ((temp_le_full zero_le_one).trans (full.mono (by norm_num)))

section
variable [JointAPI] [TimeAPI] [PaneAPI] [GalaxyAPI] [RoughAPI] [BrightSky]

private theorem near_energy (hx : OBall coarse (full 2) x 1) (hf : OBall coarse (temp 1) f 1)
    (hn : Near f i) (he : Ev (line x = f)) (ha : Ev (atTime x (antipode (mark i)) = 0)) :
    Near x i := by
  apply (near_iff_slice (temp_cost hx)).mpr
  intro t ht
  obtain ⟨c, hc⟩ := ev_exists.mp ((hx.fits.and (he.and ha)).mono
    fun h => outward h.1 h.2.1 _ h.2.2 t)
  have hg : ¬ Galaxy i (paneAt c) := by
    rw [galaxy_paneAt_iff] at ht ⊢
    price [ht, hc.mono fun h => h.1]
  price [hc.mono fun h => h.2, slice_bound (temp_cost hx) c,
    (near_iff_slice hf).mp hn c hg, length_bounds]

private theorem poincare₀ [Sparse]
    (hx : OBall coarse (full 2) x 1) (hn : Near x i) (ha : 1 ≲[coarse] A)
    (hl : OBall puff 1 (line x) A) : OBall puff 1 x A := by
  let a : Hy ℝ := antipode (mark i)
  have far : ¬ Galaxy i (paneAt a) := by
    have h : Ev (Period.len / 2 ≤ arc a (mark i)) := .of_forall (arc_antipode _)
    rw [galaxy_paneAt_iff]
    price [h, length_bounds]
  have hu := temp_cost hx
  have hm := (near_iff_slice hu).mp hn a far
  have hc := calories_le_near hu hn ha
  have hv : OBall coarse 1 x 1 :=
    lighten hu (temp.one_le zero_le_one)
  obtain ⟨S, hS⟩ := ev_exists.mp (hx.fits.mono fun h => envelope h a)
  wprice [hv, hm, ha, hc, hl, hS]

/-- Short-time Poincaré at a full Sobolev weight. -/
private theorem poincare [Sparse] {r : ℝ} (hr : r ≤ 1)
    (deep : Deep (I := WaveIx) (MatOp.weight (full r)))
    (hx : OBall coarse (full 3) x 1) (hn : Near x i)
    (ha : 1 ≲[coarse] A) (hd : OBall puff (full r) (opD x) A) :
    OBall puff (full r) x A := by
  let z : Hy Wave := MatOp.weight (full r) x
  have hm : OMB coarse (full r) 1 (MatOp.weight (full (I := WaveIx) r)) 1 :=
    RMB.of_mbd (.of_forall (by intro; simpa using MBd.weight (full (I := WaveIx) r) 1))
  have hz : OBall coarse (full 2) z 1 := by
    rw [ob_iff]
    obtain ⟨s, h, c⟩ := ob_iff.mp (lighten hx (full.mono (show 2 + r ≤ 3 by linarith)))
    refine ⟨s, h.mono fun h => ?_, c⟩
    unfold z
    rw [MatOp.run_weight, ball_weightOp_iff, ← full.add]
    exact h
  have nz : Near z i := hn.op_high (a := .F) deep hm hx (by norm_num) (by linarith)
  have hl : OBall puff 1 (line z) A := by
    rw [ob_iff]
    obtain ⟨s, h, c⟩ := ob_iff.mp hd
    refine ⟨2 * s, h.mono fun h => ?_, by price [c]⟩
    unfold z
    rw [line_weight, MatOp.run_weight]
    exact (ball_line h).weight
  rw [ob_iff]
  obtain ⟨s, h, c⟩ := ob_iff.mp (poincare₀ hz nz ha hl)
  refine ⟨s, h.mono fun h => ?_, c⟩
  unfold z at h
  rwa [MatOp.run_weight, ball_weightOp_iff, one_mul] at h

end

/-! ### Retarded response -/

omit [Scene] in
private theorem integralDays [Moment] : IntegralDays := by
  unfold IntegralDays
  rw [rad_eq, Yradius]
  exact ⟨(⌈M ^ (-1.01 : ℝ)⌉₊ : ℤ), by norm_cast⟩

/-- Free response to a source located at pane `i`. -/
private def response [Moment] (i : Pane) (f : Wave) : Wave :=
  retarded (antipode (mark i)) f

variable [JointAPI] [TimeAPI]

private theorem response_full (i : HPane) (hf : Full f) : Full (response i f) := by
  intro s
  filter_upwards [hf (max s 0 + 2)] with _ h
  exact (ball_retarded integralDays (le_max_right ..) h.self _).fits.wmono
    (full.mono (le_max_left ..))

private theorem response_bound (i : HPane) (hf : OBall coarse (full 10) f 1) :
    OBall coarse (full 8) (response i f) 1 := by
  have h : Ev (0 ≤ Period.rad ∧ Period.rad ≤ Period.len) :=
    .of_forall ⟨Period.rad_pos.le, le_mul_of_one_le_left Period.rad_pos.le
      (by linarith [Real.two_le_pi])⟩
  rw [show (10 : ℝ) = 8 + 2 by norm_num, ob_iff] at hf
  obtain ⟨s, hs, c⟩ := hf
  rw [ob_iff]
  refine ⟨_, hs.mono fun h => ball_retarded integralDays (by norm_num) h _, ?_⟩
  price [h, c, length_bounds]

private theorem solve [BaseAPI] [PaneAPI] [GalaxyAPI] [RoughAPI] [BrightSky]
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hf : Score r f) (hb : OBall coarse (full 10) f 1)
    (hn : Near f i) (hz : Ev (coneCut 0 f = 0)) :
    Score r (response i f) ∧ Near (response i f) i ∧ Ev (opD (response i f) = f) := by
  have bx := response_bound i hb
  have hx : Score r (response i f) := by
    refine ⟨?_, response_full i hf.full, bx⟩
    filter_upwards [hf.musical, hz, bx.fits] with _ h h0 hx
    exact musical_retarded integralDays hr _ h h0
      (hx.wmono (full.one_le (by norm_num)))
  have he : Ev (line (response i f) = f) := hz.mono fun h => line_retarded _ h
  refine ⟨hx, near_energy (lighten bx (full.mono (by norm_num)))
    (temp_cost (lighten hf.bound (full.mono (by norm_num)))) hn he
    (.of_forall (at_retarded integralDays _ _)), ?_⟩
  filter_upwards [hx.musical, he] with _ hx he
  exact (opD_eq hr' hx.cone).trans he

end

/-! ## Conormal response -/

section
open scoped Extensions.Matrix
open RM Ultra Micro Action Years
open scoped FastInstances FastInstances.Normed

open Leak Leak.Rays
open scoped Matrix Matrix.Norms.Elementwise FastInstances.Elementwise ContDiff
sb_fix_matrix

private abbrev Mat := Matrix WaveIx WaveIx ℂ
private abbrev Duo := Sense → ℝ

/-! ### Principal bracket calculation -/

private def diag : Duo →L[ℝ] Mat :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v => Matrix.diagonal fun i => v i.1
    map_add' := by
      intros; ext i j; by_cases i = j <;> simp_all
    map_smul' := by
      intros; ext i j; by_cases i = j <;> simp_all [Complex.real_smul]
  }

private theorem diag_eq (v : Duo) : diag v = Matrix.diagonal (fun i : WaveIx => (v i.1 : ℂ)) := rfl

private theorem diag_mul (v w : Duo) : diag v * diag w = diag (v * w) := by
  simp [diag_eq, Matrix.diagonal_mul_diagonal]

private def flat : Profile Duo := fun q ζ s => free s q ζ

private theorem flat_diag [DispersionAPI] :
    (fun q ζ => diag (flat q ζ)) = (fun _ => freeDiag) := by
  funext q ζ
  simp only [diag_eq, flat, free, dPi_eta, freeDiag]

private def boostMat (j : Fin 3) : V 3 →L[ℝ] Mat :=
  (ContinuousLinearMap.proj j).smulRight (1 : Mat)

private def gather (j : Fin 3) : (Sense → V 3) →L[ℝ] Duo :=
  ContinuousLinearMap.pi fun s =>
    (ContinuousLinearMap.proj j : V 3 →L[ℝ] ℝ).comp (ContinuousLinearMap.proj s)

private def momentum (j : Fin 3) : Profile Mat :=
  fun q p => (Z (.boost j) q ⬝ᵥ p) • (1 : Mat)

private theorem bracket [DispersionAPI] [ZAPI] [SymbolAlg] (j : Fin 3)
    (q : ESU) (p : V 4) (hp : p ≠ 0) :
    poisson (fun _ => freeDiag) (momentum j) q p =
      diag (fun s => poissonAct (free s) boosts q p j) := by
  let : HMul Duo (V 3) (Sense → V 3) := ⟨fun u v s => u s • v⟩
  let : HMul ℝ (V 3) (V 3) := ⟨(· • ·)⟩
  have hf : CmAt ESU 1 (fun y => flat y p) q := by unfold flat free; exact cmAt_const
  have hg : CmAt ESU 1 (fun y => boosts y p) q := by
    refine cmAt_pi.mpr fun i => ?_
    unfold boosts dotProduct
    refine CmAt.sum fun k _ => cmAt_const.mul ?_
    exact cmAt_pi.mp ((ZAPI.cm (.boost i) q).of_le (by simp)) k
  have hf' : DifferentiableAt ℝ (flat q) p := by
    refine differentiableAt_pi.mpr fun s => ?_
    have d := DispersionAPI.dispersion.self_of_nhds.smooth s p hp
    exact (d.differentiableAt (by simp)).comp p
      ((differentiableAt_const _).prodMk differentiableAt_id)
  have hg' : DifferentiableAt ℝ (boosts q) p := by unfold boosts dotProduct; fun_prop
  have hc (u : Duo) (v : V 3) :
      diag u * boostMat j v = (diag.comp (gather j)) (u * v) := by
    change diag u * ((v j) • 1) = diag (fun s => u s * v j)
    rw [mul_smul_comm, mul_one, ← map_smul]
    congr 1
    funext s; exact mul_comm _ _
  have he : (fun y ξ => boostMat j (boosts y ξ)) = momentum j := by
    funext y ξ
    rw [momentum, dotProduct_comm]
    rfl
  rw [← he, ← flat_diag, poisson_map _ _ _ hc hf hg hf' hg',
    ContinuousLinearMap.comp_apply]
  congr 1
  funext s
  have h := poisson_map (ContinuousLinearMap.proj s) (.id ℝ (V 3)) (ContinuousLinearMap.proj s)
    (fun _ _ => rfl) hf hg hf' hg'
  exact congrFun h.symm j

private abbrev Op := COp WaveIx WaveIx

/-- The three boosts. -/
private def boost [Period] (j : Fin 3) : Op :=
  momOp (Z (.boost j))

private theorem move [Period] [RoughAPI] {j : Fin 3} (hp : Per (Z (.boost j)))
    (hc : Cm ESU 1 (Z (.boost j))) (M : Mat) :
    matrixOp (fun _ => M) ⊚ boost j = boost j ⊚ matrixOp (fun _ => M) := by
  have h := momOp_comm_matrixOp (a := fun _ => M) hp hc (fun _ => rfl) (fun _ => cmAt_const)
  have e : vfDer (Z (.boost j)) (fun _ => M) = 0 := by
    funext p
    simp [vfDer, Ederiv, frD, mderiv, Function.comp_def]
  rw [e, map_zero, smul_zero] at h
  exact (sub_eq_zero.mp h).symm

private theorem move' [Period] [BaseAPI] (r : ℝ) :
    matrixOp (fun _ => r • (1 : Mat)) ⊚ opD = opD ⊚ matrixOp (fun _ => r • (1 : Mat)) := by
  have e : (fun _ : ESU => r • (1 : Mat)) = (r : ℂ) • (fun _ => (1 : Mat)) := by
    funext; rw [Pi.smul_apply, Complex.coe_smul]
  rw [e, map_smul, matrixOp_one, MatOp.smul_mul, MatOp.mul_smul, MatOp.one_mul, MatOp.mul_one]

private theorem evAll {I : Type} [Finite I] {p : I → Hy Prop}
    (h : ∀ i, Ev (p i)) : Ev (∀ i, p i) :=
  Filter.eventually_all.mpr h

section
variable [Request] [Design] [Scene] [SymbolAPI] [ZAPI]

private theorem boost_principal (j : Fin 3) :
    Principal .base 1 1 (boost j) (momentum j) :=
  SymbolAPI.principal_momOp (ZAPI.coeff _)

variable [ConeAPI] [BaseAPI] [RoughAPI]

private theorem comm_principal (j : Fin 3) :
    Principal .base 1 1 (Complex.I • (opD ⊚ boost j - boost j ⊚ opD))
      (poisson (fun _ => freeDiag) (momentum j)) := by
  have h := principal_opD.comm (boost_principal j) ?_ ?_ ?_
  · norm_num at h
    exact h
  · exact .of_forall (by
      intros; rw [momentum, mul_smul_comm, smul_mul_assoc, mul_one, one_mul])
  · exact (ZAPI.coeff (b := .base) (.boost j)).per.mono fun hp _ _ _ =>
      move hp (fun q => (ZAPI.cm _ q).of_le (by simp)) _
  · exact .of_forall (fun _ _ _ => move' _)

variable [Stage] [Divides] [DispersionAPI] [SymbolAlg]

private theorem comm_factor (j : Fin 3) :
    ∃ C : Hy Op, Smooth .base 1 0 C ∧
      Smooth .base 1 0 (Complex.I • (opD ⊚ boost j - boost j ⊚ opD) - C ⊚ opD) := by
  choose c hc he using Divides.conformal
  let g : Hy (Profile (Sense → V 3)) := fun q ζ s => c s q ζ
  let a : Hy (Profile Mat) := fun q ζ => diag (gather j (g q ζ))
  have hg : Symbol .base 1 0 g := Symbol.pi hc
  have ha : Symbol .base 1 0 a := (hg.map (gather j)).map diag
  have ca := ha.principal_leftOp
  refine ⟨leftOp a, ca.smooth, ?_⟩
  have h := ca.mul principal_opD
  simp only [mul_one, zero_add] at h
  have h := (comm_principal j).sub h
  have u := (h.congr_high Symbol.zero 0 ?_).lower Symbol.zero
  · rwa [sub_self] at u
  filter_upwards [evAll he] with _ he
  intro q ζ hp
  rw [Pi.sub_apply, Pi.sub_apply, sub_eq_zero, bracket _ _ _ (norm_pos_iff.mp hp),
    show freeDiag ζ = diag (flat q ζ) from congrFun (congrFun flat_diag.symm q) ζ]
  dsimp only [a]
  rw [diag_mul]
  congr 1
  funext s
  rw [he s q ζ (norm_pos_iff.mp hp)]
  exact mul_comm _ _

end

/-! ### Locality gates -/

section
open scoped DiagGate
variable [Request] [Design]

public class ExtraDeep [Scene] : Prop where
  frac : Deep (MatOp.weight (full (I := WaveIx) 0.01))
  one : Deep (MatOp.weight (full (I := WaveIx) 1))
  boost (j : Fin 3) : Deep (momOp (I := WaveIx) (Z (.boost j)))

@[diag_gate]
public theorem extraDeep [Blocks] [SpectralAPI] [GalaxyAPI] [ZAPI] [RoughAPI] :
    DiagGate ExtraDeep := by
  have w (r : ℝ) : DiagGate (Deep (MatOp.weight (full (I := WaveIx) r))) := by
    refine deep_station (MatOp.weight (full (I := WaveIx) r)) r ?_
    intro
    have h := (principal_lam (I := WaveIx) (f := fun _ => 1) contDiff_const
      ⟨1, 0, fun _ _ => rfl⟩ r (d := 1) (.of_forall zero_lt_one)).smooth
    simpa only [Complex.real_smul, mul_one] using! h
  have b : DiagGate (∀ j, Deep (boost j)) := DiagGate.all fun j =>
    deep_transfer (boost j)
      (deep_block (ZAPI.coeff (.boost j)).rough_momOp (.refl _))
  exact (((w _).and (w _)).and b).mono fun h => ⟨h.1.1, h.1.2, h.2⟩

end

/-! ### Factor the perturbation -/

private abbrev Slot := Option (Fin 3)

private def letter [Period] : Slot → Op
  | none => opD
  | some j => boost j

private def badge : Slot → Profile Duo
  | none => flat
  | some j => fun q ζ _ => boosts q ζ j

private def glyph (j : Slot) : Profile Mat :=
  fun q ζ => diag (badge j q ζ)

private theorem sub_sym [StagePt] (t : Bool) (p : ESU) (ζ : V 4) :
    subSym symPi t p ζ = diag (fun s => disp s t p ζ - free s p ζ) := by
  change _ = diag ((fun s => disp s t p ζ) - fun s => free s p ζ)
  simp only [subSym, splitSym, emptySym, symPi, Matrix.transpose_one, one_mul, mul_one,
    map_sub, diag_eq, disp, free, splitMetric, Pi.sub_apply]

private theorem momentum_glyph (j : Fin 3) : glyph (some j) = momentum j := by
  funext q ζ
  rw [glyph, momentum, dotProduct_comm, diag_eq]
  ext x y
  by_cases x = y <;> simp_all [badge, boosts, Complex.real_smul]

variable [Request] [Design] [Scene]

private theorem letter_principal [SymbolAPI] [ZAPI] [ConeAPI] [DispersionAPI] (j : Slot) :
    Principal .base 1 1 (letter j) (glyph j) := by
  cases j with
  | none =>
      simp only [show glyph none = (fun _ => freeDiag) from flat_diag]
      exact principal_opD
  | some j =>
      simp only [momentum_glyph]
      exact boost_principal _

private theorem proj_twin {a : Hy (Split (V 3))} (h : Twin .base kitSize a) (j : Fin 3) :
    Twin .base kitSize (fun t q p => a t q p j) :=
  ⟨fun t => (h.symbol t).map (ContinuousLinearMap.proj j),
    h.seam.mono fun h q p hp he => congrFun (h q p hp he) j⟩

private theorem diag_twin {a : Sense → Hy (Split ℝ)} (h : ∀ s, Twin .base kitSize (a s)) :
    Twin .base kitSize (fun t q p => diag (fun s => a s t q p)) :=
  ⟨fun t => Symbol.map diag (Symbol.pi fun s => (h s).symbol t),
    (evAll (fun s => (h s).seam)).mono fun h q p hp he =>
      congrArg diag (funext fun s => h s q p hp he)⟩

private theorem glyph_split [Stage] [Divides] :
    ∃ a : Hy (Slot → Split Mat), (∀ j, Twin .base kitSize (a j)) ∧
      Ev (∀ t p, onSide t p → ∀ ζ, ζ ≠ 0 →
        subSym symPi t p ζ = ∑ j, a j t p ζ * glyph j p ζ) := by
  choose c b hc hb he using Divides.divide
  let a (s : Sense) (j : Slot) : Hy (Split ℝ) :=
    j.elim (b s) (fun i t p ζ => c s t p ζ i)
  refine ⟨fun j t p ζ => diag (fun s => a s j t p ζ), fun j => diag_twin ?_, ?_⟩
  · intro s
    cases j with
    | none => exact hb _
    | some i => exact proj_twin (hc _) _
  filter_upwards [evAll he] with _ he
  intro t p hp ζ hz
  simp only [sub_sym, glyph, diag_mul, ← map_sum]
  congr 1
  funext s
  rw [Fintype.sum_option, he s t p hp ζ hz, Pi.add_apply, Finset.sum_apply]
  exact add_comm _ _

private theorem twins_quant [PairAPI] {a : Hy (Split Mat)} (ha : Twin .base kitSize a) :
    ∃ (T : Hy Op) (V : Hy (Bool → Op)), Paired .base kitSize 0 .F .F 1 T V ∧
      ∀ t, Principal .base kitSize 0 (V t) (a t) := by
  obtain ⟨T, V, h, p⟩ := Sewn.quant_ff ha.symbol (show (0 : ℝ) < 100 by norm_num)
    (ha.seam.mono fun h q p hp => h q p (norm_pos_iff.mp (by linarith)))
  exact ⟨T, V, h.toPaired, p⟩

private theorem factor [Stage] [Kit] [KitSym] [Gloss] [KitGloss] [SymbolAPI] [ZAPI]
    [ConeAPI] [DispersionAPI] [Divides] [SeamAPI] [PairAPI] :
    ∃ T : Slot → Hy Op, (∀ j, Rough .base kitSize 0 .F .F (T j)) ∧
      Rough .base kitSize 0 .F .F (opPi - opD - ∑ j, T j ⊚ letter j) := by
  obtain ⟨a, ha, he⟩ := glyph_split
  choose T V hT hV using fun j => twins_quant (ha j)
  refine ⟨T, fun j => (hT j).rough, ?_⟩
  have hp : Paired .base kitSize 1 .F .F 1 (∑ j, T j ⊚ letter j)
      (fun t => ∑ j, V j t ⊚ letter j) := by
    apply Paired.sum
    intro j _
    simpa only [zero_add, mul_one] using (hT j).mul (.smooth_ff (letter_principal j).smooth)
  have hq (t : Bool) : Principal .base kitSize 1 (∑ j, V j t ⊚ letter j)
      (∑ j, fun p ζ => a j t p ζ * glyph j p ζ) := by
    apply Principal.sum
    intro j _
    simpa only [zero_add, mul_one] using (hV j t).mul (letter_principal j)
  have h := KitGloss.pi_sub
  have r := ((h.toPaired.depth (by decide)).sub hp).lower_ff le_rfl
    (fun t => (h.principal t).sub (hq t)) ?_
  · rwa [sub_self] at r
  filter_upwards [he] with _ he
  intro t p hp ζ hz
  simp only [Pi.sub_apply, Finset.sum_apply, sub_eq_zero]
  exact he t p hp ζ (norm_pos_iff.mp (by linarith))

/-! ### Charge the response -/

open scoped Bay Action.KitPrice

variable [RoughAPI] {x : Hy Wave} {i : HPane} {A C : Hy ℝ} {b : Budget} {T : Hy (COp WaveIx WaveIx)}

private theorem charge_op {o s t : ℝ} (h : Shift .base C o .F .F T)
    (hx : OBall b (full s) x A) (hs : t + o ≤ s) :
    OBall b (full t) (T x) (C * A) :=
  ((h.mono_budget (Budget.base_le b)).omb hs).ap hx

private theorem keep {o s t : ℝ} (h : Shift .base 1 o .F .F T)
    (hx : OBall b (full s) x A) (hs : t + o ≤ s) :
    OBall b (full t) (T x) A := by
  simpa only [one_mul] using charge_op h hx hs

private theorem keep_near [GalaxyAPI] [BrightSky] {s : ℝ} (h : Shift .base 1 1 .F .F T)
    (deep : Deep T) (hn : Near x i) (hx : OBall coarse (full s) x 1) (hs : 1 < s) :
    Near (T x) i :=
  hn.op_high deep (h.mono_budget (Budget.base_le _)).omb_one hx (by linarith) hs

variable [SymbolAPI] [ZAPI] [ConeAPI] [DispersionAPI] [Stage] [Divides]

private theorem comm_price [BaseAPI] [SymbolAlg] (j : Fin 3) (hx : Full x)
    (px : OBall puff (full 0.01) x A)
    (pd : OBall puff (full 0.01) (opD x) A)
    (pz : OBall puff (full 0.01) (boost j (opD x)) A) :
    OBall puff (full 0.01) (opD (boost j x)) A := by
  obtain ⟨R, hr, hs⟩ := comm_factor j
  have cr := keep hr.rough.shift pd (show (0.01 : ℝ) + 0 ≤ 0.01 by norm_num)
  have cs := keep hs.rough.shift px (show (0.01 : ℝ) + 0 ≤ 0.01 by norm_num)
  have hd := principal_opD.smooth.rough.shift.ready
  have hb := (boost_principal j).smooth.rough.shift.ready
  have g : OBall puff (full 0.01)
      (Complex.I • (opD (boost j x) - boost j (opD x))) A := by
    apply (cs.add cr).congr
    filter_upwards [hr.rough.shift.ready.mul_ap hd hx, hd.mul_ap hb hx, hb.mul_ap hd hx]
      with _ h h₁ h₂
    rw [MatOp.sub_ap, h, sub_add_cancel, MatOp.smul_ap, MatOp.sub_ap, h₁, h₂]
  have u : OBall puff (full 0.01)
      (Complex.I⁻¹ • (Complex.I • (opD (boost j x) - boost j (opD x)))) A := by wprice [g]
  simpa only [inv_smul_smul₀ Complex.I_ne_zero, sub_add_cancel] using u.add pz

variable [Kit] [KitSym] [Gloss] [KitGloss] [SeamAPI] [PairAPI]

private theorem perturb_price (hx : Full x)
    (px : OBall puff (full 0.01) x A)
    (pl : ∀ j, OBall puff (full 0.01) (letter j x) A) :
    OBall puff (full 0.01) (opPi x - opD x) (kitSize * A) := by
  obtain ⟨T, hT, r⟩ := factor
  have pt : OBall puff (full 0.01) (∑ j, (T j ⊚ letter j) x) (kitSize * A) := by
    apply RBall.sum
    intro j _
    apply (charge_op (hT j).shift (pl j) (by norm_num)).congr
    exact ((hT j).shift.ready.mul_ap (letter_principal j).smooth.rough.shift.ready hx).mono
      fun h => h.symm
  apply ((charge_op r.shift px (by norm_num)).add pt).congr
  exact .of_forall (by intro; rw [MatOp.sub_ap, MatOp.sum_ap, sub_add_cancel, MatOp.sub_ap])

/-- Controlled remainder. -/
private structure Packet (i : HPane) (ε : Hy ℝ) (g : Hy Wave) : Prop where
  musical : Ev (Musical 0.2 g)
  bound : OBall coarse (RM.full 7) g 1
  near : Near g i
  price : OBall puff (RM.full 0.01) g ε

variable [BaseAPI] [SymbolAlg] [GalaxyAPI] [BrightSky] [PaneAPI]
  [JointAPI] [TimeAPI] [ExtraDeep] [Sparse] [KitCost] [KitBasic] [Harness.Path]

/-- First retarded response. -/
private theorem conormal {ε : Hy ℝ} {f f₀ : Hy Wave} (h : Parcel i ε f f₀) :
    Score 0.1 (response i f₀) ∧ Near (response i f₀) i ∧
      OBall puff (full 0.01) (response i f₀) (ε / Real.sqrt M) ∧
      Packet i ε (f - opPi (response i f₀)) := by
  obtain ⟨hx, hn, he⟩ := solve (by norm_num) (by norm_num) h.score₀ h.bound₀ h.near₀ h.zero₀
  let x : Hy Wave := response i f₀
  let A : Hy ℝ := ε / Real.sqrt M
  have ha : 1 ≲[coarse] A := by unfold A; price [h.size]
  have pd : OBall puff (full 0.01) (opD x) A := h.price₀.congr (he.mono Eq.symm)
  have px := poincare (by norm_num) ExtraDeep.frac
    (lighten hx.bound (full.mono (by norm_num))) hn ha pd
  refine ⟨hx, hn, px, ?_⟩
  have pl (j : Slot) : OBall puff (full 0.01) (letter j x) A := by
    cases j with
    | none => exact pd
    | some j =>
        have L := (boost_principal j).smooth.rough.shift
        have hz : Near (boost j x) i :=
          keep_near L (ExtraDeep.boost j) hn hx.bound (by norm_num)
        apply poincare (by norm_num) ExtraDeep.frac (keep L hx.bound (by norm_num)) hz ha
        exact comm_price j hx.full px pd ((h.move₀ j).congr
          (he.mono fun e => congrArg (boost j).run e.symm))
  have pb : OBall puff (full 0.01) (opPi x - f₀) ε := by
    apply ((perturb_price hx.full px pl).trans (by unfold A; price [])).congr
    exact he.mono fun e => congrArg _ e
  have P := KitCost.pi.shift
  have wide : (0.1 : ℝ) ≤ 0.2 := by norm_num
  constructor
  · filter_upwards [(h.score.mono wide).musical,
      pi_musical _ 0.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hx.full hx.musical] with _ hf hp
    exact hf.sub hp
  · exact (lighten h.score.bound (full.mono (by norm_num))).sub (keep P hx.bound (by norm_num))
  · exact h.near.sub (keep_near P KitCost.pi_deep hn hx.bound (by norm_num))
  · simpa using h.approx.sub pb

end

/-! ## Replaying low-frequency kicks -/

section
open scoped Ultra.Auction
open RM Ultra Micro Action Years
open scoped FastInstances FastInstances.Normed

open Wave.WStable
open scoped FastInstances.Euclidean

variable [Request] [Design]

section
variable [Moment]

private def cap : ℝ := mid ^ (0.1 : ℝ)

private def band (r : ℝ) : COp WaveIx WaveIx :=
  csp (fun _ _ n => if n ≤ r then 1 else 0)

private def trim : COp WaveIx WaveIx := band cap

/-- Localized replay carrier. -/
private def beta (i : Pane) (r : Tune) : Wave :=
  paneStep⁻¹ • pane i (mix r)

/-- Replayed tune. -/
private def kick (g : Wave) : Tune := valve (net g)

/-- Net-zero forcing to clear. -/
private def chord (i : Pane) (g : Wave) : Wave :=
  trim g - beta i (kick g)

variable [JointAPI]

/-! ### The low pass -/

private theorem row : trim.RowFin := by unfold trim band; joint_norm; exact rowFin_cjoint _

private theorem musical_trim [BaseAPI] {x : Wave} {a : ℝ} (h : Musical a x) :
    Musical a (trim x) := by
  have inv : reflectWave .wall ⊚ trim = trim ⊚ reflectWave .wall := reflectWave_mul_csp ..
  have e : cbarMat trim = trim := by
    unfold trim band
    joint_norm
    apply cjoint_congr
    intros
    split <;> simp
  exact ⟨h.cone.map_csp _, h.tt.map_csp _,
    by rw [← (rowFin_reflectWave _).mul_ap, inv, row.mul_ap, h.mirror],
    by rw [← cbarMat_ap_cbar (.of_rowFin row), e, h.real]⟩

private theorem mbd_trim : MBd 1 1 trim 1 := by
  simpa only [trim, band, full.zero] using mbd_csp (f := fun _ _ n => if n ≤ cap then 1 else 0)
    zero_le_one (by intros; split <;> simp) 0

private theorem bernstein {s : ℝ} (hs : 0 ≤ s) :
    MBd 1 (full s) (trim ⊚ coneCut 1) ((21 * cap) ^ s) := by
  have pos : 0 < cap := Real.rpow_pos_of_pos mid_pos _
  unfold trim band; joint_norm
  apply mbd_cjoint _ (by positivity)
  intro q p k hk _ hd h
  rw [full_apply, lam_same hk hd]
  split_ifs with hl hc <;> simp
  · exact Real.rpow_le_rpow (lam_pos _).le
      ((lam_cone le_rfl h hc).trans (by linarith only [freq_lower h, hl])) hs
  all_goals positivity

private theorem tail : MBd (full 0.01) 1 (1 - trim) ((3 / cap) ^ (0.01 : ℝ)) := by
  have pos : 0 < cap := Real.rpow_pos_of_pos mid_pos _
  unfold trim band; joint_norm
  apply mbd_cjoint _ (by positivity)
  intro q p k _ _ _ h
  rw [full_apply]
  split
  · simp
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (lam_pos _).le _)
  · rename_i hl
    have h' : cap ≤ 3 * lam p.1 := by
      linarith only [hl, vol_le_slam h, slam_le_lam p.1]
    simp
    aprice [h', pos]

private theorem trim_sq (x : Wave) : trim (trim x) = trim x := by
  have e : trim ⊚ trim = trim := by
    unfold trim band; joint_norm
    apply cjoint_congr; intros; split <;> simp
  rw [← row.mul_ap, e]

private theorem pane_trim [GalaxyAPI] (i : Pane) (x : Wave) :
    pane i (trim x) = trim (pane i x) := by
  have e : trim ⊚ pane i = pane i ⊚ trim := by
    unfold trim band csp
    exact (pane_narrow i).spatial _
  rw [← row.mul_ap, e, (pane_narrow i).rowFin.mul_ap]

private theorem net_trim [Mode] (g : Wave) : net (trim g) = kick g := by
  unfold trim band kick valve
  rw [net_csp]
  rfl

private theorem pass (h : cap ≤ mid) {x : Wave} (hx : trim x = x) :
    band mid (coneCut 0 x) = coneCut 0 x := by
  have eqn : band mid ⊚ (coneCut 0 ⊚ trim) = coneCut 0 ⊚ trim := by
    unfold trim band; joint_norm
    apply cjoint_congr
    intros
    split
    · exact one_mul _
    · rename_i hn
      rw [ite_eq_right (mt (fun h' => le_trans h' h) hn), mul_zero, mul_zero]
  have r : (band mid).RowFin := by unfold band; joint_norm; exact rowFin_cjoint _
  rw [← hx, ← (rowFin_coneCut _).mul_ap, ← r.mul_ap, eqn]

variable [Mode]

/-- No resonant obstruction for low packets with net zero, by spatial
completeness (positive mirror TT) and resonance uniqueness. -/
private theorem unobstructed [BaseAPI] [TimeAPI] (h : cap ≤ mid)
    {x : Wave} (hx : trim x = x) {a : ℝ} (hm : Musical a x) (hn : net x = 0) :
    coneCut 0 x = 0 := by
  let y := coneCut 0 x
  have ny : net y = 0 := by
    unfold y coneCut spectralCut
    rw [net_csp, hn, map_zero]
  have ty : IsTT y := hm.tt.map_csp _
  have my : reflectWave .wall y = y := by
    unfold y
    rw [← (rowFin_reflectWave _).mul_ap, reflectWave_mul_coneCut,
      (rowFin_coneCut _).mul_ap, hm.mirror]
  let r := audible 0 y
  have s : atTime (mix r) 0 = atTime y 0 := by
    rw [Mode.atTime_mix]
    unfold r
    rw [audible_apply, Mode.mixAt_hear, ← slice_reflect, my]
    rw [← two_smul ℂ, inv_smul_smul₀ two_ne_zero, ← slice_tt, ty.fixed, ← slice_csp]
    exact congrArg (fun z => atTime z 0) (pass h hx)
  have e : y = mix r :=
    sub_eq_zero.mp (no_resonance integralDays ((inCone_coneCut 0 x).sub (Mode.cone_mix _ le_rfl))
      (t := 0) (by rw [map_sub, Pi.sub_apply]; exact sub_eq_zero.mpr s.symm))
  rw [e, Mode.net_mix] at ny
  have rz := (smul_eq_zero.mp ny).resolve_left (Complex.ofReal_ne_zero.mpr Yperiod_pos.ne')
  exact e.trans (by rw [rz, map_zero])

/-! ### Localized replay -/

variable [GalaxyAPI]

private theorem odd_beta (i : Pane) (r : Tune) :
    oddPart (beta i r) = beta i (oddTune r) := by
  rw [beta, beta, oddPart.run.map_smul_of_tower, narrow_odd (pane_narrow i),
    oddTune_ap, oddPart_ap, Mode.inversion_mix, mix.map_smul_of_tower, map_sub]

private theorem trim_beta (i : Pane) (g : Wave) :
    trim (beta i (kick g)) = beta i (kick g) := by
  have tm : trim (mix (kick g)) = mix (kick g) := by
    unfold trim band; rw [Mode.csp_mix]
    change mix (valve (kick g)) = _
    unfold kick valve
    rw [Tune.cut_cut, min_self]
  rw [beta, trim.run.map_smul_of_tower, ← pane_trim, tm]

private theorem musical_beta [BaseAPI] {g : Wave} (hg : Musical 0.2 g) (i : Pane) :
    Musical 0.2 (beta i (kick g)) := by
  have hr : Tune.rev (kick g) = kick g := by
    unfold kick valve
    rw [Tune.rev_cut, ← net_cbar, hg.real]
  have m : Musical 0 (mix (kick g)) :=
    ⟨Mode.cone_mix _ le_rfl, Mode.tt_mix _, Mode.mirror_mix _, by rw [Mode.cbar_mix, hr]⟩
  exact ((m.pane i).mono (by norm_num)).rsmul _

variable [TimeAPI]
open MeasureTheory

omit [JointAPI] in
private theorem replay (i : Pane) (r : Tune) :
    net (beta i r) = r ∧ Ball 1 (beta i r) (2 * ‖r‖) := by
  let x := pane i (mix r)
  have fm := (Mode.finite_mix r).fits 1
  have sh := (pane_narrow i).toShutter
  have f : Fits 1 x := sh.mbd.maps.ap fm
  have mass : (∫ t, paneFn i t ∂timeVol) = paneStep := by
    simpa only [timeVol, zero_add] using integral_paneFn i 0
  have slice (t) : atTime x t = paneFn i t • mixAt t r := by
    rw [← Mode.atTime_mix]
    exact shutter_slice sh fm t
  constructor
  · have e (t) : audible t x = paneFn i t • r := by
      rw [audible_apply, slice, (hear t).map_smul_of_tower, Mode.hear_mixAt]
    rw [beta, net.map_smul_of_tower, Mode.net_integral x f]
    simp_rw [e]
    rw [integral_smul_const, mass, inv_smul_smul₀ paneStep_pos.ne']
  · have le : wnorm 1 x ≤ ‖r‖ := by
      apply le_of_sq_le_sq _ (norm_nonneg _)
      apply le_trans _ (mul_le_of_le_one_left (sq_nonneg _) paneStep_le)
      rw [wnorm_sq_eq_atTime_one f, ← mass, ← integral_mul_const]
      apply integral_mono (tl2_atTime_one f).integrable
        ((memLp_one_iff_integrable.mp (memLp_timeVol sh.smooth.continuous)).mul_const _)
      intro t
      dsimp only
      rw [slice, wnorm_rsmul ((Mode.finite_mixAt t r).fits _), Mode.wnorm_mixAt, mul_pow]
      aprice [paneFn_nonneg i t, sh.bound t]
    change Ball 1 (paneStep⁻¹ • x) _
    wprice [f.self.mono le, paneStep_ge]

private theorem finish {i : Pane} {x : Wave} {r q : Tune} {B : ℝ}
    (h : ‖q - r‖ ≤ B / 10)
    (b : Ball 1 (x - beta i r) (B / 10)) (n : ‖net (x - beta i r)‖ ≤ B / 10) :
    wnorm 1 (oddPart x) ≤ 8 * ‖oddTune q‖ + B ∧
      ‖net (oddPart x) - oddTune q‖ ≤ B := by
  have bp : 0 ≤ B := by linarith [norm_nonneg (q - r)]
  constructor
  · have e : Ball 1 (oddPart x - beta i (oddTune r)) (B / 10) := by
      rw [← odd_beta, ← map_sub]
      wprice [b, mbd_oddPart]
    have p := e.add (replay i (oddTune r)).2
    rw [sub_add_cancel] at p
    have d : ‖oddTune q - oddTune r‖ ≤ B / 10 := by
      rw [← map_sub]; exact (norm_oddTune_le _).trans h
    exact p.wnorm_le.trans (by
      linarith [norm_sub_norm_le (oddTune r) (oddTune q), norm_nonneg (oddTune q),
        norm_sub_rev (oddTune r) (oddTune q)])
  · rw [map_sub, (replay ..).1] at n
    rw [net_odd, ← map_sub]
    exact (norm_oddTune_le _).trans ((norm_sub_le_norm_sub_add_norm_sub _ r _).trans (by
      rw [norm_sub_rev r]; linarith))

end

open scoped Bay Years.TimePrice Action.KitPrice
attribute [local price_def] cap

variable [Scene] {i : HPane} {ε A : Hy ℝ} {g x y : Hy Wave}

private abbrev Size (ε : Hy ℝ) := Ev (m * M ≤ ε ∧ ε ≤ m * M ^ (-2 : ℝ))

private theorem temper {s : ℝ} (hx : OBall coarse (full s) x 1) (hs : 1 ≤ s) :
    OBall coarse (temp 1) x 1 :=
  lighten hx ((temp_le_full zero_le_one).trans (full.mono hs))

private theorem plain {s : ℝ} (hx : OBall puff (full s) x A) (hs : 0 ≤ s) :
    OBall puff 1 x A :=
  lighten hx (full.one_le hs)

/-- Small L² charge with enough global control and localization to also
charge the net. -/
private structure Quiet (i : HPane) (A : Hy ℝ) (x : Hy Wave) : Prop where
  near : RM.Near x i
  bound : OBall coarse (temp 1) x 1
  price : OBall puff 1 x A

private theorem quiet (hg : Packet i ε g) : Quiet i ε g :=
  ⟨hg.near, temper hg.bound (by norm_num), plain hg.price (by norm_num)⟩

section
variable [TimeAPI] [PaneAPI] [GalaxyAPI] [BrightSky] [RoughAPI] [Sparse]

private theorem Quiet.diet (hx : Quiet i A x) (ha : 1 ≲[coarse] A) :
    calories x ≲[puff] A := by
  have h : Ev (0 ≤ calories x) := .of_forall (calories_nonneg _)
  wprice [hx.price, h, calories_le_near hx.bound hx.near ha]

private theorem Quiet.heard [ModeAPI] (hx : Quiet i A x) (ha : 1 ≲[coarse] A) :
    ‖net x‖ ≲[puff] A := by
  price [hx.bound.fits.mono norm_net_le, hx.diet ha]
end

/-! ### Low charges and the second response -/

private structure Low (i : HPane) (ε : Hy ℝ) (x : Hy Wave) : Prop where
  musical : Ev (Musical 0.2 x)
  fixed : Ev (trim x = x)
  near : RM.Near x i
  price : OBall puff 1 x ε

variable [JointAPI]

private theorem Low.up (hx : Low i ε x) {s : ℝ} (hs : 0 ≤ s) :
    OBall puff (full s) x ((21 * cap)^s * ε) := by
  have e : Ev ((trim ⊚ coneCut 1) x = x) := by
    filter_upwards [hx.musical, hx.fixed] with _ m f
    rw [row.mul_ap, (m.cone.mono (by norm_num : (0.2 : ℝ) ≤ 1)).fixed, f]
  apply RBall.congr _ e
  have b : Ev (MBd 1 (full s) (trim ⊚ coneCut 1) ((21 * cap)^s)) := .of_forall (bernstein hs)
  wprice [b, hx.price]

private theorem Low.full (hx : Low i ε x) : Full x := by
  intro s
  exact (lighten (hx.up (le_max_right s 0)) (RM.full.mono (le_max_left s 0))).fits

private theorem Low.bound [Sparse] (hx : Low i ε x) (he : Size ε) :
    OBall coarse (RM.full 10) x 1 := by
  wprice [hx.up (by norm_num : (0 : ℝ) ≤ 10), he]

variable [GalaxyAPI] [BaseAPI]

private theorem low_trim (hg : Packet i ε g) : Low i ε (trim g) := by
  have b : Ev (MBd 1 1 trim 1) := .of_forall mbd_trim
  refine ⟨hg.musical.mono musical_trim, .of_forall (trim_sq _), ?_, ?_⟩
  · intro j hj
    apply RBall.congr _ (.of_forall (pane_trim j g).symm)
    wprice [hg.near j hj, b]
  · wprice [(quiet hg).price, b]

variable [TimeAPI] [PaneAPI] [ModeAPI] [RoughAPI] [BrightSky] [Sparse]

private theorem low_beta (hg : Packet i ε g) (he : Size ε) : Low i ε (beta i (kick g)) := by
  have kl : Ev (‖kick g‖ ≤ ‖net g‖) := .of_forall (Tune.norm_cut_le ..)
  have k : ‖kick g‖ ≲[puff] ε := by price [kl, (quiet hg).heard (by price [he])]
  refine ⟨hg.musical.mono (fun h => musical_beta h _), .of_forall (trim_beta ..), ?_, ?_⟩
  · have mb : Ev (Ball 1 (mix (kick g)) (Real.sqrt Yperiod * ‖kick g‖)) :=
      .of_forall (((Mode.finite_mix _).fits _).self.mono (Mode.wnorm_mix _).le)
    have sm : OBall coarse 1 (mix (kick g)) 1 := by wprice [mb, k, he, Yperiod_bounds]
    apply (near_pane i sm).smul_real
    have le : Ev (1 / 2 ≤ paneStep) := .of_forall paneStep_ge
    price [le]
  · have b : Ev (Ball 1 (beta i (kick g)) (2 * ‖kick g‖)) := .of_forall (replay ..).2
    wprice [b, k]

private theorem second [ExtraDeep] (hg : Packet i ε g) (he : Size ε) :
    let z : Hy Wave := response i (chord i g)
    Score 0.2 z ∧ RM.Near z i ∧ OBall puff (full 1) z (cap * ε) ∧
      Ev (opD z = chord i g) := by
  have t := low_trim hg
  have b := low_beta hg he
  have c : Low i ε (chord i g) :=
    ⟨(t.musical.and b.musical).mono fun h => h.1.sub h.2,
      (t.fixed.and b.fixed).mono fun h => by rw [chord, map_sub, h.1, h.2],
      t.near.sub b.near, t.price.sub b.price⟩
  have free : Ev (coneCut 0 (chord i g) = 0) := by
    filter_upwards [show Ev (cap ≤ mid) by price [], c.fixed, c.musical] with _ h h₁ h₂
    exact unobstructed h h₁ h₂ (by rw [chord, map_sub, net_trim, (replay ..).1, sub_self])
  have sc : Score 0.2 (chord i g) :=
    ⟨c.musical, c.full, lighten (c.bound he) (full.mono (by norm_num))⟩
  obtain ⟨sz, nz, eqn⟩ := solve (by norm_num) (by norm_num) sc (c.bound he) c.near free
  refine ⟨sz, nz, poincare le_rfl ExtraDeep.one
    (lighten sz.bound (full.mono (by norm_num))) nz (by price [he]) ?_, eqn⟩
  exact ((c.up zero_le_one).trans (by price [])).congr (eqn.mono Eq.symm)

variable [Kit] [KitCost]
section
variable [Stage] [KitSym] [Gloss] [KitGloss]

/-- Error after replay: discarded high frequencies, and operator
perturbation applied to the second response (here no conormal control
is required). -/
private theorem residual (hg : Packet i ε g) (he : Size ε)
    {z : Hy Wave} (sz : Score 0.2 z) (nz : RM.Near z i)
    (pz : OBall puff (full 1) z (cap * ε)) (eqn : Ev (opD z = chord i g)) :
    Quiet i (mid ^ (-0.001 : ℝ) * ε) (g - opPi z - beta i (kick g)) := by
  have b := low_beta hg he
  have s := KitCost.pi.shift
  have nz' := keep_near s KitCost.pi_deep nz sz.bound (by norm_num)
  refine ⟨(hg.near.sub nz').sub b.near,
    ((quiet hg).bound.sub (temper (keep s sz.bound (by norm_num)) le_rfl)).sub
      (temper (b.bound he) (by norm_num)), ?_⟩
  have t : OBall puff 1 ((1 - trim) g) (mid ^ (-0.001 : ℝ) * ε) := by
    have h : Ev (MBd (full 0.01) 1 (1 - trim) ((3 / cap) ^ (0.01 : ℝ))) := .of_forall tail
    wprice [hg.price, h]
  have p := plain (charge_op KitGloss.pi_sub.rough.shift pz (by norm_num)) le_rfl
  apply (t.sub (p.trans (by price []))).congr
  filter_upwards [eqn] with _ eqn
  rw [MatOp.sub_ap, MatOp.one_ap, MatOp.sub_ap, eqn, chord]
  abel
end

/-! ### Calibration and conclusion -/

variable [Angel] [Dial] [Rack] [AngelOK] [Pace] [RackOK] [KitBasic]

omit [BaseAPI] [JointAPI] in
private theorem tune (hg : Packet i ε g) (he : Size ε)
    (hl : Ev (|fold (mark i)| ≤ M ^ (-1.0013 : ℝ)))
    (yq : Quiet i (ε / Real.sqrt M) y) (yf : Full y) {f : Hy Wave}
    (hy : Ev (f = g + opPi y)) :
    Ev (‖valve (prize f) - kick g‖ ≤ mid ^ (-0.0001 : ℝ) * ε / 10) := by
  have tri : Ev (‖valve (prize f) - kick g‖ ≤
      ‖prize g - net g‖ + ‖valve (prize (opPi y))‖) := by
    filter_upwards [hy] with _ eqn
    rw [eqn, map_add, map_add, add_sub_right_comm, kick, ← map_sub]
    exact (norm_add_le ..).trans (add_le_add (Tune.norm_cut_le ..) le_rfl)
  have py := valve_prize_pi yf yq.bound yq.near (by price [hl])
    (A := M * ε) (by price [he])
  have q := quiet hg
  price [tri, norm_prize_sub_net q.bound.fits, py, he,
    q.diet (by price [he]), yq.diet (by price [he])]

variable [Stage] [KitSym] [Gloss] [KitGloss] [Harness.Path]
  [SymbolAPI] [SymbolAlg] [PairAPI] [SeamAPI] [ConeAPI] [DispersionAPI]
  [Leak.ZAPI] [Leak.Rays.Divides] [ExtraDeep]

public theorem makeTangentAPI : TangentAPI := by
  refine ⟨fun i f f₀ => response i f₀ + response i (chord i (f - opPi (response i f₀))), ?_⟩
  intro i ε f f₀ h
  let y : Hy Wave := response i f₀
  let g : Hy Wave := f - opPi y
  let z : Hy Wave := response i (chord i g)
  change Glider i ε f (y + z)
  obtain ⟨sy, ny, py, hg⟩ := conormal h
  change Packet i ε g at hg
  obtain ⟨sz, nz, pz, eqn⟩ := second hg h.size
  have yq : Quiet i (ε / Real.sqrt M) y :=
    ⟨ny, temper sy.bound (by norm_num), plain py (by norm_num)⟩
  have ht := tune hg h.size h.loc yq sy.full (f := f) (.of_forall (sub_add_cancel ..).symm)
  let x : Hy Wave := f - opPi (y + z)
  let B : Hy ℝ := mid ^ (-0.0001 : ℝ) * ε
  have er : Quiet i (mid ^ (-0.001 : ℝ) * ε) (x - beta i (kick g)) := by
    simp only [x, map_add, ← sub_sub]
    exact residual hg h.size sz nz pz eqn
  have b : Ev (Ball 1 (x - beta i (kick g)) (B / 10)) := by
    unfold B
    wprice [er.price, h.size]
  have n : Ev (‖net (x - beta i (kick g))‖ ≤ B / 10) := by
    unfold B
    price [er.heard (by price [h.size]), h.size]
  have last := ((ht.and b).and n).mono fun h => finish h.1.1 h.1.2 h.2
  refine ⟨(sy.mono (by norm_num)).add (sz.mono (by norm_num)), ny.add nz, ?_,
    last.mono And.left, last.mono And.right⟩
  have cz : OBall puff 1 z (cap * ε) := plain pz zero_le_one
  wprice [yq.price, cz, h.size]

end

public section

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Soft.Tangent.makeTangentAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Tangent
