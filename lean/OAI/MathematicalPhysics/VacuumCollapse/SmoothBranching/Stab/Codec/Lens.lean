module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeCube
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cx
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Codec.X
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ground.StabRegDefs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Codec interface (for the compact implicit problem of H)

`open Stab.Codec` and assume `[Radio] [RadioOK]`.
For `D : Lens` with `P ≠ 0`:

* `D.read` maps the Hilbert space `X` to doubly periodic fields bounded in
  `low = Rg k j`.
* `D.write` is a compact right inverse on the good fields (periodic, bounded
  in `high = Rg (k+2) (j+1)`). It is even continuous on that ball for the
  topology of pointwise convergence (invert continuous read on a compactum).
* Polynomial cost of smoothing by finite dimensional projection, and power
  decay for tails, in both directions.
* Complexification, manually carrying a phase, applies uniformly to
  twisted-periodic fields: `D.readC z`, `D.writeC z`.

Also general-purpose lemmas on modulation by a smooth scalar; e.g. the
phase factor tends to one in operator gauge on bounded intervals.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Codec

set_option autoImplicit false

@[expose] public section

noncomputable section

open Set Gauge

section

variable {𝕜 D E : Type*} [NormedField 𝕜] [SeminormedAddCommGroup D]
  [AddCommGroup E] [Module ℝ E] [Module 𝕜 E]
  {p : Gauge E} {n : ℕ}

theorem modulate_cube (hp : p.Valid)
    (hm : ∀ c : 𝕜, ∀ x r, p x r → p (c • x) (‖c‖ * r))
    {a : D → 𝕜} {f : D → E} {r s : ℝ} {T : Set D}
    (ha : ofNorm.cube n T a r) (hf : p.cube n T f s) :
    p.cube n T (fun x => a x • f x) (2^n * (r*s)) := by
  have point {m} {u v} {b : D → 𝕜} {g : D → E} {S}
      (hb : ofNorm.cube m S b u) (hg : p.cube m S g v) :
      0 ≤ 2^m * (u*v) ∧ ∀ x ∈ S, p (b x • g x) (2^m * (u*v)) := by
    have hv := mul_nonneg hb.1 hg.1
    refine ⟨mul_nonneg (by positivity) hv, fun x hx => ?_⟩
    apply hp.mono (hm _ _ _ (cube_apply hg hx))
    apply le_trans _ (le_mul_of_one_le_left hv (one_le_pow₀ (by norm_num)))
    exact mul_le_mul_of_nonneg_right (cube_apply hb hx) hg.1
  induction n generalizing a f r s T with
  | zero => exact cube_zero_iff.mpr (point ha hf)
  | succ n ih =>
    refine cube_succ_iff.mpr ⟨point ha hf, fun d t ht hd => ?_⟩
    let S := {x | x ∈ T ∧ x+d ∈ T}
    have h₁ := ih (cube_translate (cube_of_le ha (Nat.le_succ _))
      (show MapsTo (·+d) S T from fun _ h => h.2)) (cube_delta hf ht.1 ht.2 hd)
    have h₂ := ih (cube_delta ha ht.1 ht.2 hd)
      (cube_mono (cube_of_le hf (Nat.le_succ _)) fun _ h => h.1)
    rw [show 2^(n+1) * (r*s) * t = 2^n * (r*(s*t)) + 2^n * ((r*t)*s) by ring]
    refine cube_congr ((hp.cube ..).add h₁ h₂) fun x _ => ?_
    rw [Pi.add_apply, smul_sub, sub_smul, sub_add_sub_cancel]

end

section
variable {E : Type*} [AddCommGroup E] [Module ℝ E] {p : Gauge E}
    {D : Type*} [SeminormedAddCommGroup D] {k : ℕ} {r s : ℝ}
    {x : Cx (D → E)} {T : Set D}

theorem cx_cube_iff :
    (p.cube k T).cx x r ↔ p.cx.cube k T x.at r := by
  let L : Cx E →+ (ℂ → E) := ⟨⟨fun y => y, rfl⟩, fun _ _ => rfl⟩
  change _ ↔ ((ofNorm.op p).pull L).cube k T x.at r
  rw [cube_pull_iff, ofNorm_valid.cube_op_iff]
  rfl

theorem cube_modulate (hp : p.Valid)
    (hx : (p.cube k T).cx x r) {a : D → ℂ} (ha : ofNorm.cube k T a s) :
    (p.cube k T).cx (Cx.modulate a x) (2^k * (s*r)) := by
  rw [cx_cube_iff] at *
  have e : (Cx.modulate a x).at = fun t => a t • x.at t := funext (Cx.at_modulate a x)
  rw [e]
  exact modulate_cube hp.cx (fun c _ _ => hp.cx_smul c) ha hx

end

section
open Cx

def rate (P : ℝ) (z : ℂ) := |z.arg / P|
private theorem rate_nonneg (P : ℝ) (z : ℂ) : 0 ≤ rate P z := abs_nonneg _

def speed (P : ℝ) := max 1 (Real.pi / |P|)

private theorem rate_le (P : ℝ) (z : ℂ) : rate P z ≤ speed P :=
  (abs_div ..).le.trans ((div_le_div_of_nonneg_right
    (Complex.abs_arg_le_pi _) (abs_nonneg _)).trans (le_max_right ..))

private theorem speed_one (P : ℝ) : 1 ≤ speed P := le_max_left ..

private theorem speed_pos (P : ℝ) : 0 < speed P := one_pos.trans_le (speed_one P)

private theorem phase_sharp (P : ℝ) (z : ℂ) (t : ℝ) :
    ‖phase P z t - 1‖ ≤ rate P z * ‖t‖ := by
  have e : ((t / P : ℝ) : ℂ) * (z.arg * Complex.I) =
      Complex.I * ((z.arg / P * t : ℝ) : ℂ) := by push_cast; ring
  rw [phase, e]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [norm_mul, Real.norm_eq_abs]
  exact le_rfl

private theorem phase_step {P z} {k} {S} (T : Set ℝ)
    (h : ofNorm.cube k S (phase P z) (speed P ^ k)) (hT : T ⊆ S)
    (a : ℝ) {d : ℝ} (ha : ‖a‖ ≤ d) :
    ofNorm.cube k T (fun t => phase P z (t + a) - phase P z t)
      (speed P ^ k * (rate P z * d)) := by
  let L := AddMonoidHom.mulRight (phase P z a - 1)
  have hL : ofNorm.op ofNorm L (rate P z * d) := by
    refine ⟨mul_nonneg (rate_nonneg ..) ((norm_nonneg a).trans ha), ?_⟩
    intro x r hx
    change ‖x * (phase P z a - 1)‖ ≤ _
    rw [norm_mul, mul_comm]
    exact mul_le_mul ((phase_sharp ..).trans
      (mul_le_mul_of_nonneg_left ha (rate_nonneg ..))) hx (norm_nonneg _)
      (mul_nonneg (rate_nonneg ..) ((norm_nonneg _).trans ha))
  rw [mul_comm]
  refine cube_congr (cube_map L hL (cube_mono h hT)) fun t _ => ?_
  change phase P z t * (phase P z a - 1) = _
  rw [phase_add, mul_sub, mul_one]

private theorem phase_cube (P : ℝ) (z : ℂ) (k : ℕ) (T : Set ℝ) :
    ofNorm.cube k T (phase P z) (speed P ^ k) := by
  have bd (j : ℕ) : 0 ≤ speed P ^ j ∧ ∀ t ∈ T, ‖phase P z t‖ ≤ speed P ^ j :=
    ⟨pow_nonneg (speed_pos P).le _, fun _ _ =>
      (norm_phase ..).le.trans (one_le_pow₀ (speed_one P))⟩
  induction k with
  | zero => exact cube_zero_iff.mpr (bd _)
  | succ k ih =>
    refine cube_succ_iff.mpr ⟨bd _, fun a d hd ha => ?_⟩
    refine (ofNorm_valid.cube ..).mono (phase_step _ ih (fun _ h => h.1) a ha) ?_
    rw [pow_succ, mul_assoc]
    gcongr
    · exact (bd _).1
    · exact hd.1.le
    · exact rate_le ..

private theorem phase_local (P : ℝ) (z : ℂ) (k : ℕ) {T : Set ℝ}
    {R : ℝ} (hR : ∀ t ∈ T, |t| ≤ R) :
    ofNorm.cube k T (phase P z - 1) (max (speed P ^ k) R * rate P z) := by
  have mx (j) : 0 ≤ max (speed P ^ j) R :=
    (pow_nonneg (speed_pos P).le _).trans (le_max_left ..)
  have bd (j) : 0 ≤ max (speed P ^ j) R * rate P z ∧
      ∀ t ∈ T, ‖phase P z t - 1‖ ≤ max (speed P ^ j) R * rate P z := by
    refine ⟨mul_nonneg (mx _) (rate_nonneg ..), fun t ht => (phase_sharp ..).trans ?_⟩
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right ((hR _ ht).trans (le_max_right ..)) (rate_nonneg ..)
  cases k with
  | zero => exact cube_zero_iff.mpr (bd _)
  | succ k =>
    refine cube_succ_iff.mpr ⟨bd _, fun a d hd ha => ?_⟩
    simp only [Pi.sub_apply, Pi.one_apply, sub_sub_sub_cancel_right]
    refine (ofNorm_valid.cube ..).mono
      (phase_step _ (phase_cube ..) Subset.rfl a ha) ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((pow_le_pow_right₀ (speed_one P) (Nat.le_succ k)).trans (le_max_left ..))
      (rate_nonneg ..)) hd.1.le

theorem phase_neg (P : ℝ) (z : ℂ) : phase (-P) z = (phase P z)⁻¹ := by
  funext t
  rw [phase, div_neg, Complex.ofReal_neg, neg_mul, Complex.exp_neg]
  rfl

def toll (P : ℝ) (k : ℕ) := 2^k * speed P ^ k

theorem toll_pos (P : ℝ) (k : ℕ) : 0 < toll P k :=
  mul_pos (by positivity) (pow_pos (speed_pos P) _)

def tollNear (P : ℝ) (k : ℕ) (R : ℝ) (z : ℂ) :=
  2^k * (max (speed P ^ k) R * rate P z)

open Filter Topology in
theorem tollNear_tendsto (P : ℝ) (k : ℕ) (R : ℝ) :
    Tendsto (tollNear P k R) (𝓝 1) (𝓝 0) := by
  have hc : ContinuousAt (tollNear P k R) 1 :=
    continuousAt_const.mul (continuousAt_const.mul
      (((Complex.continuousAt_arg (by simp)).div_const _).abs))
  have he : tollNear P k R 1 = 0 := by simp [tollNear, rate]
  rw [← he]
  exact hc

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {p : Gauge E}
    {k : ℕ} {T : Set ℝ} (hp : p.Valid) (P : ℝ) (z : ℂ)
    {x : Cx (ℝ → E)} {r : ℝ} (hx : (p.cube k T).cx x r)
include hp hx

theorem mod_phase :
    (p.cube k T).cx (modulate (phase P z) x) (toll P k * r) := by
  rw [toll, mul_assoc]
  exact cube_modulate hp hx (phase_cube ..)

theorem mod_phase_inv :
    (p.cube k T).cx (modulate (phase P z)⁻¹ x) (toll P k * r) := by
  simpa only [phase_neg, toll, speed, abs_neg] using mod_phase hp (-P) z hx

theorem mod_phase_sub {R : ℝ} (hR : ∀ t ∈ T, |t| ≤ R) :
    (p.cube k T).cx (modulate (phase P z) x - x) (tollNear P k R z * r) := by
  have e : modulate (phase P z - 1) x = modulate (phase P z) x - x := by
    apply Cx.ext_at
    intro t
    rw [at_modulate, Pi.sub_apply, Pi.one_apply, sub_smul, one_smul, ← at_modulate]
    rfl
  rw [← e, tollNear, mul_assoc]
  exact cube_modulate hp hx (phase_local _ _ _ hR)

theorem mod_phase_inv_sub {R : ℝ} (hR : ∀ t ∈ T, |t| ≤ R) :
    (p.cube k T).cx (modulate (phase P z)⁻¹ x - x) (tollNear P k R z * r) := by
  simpa only [phase_neg, tollNear, speed, rate, div_neg, abs_neg]
    using mod_phase_sub hp (-P) z hx hR

end

/-! ## Lens contract -/

open Filter Topology Ground

structure Lens where
  k : ℕ
  j : ℕ
  P : ℝ

namespace Lens

abbrev TenSheet := Ground (Fin 10 → ℝ)

def saving (n : ℕ) := ((n : ℝ)+1) ^ (1 / 8 : ℝ)

theorem saving_pos (n : ℕ) : 0 < saving n := Real.rpow_pos_of_pos (by positivity) _

theorem saving_tendsto : Tendsto saving atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

variable (D : Lens)

abbrev low : Gauge TenSheet := Rg D.k D.j univ

abbrev high : Gauge TenSheet := Rg (D.k+2) (D.j+1) univ

structure Good (f : TenSheet) (r : ℝ) : Prop where
  per : Per f univ
  periodic : Function.Periodic f D.P
  rg : D.high f r

theorem Good.sub {D} {f g : TenSheet} {r s}
    (hf : Good D f r) (hg : Good D g s) : Good D (f-g) (r+s) :=
  ⟨fun t ht x k => congrArg₂ (· - ·) (hf.per t ht x k) (hg.per t ht x k),
    fun t => congrArg₂ (· - ·) (hf.periodic t) (hg.periodic t),
    Rg_valid.sub hf.rg hg.rg⟩

structure GoodC (z : ℂ) (f : Cx TenSheet) (r : ℝ) : Prop where
  per : ∀ w, Per (f w) univ
  twist : Cx.Twist D.P z f
  rg : D.high.cx f r

end Lens

open Lens

class Radio where
  read : Lens → X →ₗ[ℝ] TenSheet
  write : Lens → TenSheet →ₗ[ℝ] X
  price : ℝ

namespace Lens

variable [Radio]

export Radio (read write)

def readC (D : Lens) (z : ℂ) : Cx X →ₗ[ℂ] Cx TenSheet :=
  Cx.modulate (Cx.phase D.P z) ∘ₗ Cx.map D.read

def writeC (D : Lens) (z : ℂ) : Cx TenSheet →ₗ[ℂ] Cx X :=
  Cx.map D.write ∘ₗ Cx.modulate (Cx.phase D.P z)⁻¹

theorem readC_one (D : Lens) : D.readC 1 = Cx.map D.read :=
  LinearMap.ext fun x => by rw [readC, Cx.phase_one, LinearMap.comp_apply, Cx.modulate_one]

theorem writeC_one (D : Lens) : D.writeC 1 = Cx.map D.write :=
  LinearMap.ext fun x => by
    rw [writeC, Cx.phase_one, inv_one, LinearMap.comp_apply, Cx.modulate_one]

end Lens

def Lens.readFee [Radio] (D : Lens) (a b : ℕ) :=
  (2 * max 1 |D.P⁻¹|)^b * ((6*Real.pi)^(a+b) * Radio.price)

def Lens.readCost [Radio] (D : Lens) := D.readFee D.k D.j

def Lens.writeCost (D : Lens) :=
  4 * (2^(D.k+2+(D.j+1)) * (2 * max 1 |D.P|)^(D.j+1))

class RadioOK [Radio] : Prop where
  price_nonneg : 0 ≤ Radio.price
  read_per (D : Lens) (x : X) : Per (D.read x) univ
  read_periodic (D : Lens) (x : X) : Function.Periodic (D.read x) D.P
  read_low (D : Lens) (x : X) : D.low (D.read x) (D.readCost * ‖x‖)
  read_tail (D : Lens) (x : X) (n : ℕ) :
    D.low (D.read (x - proj n x)) (D.readCost * ‖x‖ / saving n)
  read_proj (D : Lens) (x : X) (n a b : ℕ) :
    Rg a b univ (D.read (proj n x)) (D.readFee a b * ‖x‖ * (n+1)^(a+b))
  write_le (D : Lens) {f : Lens.TenSheet} {r} (hf : D.Good f r) :
    ‖D.write f‖ ≤ D.writeCost * r
  write_tail (D : Lens) {f : Lens.TenSheet} {r} (hf : D.Good f r) (n : ℕ) :
    ‖D.write f - proj n (D.write f)‖ ≤ D.writeCost * r / saving n
  proj_write (D : Lens) {f : Lens.TenSheet} {r s} (hf : D.Good f r)
      (hs : Rg 0 0 univ f s) (n : ℕ) :
    ‖proj n (D.write f)‖ ≤ 4 * s * (n+1)^(D.k+2+(D.j+1))
  read_write (D : Lens) (hP : D.P ≠ 0) {f : Lens.TenSheet} {r} (hf : D.Good f r) :
    D.read (D.write f) = f

namespace Lens

export RadioOK (read_per read_periodic read_low read_tail read_proj
  write_le write_tail proj_write read_write)

theorem writeCost_pos (D : Lens) : 0 < D.writeCost := by
  unfold writeCost
  positivity

variable [Radio] [RadioOK] (D : Lens)

theorem readFee_nonneg (a b : ℕ) : 0 ≤ D.readFee a b := by
  have h := RadioOK.price_nonneg
  unfold readFee
  positivity

theorem readCost_nonneg : 0 ≤ D.readCost := D.readFee_nonneg ..

theorem continuous_read : Continuous D.read :=
  continuous_pi fun t => continuous_pi fun x =>
    (LipschitzWith.of_dist_le_mul (K := ⟨D.readCost, D.readCost_nonneg⟩) (by
      intro u v
      rw [dist_eq_norm_sub, dist_eq_norm_sub]
      have h := D.read_low (u-v)
      rw [map_sub] at h
      exact Ground.RgOn_eval h (mem_univ t) (mem_univ x))).continuous

theorem written_closed (hP : D.P ≠ 0) (r : ℝ) :
    IsClosed (D.write '' {f | D.Good f r}) := by
  apply IsSeqClosed.isClosed
  intro x y hx hy
  have g (i) : D.Good (D.read (x i)) r ∧ D.write (D.read (x i)) = x i := by
    obtain ⟨f, hf, e⟩ := hx i
    rw [← e, D.read_write hP hf]
    exact ⟨hf, rfl⟩
  have closed : IsClosed {f | D.high f r} :=
    isClosed_cube fun _ => isClosed_cube fun _ => isClosed_le continuous_norm continuous_const
  have gy : D.Good (D.read y) r :=
    ⟨D.read_per _, D.read_periodic _, closed.mem_of_tendsto
      ((D.continuous_read.tendsto y).comp hy)
      (Eventually.of_forall fun i => (g i).1.rg)⟩
  refine ⟨_, gy, ?_⟩
  suffices p : ∀ n, proj n (D.write (D.read y)) = proj n y from
    tendsto_nhds_unique (proj_tendsto _) ((proj_tendsto y).congr (fun n => (p n).symm))
  intro n
  let S := {z | ‖proj n (D.write (D.read y) - z)‖ ≤
    4 * (D.readCost * ‖y-z‖) * (n+1)^(D.k+2+(D.j+1))}
  have hc : IsClosed S := isClosed_le (by fun_prop) (by fun_prop)
  have hi (i) : x i ∈ S := by
    have hi := D.read_low (y - x i)
    rw [map_sub] at hi
    have h := D.proj_write (gy.sub (g i).1)
      (Rg_of_le hi (Nat.zero_le _) (Nat.zero_le _)) n
    rw [map_sub, (g i).2] at h
    exact h
  have h := hc.mem_of_tendsto hy (Eventually.of_forall hi)
  simpa [S, map_sub, sub_eq_zero] using h

/-- All writes of functions bounded in high form a compact set. -/
theorem write_compact (hP : D.P ≠ 0) (r : ℝ) :
    IsCompact (D.write '' {f | D.Good f r}) := by
  rw [← (D.written_closed hP r).closure_eq]
  refine compact_closure (C := D.writeCost * r) ?_ ?_
  · rintro _ ⟨_, hf, rfl⟩
    exact D.write_le hf
  · intro ε hε
    obtain ⟨n, hn⟩ := ((tendsto_const_nhds.div_atTop saving_tendsto
      (a := D.writeCost * r)).eventually (ge_mem_nhds hε)).exists
    refine ⟨n, ?_⟩
    rintro _ ⟨_, hf, rfl⟩
    exact (D.write_tail hf n).trans hn

/-! ## Complex estimates -/

open scoped Cx

theorem readC_per (z : ℂ) (x : Cx X) (w : ℂ) : Per (D.readC z x w) univ := by
  intro t ht
  rw [readC, LinearMap.comp_apply, Cx.modulate_apply, Cx.map_apply]
  exact D.read_per _ _ ht

theorem readC_twist (hP : D.P ≠ 0) {z : ℂ} (hz : ‖z‖ = 1) (x : Cx X) :
    Cx.Twist D.P z (D.readC z x) := by
  have h : Cx.Twist D.P 1 (Cx.map D.read x) :=
    Cx.twist_one_iff.mpr fun w => D.read_periodic (x w)
  rw [readC, LinearMap.comp_apply]
  simpa only [one_mul] using h.phase hP hz

omit [Radio] [RadioOK] in
private theorem probe (x : Cx X) (w : ℂ) (hw : ‖w‖ ≤ 1) :
    ‖x w‖ ≤ ‖x‖ :=
  (Cx.norm_probe_le x w).trans (mul_le_of_le_one_right (norm_nonneg _) hw)

theorem readC_low (z : ℂ) (x : Cx X) :
    D.low.cx (D.readC z x) (toll D.P D.j * (D.readCost * ‖x‖)) := by
  rw [readC, LinearMap.comp_apply]
  apply mod_phase (ofNorm_valid.cube ..)
  refine Rg_valid.cx_unit_iff.mpr fun w hw => ?_
  rw [Cx.map_apply]
  exact Rg_valid.mono (D.read_low _) (mul_le_mul_of_nonneg_left (probe _ _ hw) D.readCost_nonneg)

end Lens

open scoped Cx

def projC (n : ℕ) : Cx X →L[ℂ] Cx X :=
  (Cx.map (proj n).toLinearMap).mkContinuous 1 fun x => by
    rw [one_mul]
    refine Cx.norm_le fun w hw => ?_
    exact (proj_le n (x w)).trans (Lens.probe _ _ hw)

theorem projC_apply (n : ℕ) (x : Cx X) (w : ℂ) : projC n x w = proj n (x w) := rfl

theorem projC_le (n : ℕ) (x : Cx X) : ‖projC n x‖ ≤ ‖x‖ :=
  Cx.norm_le fun w hw => (proj_le n (x w)).trans (Lens.probe _ _ hw)

theorem projC_projC (n : ℕ) (x : Cx X) : projC n (projC n x) = projC n x :=
  Cx.ext fun w => proj_proj n (x w)

theorem finite_projC (n : ℕ) : FiniteDimensional ℂ (projC n).range := by
  have := finite_proj n
  let L (w : ℂ) : (projC n).range →ₗ[ℝ] (proj n).range :=
    ((Cx.probe w).comp ((projC n).range.subtype.restrictScalars ℝ)).codRestrict _ (by
      rintro ⟨_, x, rfl⟩
      exact ⟨x w, rfl⟩)
  have : FiniteDimensional ℝ (projC n).range :=
    FiniteDimensional.of_injective ((L 1).prod (L (-Complex.I))) fun _ _ h =>
      Subtype.ext (Cx.ext_pair (congrArg Subtype.val (congrArg Prod.fst h))
        (congrArg Subtype.val (congrArg Prod.snd h)))
  exact Module.Finite.of_restrictScalars_finite ℝ _ _

theorem pair_continuous : Continuous fun x : X × X => Cx.pair x.1 x.2 :=
  ((Cx.pairEquiv (E := X)).symm.toLinearMap.mkContinuous 2 fun x =>
    (Cx.norm_pair_le x.1 x.2).trans (by
      rw [two_mul]
      exact add_le_add (le_max_left _ _) (le_max_right _ _))).continuous

theorem projC_tendsto (x : Cx X) : Tendsto (fun n => projC n x) atTop (𝓝 x) := by
  have h := (pair_continuous.tendsto (x.re, x.im)).comp
    ((proj_tendsto _).prodMk_nhds (proj_tendsto _))
  change Tendsto _ _ (𝓝 (Cx.pair x.re x.im)) at h
  rw [Cx.pair_self] at h
  exact h.congr fun n => Cx.pair_self (projC n x)

namespace Lens
variable [Radio] [RadioOK] (D : Lens)

theorem readC_tail (z : ℂ) (x : Cx X) (n : ℕ) :
    D.low.cx (D.readC z (x - projC n x)) (toll D.P D.j * (D.readCost * ‖x‖ / saving n)) := by
  rw [readC, LinearMap.comp_apply]
  apply mod_phase (ofNorm_valid.cube ..)
  refine Rg_valid.cx_unit_iff.mpr fun w hw => ?_
  rw [Cx.map_apply, Cx.sub_apply, projC_apply]
  exact Rg_valid.mono (D.read_tail _ _) (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (probe _ _ hw) D.readCost_nonneg) (saving_pos n).le)

theorem readC_proj (z : ℂ) (x : Cx X) (n a b : ℕ) :
    (Rg a b univ).cx (D.readC z (projC n x))
      (toll D.P b * (D.readFee a b * ‖x‖ * (n+1)^(a+b))) := by
  rw [readC, LinearMap.comp_apply]
  apply mod_phase (ofNorm_valid.cube ..)
  refine Rg_valid.cx_unit_iff.mpr fun w hw => ?_
  rw [Cx.map_apply, projC_apply]
  exact Rg_valid.mono (D.read_proj ..) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (probe _ _ hw) (D.readFee_nonneg ..)) (by positivity))

variable (hP : D.P ≠ 0) {z : ℂ} (hz : ‖z‖ = 1) {f : Cx TenSheet} {r} (hf : D.GoodC z f r)
include hP hz hf

omit [Radio] [RadioOK] in
theorem good_inv : D.GoodC 1 (Cx.modulate (Cx.phase D.P z)⁻¹ f)
    (toll D.P (D.j+1) * r) := by
  refine ⟨fun w t ht => ?_, ?_, mod_phase_inv (ofNorm_valid.cube ..) D.P z hf.rg⟩
  · rw [Cx.modulate_apply]
    exact hf.per _ _ ht
  · have hne : z ≠ 0 := norm_ne_zero_iff.mp (hz.symm ▸ one_ne_zero)
    simpa only [mul_inv_cancel₀ hne] using hf.twist.inv_phase hP hz

omit [Radio] [RadioOK] in
theorem good_probe (w : ℂ) (hw : ‖w‖ ≤ 1) :
    D.Good (Cx.modulate (Cx.phase D.P z)⁻¹ f w) (toll D.P (D.j+1) * r) := by
  have h := D.good_inv hP hz hf
  exact ⟨h.per _, Cx.twist_one_iff.mp h.twist w, Rg_valid.cx_unit_iff.mp h.rg w hw⟩

theorem readC_writeC : D.readC z (D.writeC z f) = f := by
  have h :
      (Cx.map D.read) (D.writeC z f) = Cx.modulate (Cx.phase D.P z)⁻¹ f := by
    have eq (w : ℂ) (hw : ‖w‖ ≤ 1) :=
      D.read_write hP (D.good_probe hP hz hf w hw)
    exact Cx.ext_pair (eq 1 norm_one.le) (eq _ (by simp))
  rw [readC, LinearMap.comp_apply, h, Cx.phase_cancel]

theorem writeC_le : ‖D.writeC z f‖ ≤ D.writeCost * (toll D.P (D.j+1) * r) :=
  Cx.norm_le fun w hw => D.write_le (D.good_probe hP hz hf w hw)

theorem writeC_tail (n : ℕ) :
    ‖D.writeC z f - projC n (D.writeC z f)‖ ≤
      D.writeCost * (toll D.P (D.j+1) * r) / saving n :=
  Cx.norm_le fun w hw => D.write_tail (D.good_probe hP hz hf w hw) n

theorem projC_writeC {s : ℝ} (hs : (Rg 0 0 univ).cx f s) (n : ℕ) :
    ‖projC n (D.writeC z f)‖ ≤ 4 * s * (n+1)^(D.k+2+(D.j+1)) := by
  have h := mod_phase_inv (ofNorm_valid.cube ..) D.P z hs
  rw [toll, pow_zero, pow_zero, one_mul, one_mul] at h
  exact Cx.norm_le fun w hw => D.proj_write (D.good_probe hP hz hf w hw)
    (Rg_valid.cx_unit_iff.mp h w hw) n

omit hz hf in
/-- Uniform compactness over twists. -/
theorem writeC_compact (r : ℝ) :
    ∃ K, IsCompact K ∧ ∀ z : ℂ, ‖z‖ = 1 → D.writeC z '' {f | D.GoodC z f r} ⊆ K := by
  have h := D.write_compact hP (toll D.P (D.j+1) * r)
  refine ⟨_, (h.prod h).image pair_continuous, fun z hz => ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  refine ⟨((D.writeC z f).re, (D.writeC z f).im), ⟨?_, ?_⟩, Cx.pair_self _⟩
  · exact ⟨_, D.good_probe hP hz hf 1 norm_one.le, rfl⟩
  · exact ⟨_, D.good_probe hP hz hf (-Complex.I) (by simp), rfl⟩

end Lens

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Codec
