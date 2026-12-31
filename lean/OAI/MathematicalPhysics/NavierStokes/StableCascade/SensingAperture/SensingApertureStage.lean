module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.SensingAperture.Statement
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.SensingAperture.SpatialJetAndRateCalculus
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.RotatingShear.WeakCalc
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.RotatingShear.Angle.AngleKernel
public import OAI.Analysis.AsymptoticField.MatrixCD
public import OAI.Analysis.AsymptoticField.TwoSidedCutoffs
import OAI.Analysis.AsymptoticField.Offset
import OAI.Analysis.AsymptoticField.Periodic
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.Shear.Design

/-!
# The pilot

First build a reference stage by recoloring CW in CO axes. Then
exhibit a speed detuning and envelope probes, and prove that the ideal
response detects frame parameters even in combinations arising from
spatial closure (`Tune.wedge`).

## Ideal shear in CO axes

On the central windows the CW design is a rotating shear, with
a small smooth speed pilot. Here we record its algebra, bandwidth
and swift jets. Rotation has two modulated terms at the fundamental
frequency, plus the fixed-axis projector. The velocity gradient is
built with *two* such rotation factors.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace StableCascade.SensingAperture

open HarmonicTransfer hiding P J
open Analysis.AsymptoticField TwoRegionControl Set
open Real (exp)
open scoped FastCol Matrix Matrix.Norms.Elementwise FastMatrix Topology

variable [Scale] [p : Params]

open RotatingShear

structure Stage where
  g : 𝓡 → 𝓡
  pilot : Shear.Pilot g

namespace Stage
open RotatingShear.Angle (shear_cancel shear_regular)

omit p

/-- Project out of the shear plane. -/
def Z : AsymptoticMatrix3 := !![0, 0, 0; 0, 0, 0; 0, 0, 1]

/-- In-plane projector. -/
def P : AsymptoticMatrix3 := !![1, 0, 0; 0, 1, 0; 0, 0, 0]

def J : AsymptoticMatrix3 := !![0, -1, 0; 1, 0, 0; 0, 0, 0]
def clasp : AsymptoticMatrix3 := !![0, 1, 0; 1, 0, 0; 0, 0, 0]

def rot (θ : 𝓡) : AsymptoticMatrix3 := Z + ccos θ • P + csin θ • J

def conj (A : AsymptoticMatrix3) : AsymptoticMatrix3 := axes * A * axesᵀ

private lemma norm_block {a b c e : 𝓡} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (hc : ‖c‖ ≤ 1) (he : ‖e‖ ≤ 1) :
    ‖!![a, b, 0; c, a, 0; 0, 0, e]‖ ≤ 1 := by
  rw [Matrix.norm_le_iff zero_le_one]
  simp [Fin.forall_fin_succ, ha, hb, hc, he]

lemma norm_Z : ‖Z‖ ≤ 1 := by apply norm_block <;> simp
lemma norm_P : ‖P‖ ≤ 1 := by apply norm_block <;> simp
lemma norm_J : ‖J‖ ≤ 1 := by apply norm_block <;> simp
lemma norm_clasp : ‖clasp‖ ≤ 1 := by apply norm_block <;> simp

lemma conj_mul (A B) : conj (A * B) = conj A * conj B := by
  simp [conj, ← mul_assoc, mul_assoc _ axesᵀ axes]

lemma conj_transpose (A) : conj Aᵀ = (conj A)ᵀ := by
  simp [conj, mul_assoc]

lemma conj_smul (A) (s : 𝓡) : conj (s • A) = s • conj A := by simp [conj]

lemma conj_plane (a b c d e : 𝓡) :
    conj !![a, 0, b; 0, e, 0; c, 0, d] = !![a, b, 0; c, d, 0; 0, 0, e] := by
  rw [conj, transpose_axes, axes, Matrix.mul_fin_three, Matrix.mul_fin_three]
  simp

lemma conj_rot (θ) : conj (Shear.rot θ) = rot θ := by
  rw [Shear.rot, conj_plane]
  simp [rot, P, J, Z]

lemma conj_skew (s) : conj (Shear.skew s) = shear s :=
  conj_plane ..

lemma ortho (θ) : (rot θ)ᵀ * rot θ = 1 := by
  rw [← conj_rot, ← conj_transpose, ← conj_mul, Shear.rot_orth]
  simp [conj]

include p
variable (u : Stage)

def detune (t) := ω⁻¹ ^ 5 * u.g t
def b (t) := Shear.sweep u.g t
def speed (t) := dirDerivWithin univ (1 : 𝓡) u.b t
def R (t) := rot (u.b t / 2)

def M (t) := u.R t * shear (u.b t)
def N (t) := shear (-u.b t) * (u.R t)ᵀ
def D (t) := u.R t * ((u.speed t / 2) • clasp) * (u.R t)ᵀ

lemma b_eq (t) : u.b t = Shear.base t + u.detune t := rfl

lemma conj_basis (t) : conj (Shear.basis u.g t) = u.M t := by
  rw [Shear.basis, conj_mul, conj_rot, conj_skew]
  rfl

lemma conj_drive (t) : conj (Shear.drive u.g t) = u.D t := by
  have h : conj !![0, 0, 1; 0, 0, 0; 1, 0, 0] = clasp := conj_plane ..
  unfold Shear.drive
  dsimp only
  rw [conj_mul, conj_mul, conj_transpose, conj_rot, conj_smul, h]
  rfl

lemma ortho_R (t) : (u.R t)ᵀ * u.R t = 1 := ortho _

lemma NM (t) : u.N t * u.M t = 1 := by
  rw [N, M, mul_assoc, ← mul_assoc _ (u.R t), ortho_R, one_mul, shear_cancel]

lemma MN (t) : u.M t * u.N t = 1 := mul_eq_one_comm.mp (u.NM _)

lemma DM (t) :
    u.D t * u.M t = (u.speed t / 2) • (u.R t * (clasp * shear (u.b t))) := by
  rw [D, M, mul_assoc, ← mul_assoc _ (u.R t), ortho_R, one_mul, mul_assoc]
  simp

lemma regular_b : Regular u.b := Shear.regular_sweep u.pilot

lemma regular_R : Regular u.R := by
  have h := u.regular_b.div_const 2
  exact ((RegularOn.const _).add (h.ccos.smul (.const _))).add (h.csin.smul (.const _))

lemma regular_N : Regular u.N := (shear_regular.after u.regular_b.neg).matMul u.regular_R.transpose

lemma regular_D : Regular u.D := by
  have h := (dt_regular u.regular_b).div_const 2
  exact (u.regular_R.matMul (h.smul (.const _))).matMul u.regular_R.transpose

lemma speed_eq (t) : u.speed t = ω + ω⁻¹ ^ 5 * RotatingShear.dt u.g t := by
  have h : HasRegularDerivAlongAt t 1 u.g (RotatingShear.dt u.g t) := u.pilot.reg.atPoint.cdat 1
  simpa only [sub_zero, mul_one] using!
    (((HasRegularDerivAlongAt.id.sub (.const tTurn)).const_mul ω).add (h.const_mul (ω⁻¹ ^ 5))).eqn

variable [FarApart]

lemma d_M {t} (ht : Shear.scan ∈ 𝓝 t) : HasRegularDerivAlongAt t 1 u.M (u.D t * u.M t) := by
  have e : Filter.EventuallyEq (𝓝 t) u.M (fun s => conj (Shear.A u.g s)) := by
    filter_upwards [ht] with s hs
    rw [Shear.A_scan _ hs, conj_basis]
  have d := ((HasRegularDerivAlongAt.const axes).matMul (Shear.cd_A u.pilot t)).matMul (.const axesᵀ)
  refine ⟨d.reg.congr e, (dirDerivWithin_congr_near e _).trans (d.eqn.trans ?_)⟩
  have h := mem_of_mem_nhds ht
  rw [zero_mul, zero_add, mul_zero, add_zero, Shear.gen_scan u.pilot h, Shear.A_scan _ h,
    ← u.conj_basis, ← u.conj_drive, ← conj_mul]
  rfl

lemma d_N {s i t} (ht : t ∈ (win s i).span) : HasRegularDerivAlongAt t 1 u.N (-(u.N t * u.D t)) := by
  have e t : (u.M t)⁻¹ = u.N t := Matrix.inv_eq_right_inv (u.MN t)
  simpa only [e, mul_assoc, MN, mul_one] using!
    (u.d_M (buffer_open_scan _ _ (span_buffer _ _ ht))).matInv
      (Matrix.det_ne_zero_of_left_inverse (u.NM t))

private lemma swift : swiftDirections ⊆ {v | ‖v‖ ≤ 1} :=
  fun _ h => le_trans h (show exp (-2 * a.ω) ≤ 1 by trop [])

omit p [FarApart] in
private lemma pilot_dt (t) : JetBound {v | ‖v‖ ≤ 1} (RotatingShear.dt u.g) t 1 :=
  (u.pilot.jet t).cd (show ‖(1 : 𝓡)‖ ≤ 1 by simp)

lemma speed_jet (t) : JetBound {v | ‖v‖ ≤ 1} u.speed t (e 195) := by
  rw [funext u.speed_eq]
  exact ((JetBound.const _).add ((JetBound.const _).mul (u.pilot_dt t))).mono (by trop [])

lemma norm_speed (t) : ‖u.speed t‖ = e 195 := by
  rw [speed_eq]
  trop [(u.pilot_dt t).norm]

lemma R_jet (t) : JetBound swiftDirections u.R t 1 := by
  have i : CJetOffset swiftDirections (fun t => t) t (exp (-2 * a.ω)) :=
    .id_box t (Real.exp_nonneg _)
  have k := ((u.pilot.jet t).mono_set swift).toOffset
  have h : CJetOffset swiftDirections (fun t => u.b t / 2) t 1 :=
    ((((i.sub_const _).const_mul _).add (k.const_mul _)).div_const _).mono (by trop [])
  exact (((JetBound.const Z).add (((cjet_ccos _).comp_offset h).smul (.const P))).add
    (((cjet_csin _).comp_offset h).smul (.const J))).mono (by trop [norm_Z, norm_P, norm_J])

lemma D_jet (t) : JetBound swiftDirections u.D t (e 195) := by
  have r := u.R_jet t
  unfold D
  simp only [div_eq_mul_inv]
  exact ((r.matMul ((((u.speed_jet t).mono_set swift).mul (.const _)).smul
    (.const clasp))).matMul r.transpose).mono (by trop [norm_clasp])

omit [FarApart] in
lemma drive_eq : Shear.drive u.g = fun t => axesᵀ * u.D t * axes := by
  funext t
  rw [← u.conj_drive t, conj, ← mul_assoc, ← mul_assoc, axes_ortho, one_mul, mul_assoc,
    axes_ortho, mul_one]

variable (s : Stops) (i : Bool)

local notation "W" => win s i

lemma slow_speed : Slow W u.speed (e 195) :=
  ⟨dt_regular u.regular_b, fun t _ => (u.speed_jet t).mono_set (fun _ h => (W).norm_dir h)⟩

lemma slow_detune : Slow W u.detune (exp (-5 * a.ω)) :=
  let g : Slow W u.g 1 :=
    ⟨u.pilot.reg, fun t _ => (u.pilot.jet t).mono_set (fun _ h => (W).norm_dir h)⟩
  ((Slow.const _).mul g).mono (by trop [])

lemma slow_base : Slow W Shear.base (e 195) :=
  ((Slow.const _).mul (Slow.id.sub (.const _))).mono
    (by trop [times_norm turn_mem_times])

lemma slow_b : Slow W u.b (e 195) :=
  ((slow_base s i).add (u.slow_detune s i)).mono (by trop [])

/-! ## Harmonic splitting -/

def tailPhase (k : ℤ) (t) := (k : 𝓡) * (u.detune t / 2)
def tailC (k : ℤ) (t) := ccos (u.tailPhase k t)
def tailS (k : ℤ) (t) := csin (u.tailPhase k t)

def phase (k : ℤ) (r : 𝓡) := r - k / 2 * ω * tTurn

private lemma slow_tail {k} (hk : k ≠ 0) : Slow W (u.tailPhase k) 1 :=
  ((Slow.const _).mul (u.slow_detune s i).half).mono (by trop [norm_intCast_col (𝕜 := ℝ) hk])

lemma slow_C {k} (hk : k ≠ 0) : Slow W (u.tailC k) 1 :=
  let h := u.slow_tail s i hk
  ⟨h.reg.ccos, fun t ht => (cjet_ccos _).comp (h.jet t ht).map⟩

lemma slow_S {k} (hk : k ≠ 0) : Slow W (u.tailS k) 1 :=
  let h := u.slow_tail s i hk
  ⟨h.reg.csin, fun t ht => (cjet_csin _).comp (h.jet t ht).map⟩

lemma split (k : ℤ) (r t : 𝓡) : ccos (k * (u.b t / 2) + r) =
    (W).modulate k (phase k r) (u.tailC k) t +
      (W).modulate k (phase k r + cpi / 2) (u.tailS k) t := by
  unfold Window.modulate Window.carrier tailC tailS
  rw [show k * (u.b t / 2) + r = u.tailPhase k t + (k / 2 * ω * t + phase k r) by
    rw [b_eq, Shear.base, phase, tailPhase]; ring]
  rw [ccos_add, ← add_assoc _ _ (cpi / 2), ccos_shift, mul_neg]
  rfl

private lemma fundamental (r) :
    Band W (fun t => ccos (u.b t / 2 + r)) 1 := by
  have h : (1 : ℤ) ≠ 0 := by decide
  refine ((((u.slow_C s i h).band_mod 1 (phase 1 r)).add
    ((u.slow_S s i h).band_mod 1 (phase 1 r + cpi / 2))).mono (max_le le_rfl le_rfl)).congr
      fun t _ => ?_
  simpa only [Int.cast_one, one_mul] using u.split s i 1 r t

lemma cos_band : Band W (fun t => ccos (u.b t / 2)) 1 := by
  simpa using u.fundamental s i 0

lemma sin_band : Band W (fun t => csin (u.b t / 2)) 1 := by
  simpa only [ccos_shift, neg_neg] using (u.fundamental s i (cpi / 2)).neg

lemma R_band : Band W u.R 1 :=
  (((Band.const Z).add ((u.cos_band s i).smul (.const P))).add
    ((u.sin_band s i).smul (.const J))).mono (by trop [norm_Z, norm_P, norm_J])

lemma shear_band {s i} {f} (h : Band (win s i) f (e 195)) :
    Band (win s i) (fun t => shear (f t)) (e 195) :=
  Angle.shear_band h (by trop [])

lemma M_band : Band W u.M (e 195) :=
  ((u.R_band s i).matMul (shear_band (u.slow_b s i).band)).mono (one_mul _).le

lemma N_band : Band W u.N (e 195) :=
  ((shear_band (u.slow_b s i).band.neg).matMul (u.R_band s i).transpose).mono (mul_one _).le

lemma D_band : Band W u.D (e 195) :=
  let r := u.R_band s i
  ((r.matMul ((u.slow_speed s i).half.band.smul (.const clasp))).matMul
    r.transpose).mono (by trop [norm_clasp])

/-- Full cost of M is too high here; use the thin domain geometry. -/
lemma label_band {x} (hx : x ∈ a.domain) :
    Band W (fun t => u.M t *ᵥ x) (wi 0.01) := by
  have e (t) : u.M t *ᵥ x = u.R t *ᵥ (x + u.b t • Pi.single 0 (x 1)) := by
    rw [M, ← Matrix.mulVec_mulVec, Angle.shear_action]
  rw [funext e]
  refine ((u.R_band s i).mulVec ((Band.const _).add ((u.slow_b s i).band.smul (.const _)))).mono ?_
  rw [Pi.norm_single]
  trop [hx.1, hx.2]

end Stage

/-!
## Pilot design and its scalar detector

We choose the pilot quadratic on the scan. Thus its *speed* detuning
is linear there. In particular a scalar of the form

    rate + (scale * t + offset) * speed(t) / 2

excites all three parameters. We prepare three envelopes sufficient
to read them out.
-/

namespace Tune

variable [FarApart] {s : Stops}
local notation "W" => win s false

def pilot (t : 𝓡) := cgate (-3) 3 1 t * (t * t)

omit p [FarApart] in
lemma ready : Shear.Pilot pilot where
  reg := (cgate.reg _ _ _).mul (RegularOn.id.mul .id)
  jet t := by
    have i : JetBound {v | ‖v‖ ≤ 1} id t (max 1 ‖t‖) :=
      JetBound.id (le_max_right ..) fun _ h => le_trans h (le_max_left ..)
    refine ((cgate.jetNorm_rel (by simp)).mul (i.mul i)).mono ?_
    by_cases h : cgate (-3) 3 1 t = 0
    · simp [h]
    have g := cgate.abs_lt zero_lt_one h
    trop [norm_le_norm_of_abs_le_abs (g.le.trans (le_abs_self _)),
      col_unit_le (cgate.mem (-3) 3 1 t)]

abbrev u : Stage := ⟨pilot, ready⟩

def slope := ω⁻¹ ^ 5

private lemma speed {t} (ht : t ∈ (W).span) :
    u.speed t / 2 = ω / 2 + slope * t := by
  have ⟨a, b⟩ := times_unit (span_times _ _ ht)
  have d : HasDerivAt u.g (1 * t + t * 1) t := by
    refine ((hasDerivAt_id' t).mul (hasDerivAt_id' t)).congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds ((by norm_num : (-3 : 𝓡) + 1 < 0).trans_le a)
      (b.trans_lt (by norm_num : (1 : 𝓡) < 3 - 1))] with x hx
    change cgate _ _ _ x * (x * x) = x * x
    rw [cgate.one zero_lt_one hx.1 hx.2, one_mul]
  rw [u.speed_eq, (dt_spec u.pilot.reg t).unique d, slope]
  ring

def mask (s : Stops) : ℕ → 𝓡 → 𝓡
| 0 => (win s false).mass.choose
| n + 1 => fun t => ω⁻¹ * RotatingShear.dt (mask s n) t

private lemma mass : intervalIntegral (W).a (W).b (mask s 0) = 1 := (W).mass.choose_spec.2

lemma mask_bump (s : Stops) (n) : Bump (win s false) (mask s n) 1 := by
  induction n with
  | zero => exact (win s false).mass.choose_spec.1
  | succ n ih =>
    rw [mask]
    simp only [mul_comm (ω⁻¹)]
    exact (ih.diff.mul (.const _)).mono (by
      trop [(win s false).one_lt_rate,
        show (win s false).rate < e 195 from (win s false).rate_lt])

/-- Smallness against the first n+1 envelopes. -/
structure Muted (s : Stops) (n : ℕ) (f : 𝓡 → 𝓡) (m : ℝ) : Prop where
  ni : NearlyInternalOn f (win s false).span
  pair : ∀ j, j ≤ n → ‖(win s false).pair (mask s j) f‖ ≤ m

section Probes

variable {f g : 𝓡 → 𝓡} {n : ℕ} {m k : ℝ}

namespace Muted

lemma cost (h : Muted s n f m) : 0 ≤ m := (norm_nonneg _).trans (h.pair 0 n.zero_le)

lemma const {x} (h : Muted s n (fun _ => x) m) : ‖x‖ ≤ m := by
  have b := h.pair 0 n.zero_le
  rwa [Window.pair_const (mask_bump s 0).ni, mass, one_smul] at b

/-- Replace input up to pointwise accuracy. -/
lemma also (h : Muted s n f m) (le : m ≤ k)
    (hg : NearlyInternalOn g (W).span)
    (e : ∀ t ∈ (W).span, ‖f t - g t‖ ≤ k) :
    Muted s n g k := by
  refine ⟨hg, fun j hj => ?_⟩
  have d := (Weak.of_bound (h.ni.sub hg) e).test (mask_bump s j).test
  rw [Window.pair_sub (mask_bump s j).ni h.ni hg] at d
  exact um_stay ((h.pair j hj).trans le) (um_symm d)

lemma diff (h : Muted s (n + 1) f m) (hg : NearlyInternalOn g (W).span)
    (d : (W).HasDt f g) :
    Muted s n g (e 195 * m) := by
  refine ⟨hg, fun j hj => ?_⟩
  have b := mask_bump s j
  rw [b.parts h.ni hg d]
  have k := h.pair (j + 1) (Nat.add_le_add_right hj 1)
  rw [mask, Window.smul_pair b.diff.ni h.ni] at k
  trop [k]

end Muted

lemma slow_age (s : Stops) (v : Generator) :
    Slow (win s false) v.age (max ‖v 4‖ ‖v 5‖) := .affine ..

/-- A rate plus instantaneous angular speed times an affine clock. -/
def rate (v : Generator) (r t : 𝓡) := r + v.age t * (u.speed t / 2)

lemma detect (v : Generator) (r) (h : Muted s 2 (rate v r) m) :
    ‖r‖ ≤ e 195 ^ 20 * m ∧ ‖v 4‖ ≤ e 195 ^ 20 * m ∧ ‖v 5‖ ≤ e 195 ^ 20 * m := by
  let b t := ω / 2 + slope * t
  let d t := v 4 * b t + v.age t * slope
  have db t : HasDerivAt b slope t := (hasDerivAt_const_mul slope).const_add (ω / 2)
  have da t : HasDerivAt v.age (v 4) t := (hasDerivAt_const_mul (v 4)).add_const (v 5)
  have k : Muted s 1 d (e 195 * m) := h.diff
    (((NearlyInternalOn.const _).mul
      ((NearlyInternalOn.const _).add ((NearlyInternalOn.const _).mul .id))).add
      ((slow_age s v).reg.ni.onSet.mul (.const _)))
    (fun t ht => (((da t).mul (db t)).const_add r).hasDerivWithinAt.congr_of_mem
      (fun x hx => by rw [rate, speed hx]; rfl) ht)
  have n := k.diff (.const (2 * (v 4 * slope))) (fun t _ => by
    rw [two_mul]
    exact (((db t).const_mul _).add ((da t).mul_const _)).hasDerivWithinAt)
  have c := h.cost
  have scale : ‖v 4‖ ≤ e 195 ^ 7 * m := by
    unfold slope at n
    trop [n.const, c]
  have l : ‖v 5 * ω⁻¹ ^ 5‖ ≤ e 195 ^ 9 * m :=
    (k.also (by trop [c]) (.const (v 5 * slope)) fun t ht => by
      dsimp only [d, b, slope, Generator.age]
      rw [add_mul, ← add_assoc, add_sub_cancel_right]
      trop [(W).norm_mem ht, c, scale]).const
  have offset : ‖v 5‖ ≤ e 195 ^ 14 * m := by trop [l, c]
  refine ⟨(h.also (by trop [c]) (.const r) (fun t ht => ?_)).const,
    by trop [c, scale], by trop [c, offset]⟩
  rw [rate, add_sub_cancel_left, Generator.age]
  trop [(W).norm_mem ht, c, scale, offset, u.norm_speed t]

lemma rate_ni (s : Stops) (v : Generator) (r) : NearlyInternalOn (rate v r) (win s false).span :=
  ((Slow.const _).add ((slow_age s v).mul (u.slow_speed s false).half)).reg.ni.onSet

/-! ## Harmonic projection by three tests -/

/-- We test for DC and cosine coefficient. The latter uses two tests
because of the slow phase shift coming from detuning itself. -/
def probe (s : Stops) (j : ℕ) : Fin 3 → 𝓡 → 𝓡 :=
  let w := win s false
  ![mask s j,
    w.modulate 1 (Stage.phase 1 0) (fun t => mask s j t * u.tailC 1 t),
    w.modulate 1 (Stage.phase 1 0 + cpi / 2) (fun t => mask s j t * u.tailS 1 t)]

lemma test (s : Stops) (j) (i) : Test (win s false) (probe s j i) := by
  have h := mask_bump s j
  fin_cases i
  · exact h.test
  · exact ((h.mul (u.slow_C _ _ one_ne_zero)).mono (one_mul _).le).modulate ..
  · exact ((h.mul (u.slow_S _ _ one_ne_zero)).mono (one_mul _).le).modulate ..

private lemma probe_add (s : Stops) (j) (t) :
    probe s j 1 t + probe s j 2 t = mask s j t * ccos (u.b t / 2) := by
  have e := u.split s false 1 0 t
  rw [Int.cast_one, one_mul, add_zero] at e
  rw [e, mul_add]
  simp only [Window.modulate, ← mul_assoc]; rfl

def harmonic (k : ℤ) (r : 𝓡) (f : 𝓡 → 𝓡) (t : 𝓡) :=
  f t * ccos (k * (u.b t / 2) + r)

/-- Signal/effect separating off DC. -/
private structure Reads (s : Stops) (j : ℕ) (f : 𝓡 → 𝓡) (x : 𝓡) : Prop where
  ni : NearlyInternalOn f (win s false).span
  read : (win s false).pair (mask s j) f = x

private lemma Reads.addGhost {x : 𝓡} {j} (hf : Reads s j f x)
    (hg : Reads s j g 0) : Reads s j (fun t => f t + g t) x :=
  ⟨hf.ni.add hg.ni, by rw [Window.pair_add (mask_bump s j).ni hf.ni hg.ni,
    hf.read, hg.read, add_zero]⟩

private lemma ghost {k : ℤ} (h : Slow W f m) (hk : k ≠ 0) (j : ℕ) (r) :
    Reads s j (harmonic k r f) 0 := by
  constructor
  · unfold harmonic
    exact (h.reg.mul (((RegularOn.const _).mul (u.regular_b.div_const _)).add
      (.const _)).ccos).ni.onSet
  have b := (mask_bump s j).mul h
  have c := b.mul (u.slow_C _ _ hk)
  have d := b.mul (u.slow_S _ _ hk)
  simp only [Window.pair, harmonic, smul_eq_mul, u.split s false k r, Window.modulate,
    mul_add, ← mul_assoc]
  refine (intervalIntegral_add (c.mod_ni k _) (d.mod_ni k _)).trans ?_
  rw [Window.kill c hk, Window.kill d hk, add_zero]

omit p [FarApart] in
private lemma twice (d c g x : 𝓡) :
    ccos x * (d + c * ccos x + g * ccos (x + cpi / 2)) =
      c / 2 + d * ccos x + c / 2 * ccos (2 * x) + g / 2 * ccos (2 * x + cpi / 2) := by
  rw [ccos_shift, ccos_shift, two_mul, ccos_add, csin_add]
  linear_combination c / 2 * csin_sq_add_ccos_sq x

lemma demod {dc : 𝓡} {c g} {m₁ m₂}
    (hc : Slow W c m₁) (hg : Slow W g m₂)
    (eqn : f = fun t => dc + harmonic 1 0 c t + harmonic 1 (cpi / 2) g t)
    (h : ∀ j, j ≤ n → ∀ i, ‖(W).pair (probe s j i) f‖ ≤ m) :
    ‖dc‖ ≤ m ∧ Muted s n c m := by
  have base j : Reads s j f ((W).pair (mask s j) (fun _ => dc)) := by
    rw [eqn]
    exact (Reads.addGhost ⟨.const _, rfl⟩
      (ghost hc one_ne_zero j 0)).addGhost (ghost hg one_ne_zero j _)
  constructor
  · have b : ‖(W).pair (mask s 0) f‖ ≤ m := h _ n.zero_le 0
    rwa [(base 0).read, Window.pair_const (mask_bump s 0).ni, mass, one_smul] at b
  have nc : NearlyInternalOn c (W).span := hc.reg.ni.onSet
  refine ⟨nc, fun j hj => ?_⟩
  have high : Reads s j (fun t => ccos (u.b t / 2) * f t)
      ((2 : 𝓡)⁻¹ • (W).pair (mask s j) c) := by
    have lo : Reads s j (fun t => c t / 2) ((2 : 𝓡)⁻¹ • (W).pair (mask s j) c) := by
      simp only [div_eq_inv_mul]
      exact ⟨(NearlyInternalOn.const _).mul nc, Window.pair_smul (mask_bump s j).ni nc _⟩
    have a := ((lo.addGhost (ghost (.const dc) one_ne_zero j 0)).addGhost
      (ghost hc.half two_ne_zero j 0)).addGhost (ghost hg.half two_ne_zero j (cpi / 2))
    rw [eqn]
    simpa only [harmonic, Int.cast_one, one_mul, Int.cast_ofNat, add_zero, twice] using a
  have e := Window.add_pair (test s j 1).ni (test s j 2).ni (base j).ni
  rw [show (W).pair (fun t => probe s j 1 t + probe s j 2 t) f =
      (W).pair (mask s j) (fun t => ccos (u.b t / 2) * f t) by
    simp only [Window.pair, probe_add, smul_eq_mul, mul_assoc], high.read] at e
  have q : ‖(2 : 𝓡)⁻¹ • (W).pair (mask s j) c‖ ≤ m :=
    e.symm ▸ um_add (h _ hj 1) (h _ hj 2)
  trop [q]

/-! ## Tests on both windows -/

private lemma ends (s : Stops) (i) : (win s false).b ≤ (win s i).b := by
  cases i
  · exact le_rfl
  exact s.upper

lemma test_more (h : Test W f) (i) : Test (win s i) f := by
  obtain ⟨φ, k, r, hb, rfl⟩ := h
  refine ⟨φ, k, r, ⟨⟨hb.reg, fun t _ => hb.jet_global t⟩, fun t ht => hb.supp t ?_⟩, rfl⟩
  intro hc
  rw [Window.core_iff] at hc
  exact ht ((win s i).core_iff.mpr
    ⟨hc.1, hc.2.mono (sub_le_sub_right (ends s i) t)⟩)

lemma same (h : Test W f) (i) {g : 𝓡 → AsymptoticVector3} (hg : Regular g) :
    (W).pair f g = (win s i).pair f g := by
  have n := (h.reg.smul hg).ni
  have e : intervalIntegral (W).b (win s i).b (fun t => f t • g t) = 0 := by
    refine intervalIntegral_eq_zero_of_uIcc fun t ht => ?_
    rw [uIcc_of_le (ends s i)] at ht
    rw [h.supp t (by
      rw [Window.core_iff]
      exact fun hc => hc.2.1.not_ge (sub_nonpos.mpr ht.1)), zero_smul]
  unfold Window.pair
  rw [← intervalIntegral_add_adjacent (b := (W).b) (c := (win s i).b) n.onSet n.onSet, e, add_zero]
  rfl

end Probes

/-!
## Ideal pilot rank

We test the ideal stage Jacobians for infinitesimal frame changes.
See `wedge` for the rank statement, already with alternation.

For each pair of generator slots and each row,
extract DC and cosine coefficients (`split` and `demod`).
DC acts only in the vertical (2) column, so it immediately reads
complementary entries from the two in-plane slots (0, 1).
On the other hand the cosine coefficient acts only in-plane;
it reads the vertical slot, then completes the in-plane slots.
-/

def jac (v : Generator) (t) :=
  v.mat * u.M t + v.age t • (u.D t * u.M t)

open Stage (Z P J clasp)

def K (v : Generator) : AsymptoticMatrix3 := !![0, 0, v 2; 0, 0, -v 1; 0, 0, v 0]

def C (v : Generator) (t : 𝓡) : AsymptoticMatrix3 :=
  !![v 0, rate v (-v 3) t + v 0 * u.b t, 0;
     rate v (v 3) t, v 0 + rate v (v 3) t * u.b t, 0;
     -v 2, v 1 - v 2 * u.b t, 0]

def coeff (v : Generator) (t) (L : AsymptoticMatrix3) :=
  (v.mat * L + (v.age t * (u.speed t / 2)) • (L * clasp)) * shear (u.b t)

section
omit [FarApart]

variable (v : Generator) (t : 𝓡)

lemma coeff_static : coeff v t Z = K v ∧ coeff v t P = C v t := by
  unfold Stage.Z Stage.P
  constructor <;>
    rw [coeff, Generator.mat, Stage.clasp, Matrix.mul_fin_three, Matrix.mul_fin_three]
  all_goals
    conv_lhs => lhs; simp
    rw [shear, Matrix.mul_fin_three]
  · simp [K]
  · simp [C, rate, add_comm, sub_eq_add_neg]

lemma coeff_add (A B) : coeff v t (A + B) = coeff v t A + coeff v t B := by
  unfold coeff
  rw [mul_add, add_mul A, smul_add, add_add_add_comm, add_mul]

lemma coeff_smul (r : 𝓡) (A) : coeff v t (r • A) = r • coeff v t A := by
  unfold coeff
  rw [mul_smul_comm, smul_mul_assoc, smul_comm _ r, ← smul_add, smul_mul_assoc]

lemma split :
    jac v t = K v + ccos (u.b t / 2) • coeff v t P +
      ccos (u.b t / 2 + cpi / 2) • coeff v t (-J) := by
  have r : jac v t = coeff v t (u.R t) := by
    rw [jac, Stage.DM, Stage.M, coeff, add_mul, mul_assoc, smul_mul_assoc, mul_assoc, smul_smul]
  rw [r, Stage.R, Stage.rot, coeff_add, coeff_add, coeff_smul, (coeff_static ..).1,
    ccos_shift,
    ← coeff_smul _ _ (-csin _)]
  simp

end

lemma slow_coeff (s : Stops) (v : Generator) (L : AsymptoticMatrix3) (i j) :
    ∃ k, Slow (win s false) (fun t => coeff v t L i j) k := by
  have h := (slow_age s v).mul (u.slow_speed s false).half
  have g := u.slow_b s false
  unfold coeff
  simp_rw [Angle.shear_line (u.b _)]
  exact ⟨_, ⟨(((RegularOn.const _).add (h.reg.smul (.const _))).matMul
    ((RegularOn.const _).add (g.reg.smul (.const _)))).entry i j, fun x hx =>
    (((JetBound.const _).add ((h.jet x hx).smul (.const _))).matMul
      ((JetBound.const _).add ((g.jet x hx).smul (.const _)))).entry i j⟩⟩

variable {m : ℝ} {g : Fin 3 → Generator}

/-- Projections of a tested wedge system. -/
structure Low (s : Stops) (g : Fin 3 → Generator) (m : ℝ) : Prop where
  cost : 0 ≤ m
  dc : ∀ i j r, ‖K (g i) r j - K (g j) r i‖ ≤ m
  cos : ∀ i j r, Muted s 2 (fun t => C (g i) t r j - C (g j) t r i) m

def Small (s : Stops) (g : Fin 3 → Generator) (m : ℝ) : Prop :=
  ∀ i j r, ∀ n, n ≤ 2 → ∀ k,
    ‖(win s false).pair (probe s n k)
      (fun t => jac (g i) t r j - jac (g j) t r i)‖ ≤ m

lemma Small.low (h : Small s g m) : Low s g m := by
  have both i j r : ‖K (g i) r j - K (g j) r i‖ ≤ m ∧
      Muted s 2 (fun t => C (g i) t r j - C (g j) t r i) m := by
    have k L : ∃ n, Slow W (fun t => coeff (g i) t L r j - coeff (g j) t L r i) n := by
      obtain ⟨_, a⟩ := slow_coeff s (g i) L r j
      obtain ⟨_, b⟩ := slow_coeff s (g j) L r i
      exact ⟨_, a.sub b⟩
    obtain ⟨_, a⟩ := k P
    obtain ⟨_, b⟩ := k (-J)
    simp only [← (coeff_static _ _).2]
    refine demod a b ?_ (h i j r)
    funext t
    simp only [harmonic, Int.cast_one, one_mul, add_zero, split, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, mul_sub, mul_comm _ (ccos _)]
    rw [add_sub_add_comm, add_sub_add_comm (K _ _ _)]
  exact ⟨(both 0 0 0).2.cost, fun i j r => (both i j r).1, fun i j r => (both i j r).2⟩

structure Front (v : Generator) (m : ℝ) : Prop where
  l : ‖v 0‖ ≤ m
  x : ‖v 1‖ ≤ m
  y : ‖v 2‖ ≤ m

namespace Low

lemma plane (h : Low s g m) (i : Fin 3) (hi : i ≠ 2) : Front (g i) m := by
  have d r : ‖K (g i) r 2‖ ≤ m := by
    have k : K (g 2) r i = 0 := by
      fin_cases i
      · fin_cases r <;> rfl
      · fin_cases r <;> rfl
      · contradiction
    simpa only [k, sub_zero] using h.dc i 2 r
  exact ⟨d 2, by rw [← norm_neg]; exact d 1, d 0⟩

lemma vertical (h : Low s g m) (j r) :
    Muted s 2 (fun t => C (g 2) t r j) m := by
  have k (v t) : C v t r 2 = 0 := by fin_cases r <;> rfl
  simpa only [k, sub_zero] using h.cos 2 j r

lemma front (h : Low s g m) (i) : Front (g i) (e 195 * m) := by
  have le : m ≤ e 195 * m := by trop [h.cost]
  by_cases hi : i ≠ 2
  · have k := h.plane i hi
    exact ⟨k.l.trans le, k.x.trans le, k.y.trans le⟩
  have := not_ne_iff.mp hi
  subst i
  have l : ‖g 2 0‖ ≤ m := Muted.const (h.vertical 0 0)
  have y : ‖g 2 2‖ ≤ m := by
    rw [← norm_neg]
    exact Muted.const (h.vertical 0 2)
  refine ⟨l.trans le, Muted.const ((h.vertical 1 2).also le (.const _) (fun t ht => ?_)),
    y.trans le⟩
  change ‖g 2 1 - g 2 2 * u.b t - _‖ ≤ _
  rw [sub_right_comm, sub_self]
  trop [y, h.cost, (u.slow_b _ _).norm t ht]

lemma slot0 (h : Low s g m) :
    Muted s 2 (rate (g 0) (-g 0 3)) (e 195 ^ 2 * m) := by
  refine (h.cos 0 1 0).also (by trop [h.cost]) (rate_ni ..) (fun t ht => ?_)
  change ‖rate (g 0) (-g 0 3) t + g 0 0 * u.b t - g 1 0 - _‖ ≤ _
  rw [sub_right_comm, add_sub_cancel_left]
  trop [h.cost, (h.front 0).l, (h.front 1).l, (u.slow_b _ _).norm t ht]

lemma slot1 (h : Low s g m) :
    Muted s 2 (rate (g 1) (g 1 3)) (e 195 ^ 30 * m) := by
  obtain ⟨x, y, z⟩ := detect _ _ h.slot0
  refine (h.cos 1 0 1).also (by trop [h.cost]) (rate_ni ..) (fun t ht => ?_)
  change ‖rate (g 1) (g 1 3) t - (g 0 0 + rate _ _ _ * u.b t) - _‖ ≤ _
  rw [sub_right_comm, sub_self, rate, Generator.age]
  trop [h.cost, x, y, z, (h.front 0).l, (W).norm_mem ht, u.norm_speed t, (u.slow_b _ _).norm t ht]

lemma recover (h : Low s g m) (i) : ‖g i‖ ≤ e 195 ^ 50 * m := by
  have d : ∃ r k, ‖g i 3‖ = ‖r‖ ∧ k ≤ e 195 ^ 30 * m ∧ Muted s 2 (rate (g i) r) k := by
    fin_cases i
    · exact ⟨_, _, (norm_neg _).symm, by trop [h.cost], h.slot0⟩
    · exact ⟨_, _, rfl, le_rfl, h.slot1⟩
    · exact ⟨_, _, rfl, by trop [h.cost], h.vertical 0 1⟩
  obtain ⟨r, k, e', l, w⟩ := d
  obtain ⟨a, b, c⟩ := detect _ _ w
  have f : e 195 * m ≤ e 195 ^ 50 * m := by trop [h.cost]
  have t : e 195 ^ 20 * k ≤ e 195 ^ 50 * m := by trop [h.cost, w.cost, l]
  refine (pi_norm_le_iff_of_nonneg (by trop [h.cost])).mpr ?_
  intro j
  fin_cases j
  · exact (h.front i).l.trans f
  · exact (h.front i).x.trans f
  · exact (h.front i).y.trans f
  · exact e'.le.trans (a.trans t)
  · exact b.trans t
  · exact c.trans t

end Low

lemma wedge (h : Small s g m) : ‖g‖ ≤ e 195 ^ 50 * m :=
  (pi_norm_le_iff_of_nonneg (by trop [h.low.cost])).mpr h.low.recover

end Tune
end StableCascade.SensingAperture

end

end OAI.MathematicalPhysics.NavierStokes
