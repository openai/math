module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerCharging.Edge
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Seam.Clock
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MovingLoop.Arclength
import OAI.Analysis.AsymptoticField.Integral
import OAI.Analysis.AsymptoticField.CIWidth
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerCharging.Stride
import OAI.Analysis.AsymptoticField.Ultrametric
import OAI.Analysis.AsymptoticField.Regular
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Integrating phase error

A common estimate both for the strip solver and for the sharper
calibration needed in the quiet slot. We also collect some common
facts on meridian slices and blank fields.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.LayerCharging.Bright

open Analysis.AsymptoticField Set Filter Topology
open Seam (epoch quiet_epoch)
open scoped FastPack

lemma norm_co {α : Type} [Norm α] (h : Co α) {D} (hh : ‖h‖ ≤ D) :
    h.All (fun f => ‖f‖ ≤ D) :=
  ⟨(le_max_left ..).trans hh,
    (le_max_left ..).trans ((le_max_right ..).trans hh),
    (le_max_right ..).trans ((le_max_right ..).trans hh)⟩

variable [Scale] [Params] [FarApart] {x : PlainPt}

abbrev pt (t z y q : 𝓡) : PlainPt := (((t, z), y), q)
abbrev setZ (x : PlainPt) (z : 𝓡) : PlainPt := pt (Frame.t x) z x.1.2 x.2
abbrev setT (x : PlainPt) (t : 𝓡) : PlainPt := pt t (Frame.z x) x.1.2 x.2

theorem setZ_mem {x} (hx : x ∈ plain.dom) (z) : setZ x z ∈ plain.dom :=
  ⟨⟨⟨hx.1.1.1, trivial⟩, hx.1.2⟩, hx.2⟩

theorem setT_mem {x} (hx : x ∈ plain.dom) {t} (ht : t ∈ hours.dom) : setT x t ∈ plain.dom :=
  ⟨⟨⟨ht, trivial⟩, hx.1.2⟩, hx.2⟩

abbrev zplus (x : PlainPt) (u : 𝓡) := setZ x (Frame.z x + u)

omit [Params] [FarApart] in
theorem zplus_eq (x : PlainPt) (u : 𝓡) :
    zplus x u = x + u • Frame.ez := by
  change _ = x + u • pt 0 1 0 0
  ext <;> simp [pt] <;> rfl

omit [Params] [FarApart] in
theorem cycle (x : PlainPt) : x + Frame.ez = zplus x 1 := by
  rw [zplus_eq, one_smul]

abbrev Per (f : Plain) := Function.Periodic f Frame.ez

theorem setZ_regular (u : Plain) (hx : x ∈ plain.dom) : Regular (fun z => u (setZ x z)) :=
  u.reg.comp ((((RegularOn.const _).prod .id).prod (.const _)).prod (.const _))
    (fun _ _ => setZ_mem hx _)

theorem setZ_per {u} (hu : Per u) : Function.Periodic (fun z => u (setZ x z)) 1 :=
  fun z => (congrArg u (cycle (setZ x z)).symm).trans (hu _)

theorem setZ_deriv (u : Plain) (hx : x ∈ plain.dom) (z) :
    HasDerivAt (fun s => u (setZ x s)) (TrigonometricField.dz u (setZ x z)) z := by
  refine u.along (g := setZ x) ?_ (setZ_mem hx z)
  have h : setZ x = fun s => setZ x 0 + s • Frame.ez := by
    funext s
    rw [← zplus_eq]
    change _ = setZ x (0 + s)
    rw [zero_add]
  rw [h]
  exact dc_affine ..

abbrev clock := clockAxis plain

theorem clock_set (x t) : clock.set x t = setT x t := by
  change Frame.setT x t = _
  rw [Frame.setT_prod, Frame.setT_prod, Frame.setT_base]
  rfl

lemma epoch_mem : epoch ∈ hours.dom := quiet_epoch.mem

lemma epoch_ge : 2 / 3 ≤ epoch := quiet_epoch.still.ge

theorem still {t} (ht : t ∈ hours.dom) (hl : 2 / 3 ≤ t) : t ∈ ChargingGeometry.still :=
  ⟨(by norm_num [ChargingGeometry.calm] : ChargingGeometry.calm < 2 / 3).trans_le hl, sub_pos.mp (one_sub_pos ht)⟩

section

variable [MovingLoop] [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected] [ChargingGeometry.Ray]

variable {slow : Bool} {b : Block} {s : Strip} {c : 𝓡} {h : Co Plain} {z : Blank} {r : ℝ}
    (hz : Blank.Result slow r b s c h z)
include hz

theorem vel_clear [MovingLoop.Wind] [MovingLoop.Room] : Clear slow r (h.vel z.ub) :=
  (((Clear.one hz.fed.rate_one).add hz.fed.clear.1).mul hz.ub_clear).add hz.fed.clear.2.1

theorem k_quiet (hx : x ∈ plain.dom) (ht : 2 / 3 ≤ Frame.t x) :
    ‖z.k x - 1‖ ≤ scalePowerNorm (-0.84) := by
  have h := hz.k_close hx (.inr ht)
  rwa [ChargingGeometry.Ray.J_still _ (p := point x)
    (still hx.1.1.1 ht), norm_one, mul_one, map_one] at h

theorem width_quiet (hx : x ∈ plain.dom) (ht : 2 / 3 ≤ Frame.t x) :
    ‖(c ^ 2) • z.k x - 1‖ ≤ scalePowerNorm (-0.84) := by
  have h := k_quiet hz hx ht
  apply um_trans _ h
  rw [show (c ^ 2) • z.k x - z.k x = (c ^ 2 - 1) • z.k x by rw [sub_smul, one_smul], norm_smul,
    ← one_pow 2, sq_sub_sq]
  trop [hz.fed.cal, h]

theorem vel_quiet (hx : x ∈ plain.dom) (ht : 2 / 3 ≤ Frame.t x) :
    ‖h.vel z.ub x - lab b s x.2‖ ≤ scalePowerNorm (-0.84) * max 1 ‖lab b s x.2‖ := by
  have h := hz.vel_close hx (.inr ht)
  rwa [ChargingGeometry.Ray.P_still _ (p := point x) (still hx.1.1.1 ht)] at h

theorem vel_le (hx : x ∈ plain.dom) : ‖h.vel z.ub x‖ ≤ max 1 ‖lab b s x.2‖ := by
  have hh := norm_co h (hz.fed.norm.trans (by trop [] : scalePowerNorm (-0.84) ≤ 1))
  change ‖(1 + h.a x) * z.ub x + h.b x‖ ≤ _
  apply um_add _ ((h.b.norm_apply_le _).trans (hh.2.1.trans (le_max_left ..)))
  exact um_mul_left (um_add norm_one.le ((h.a.norm_apply_le _).trans hh.1)) (hz.ub_bound hx)
end

variable [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room]

omit [FarApart] in
open MovingLoop in
lemma calm_swing {f : 𝓡 → 𝓒} (hf : Regular f) (hp : Function.Periodic f 1) {d : ℝ}
    (hd : 0 ≤ d) (h : ∀ x, ‖dirDerivWithin univ 1 f x‖ ≤ d * ‖g (ChargingGeometry.calm, x)‖) (x y) :
    ‖f x - f y‖ ≤ d := by
  obtain ⟨z, hz, e⟩ := exists_Ico_period hf.ni hp zero_lt_one y x
  rw [e, ← one_smul 𝓡 (f z - f y), ← intervalIntegral_dirDerivWithin hf]
  have w := (regular_right regular_g ChargingGeometry.calm).ni
  refine (norm_intervalIntegral_le_norm_intervalIntegral
    (hf.cd uniqueDiffOn_univ _).ni.onSet w.onSet (fun _ _ => (g_pos _).le) hd
    (fun t _ => h t)).trans (mul_le_of_le_one_right hd ?_)
  refine (w.onSet.norm_intervalIntegral_segment
    (fun _ _ => (g_pos _).le) le_rfl hz.1 hz.2.le).trans_eq ?_
  rw [intervalIntegral_period w (fun t => by simpa using period_g (ChargingGeometry.calm, t))]
  exact Room.len_neck ChargingGeometry.join_lt_calm.le

/-- Compare the periodic part of a phase with a periodic reference profile
plus time-linear drift. Integrate in arclength at epoch, then in time. -/
theorem two_leg {f : Plain} (hp : Per f)
    {x} (hx : x ∈ plain.dom)
    {A : 𝓡 → 𝓒} (ha : Regular A) (hper : Function.Periodic A 1) (h0 : A 0 = 0)
    (V : 𝓒) {M B R : ℝ} (hm : 0 ≤ M)
    (hz : ∀ ξ, ‖TrigonometricField.dz f (setZ (setT x epoch) ξ) - dirDerivWithin univ 1 A ξ‖ ≤
      M * ‖MovingLoop.g (ChargingGeometry.calm, ξ)‖)
    (ht : ∀ t ∈ uIcc epoch (Frame.t x), ‖TrigonometricField.dt f (setT x t) + V‖ ≤ B)
    (mark : ‖f (setZ (setT x epoch) 0) - Slot.t0 • V‖ ≤ R)
    (hz' : M ≤ R) (ht' : ‖1 - Frame.t x‖ * B ≤ R) :
    ‖f x - (A (Frame.z x) + (1 - Frame.t x) • V)‖ ≤ R := by
  let y := setT x epoch
  have hy := setT_mem hx epoch_mem
  have fr := setZ_regular f hy
  have swing : ‖(f y - A (Frame.z x)) - (f (setZ y 0) - A 0)‖ ≤ M := by
    refine calm_swing (fr.sub ha) ((setZ_per hp).sub hper) hm ?_ (Frame.z x) 0
    intro ξ
    rw [fr.atPoint.cdr.dirDerivWithin_sub ha.atPoint.cdr, dirDerivWithin_univ,
      show fderiv 𝓡 (fun ξ => f (setZ y ξ)) ξ 1 = TrigonometricField.dz f (setZ y ξ)
        from (setZ_deriv f hy ξ).deriv]
    exact hz ξ
  rw [h0, sub_zero] at swing
  have space := um_trans (swing.trans hz') mark
  have hi := hours.ordConnected.uIcc_subset epoch_mem
    (show Frame.t x ∈ hours.dom from hx.1.1.1)
  have time := ((clock.ni_set f hx).mono hi).add (NearlyInternalOn.id.smul (.const V))
  simp_rw [clock_set] at time
  have hd (t) (h : t ∈ uIcc epoch (Frame.t x)) := clock.hasDerivAt_set f hx (hi h)
  simp_rw [clock_set] at hd
  have dd := time.norm_sub_le' (f' := fun t => TrigonometricField.dt f (setT x t) + V)
    (fun t h => ((hd _ h).add (by
      simpa using (hasDerivAt_id' t).smul_const V)).hasDerivWithinAt) ht
  have bn : 0 ≤ B := le_trans (norm_nonneg _) (ht _ left_mem_uIcc)
  have dist : ‖Frame.t x - epoch‖ ≤ ‖1 - Frame.t x‖ := by
    rw [epoch, ← sub_add, norm_sub_rev 1]
    exact um_add le_rfl ((hours_left hx.1.1.1).trans_eq (norm_sub_rev ..))
  have both := um_add (dd.trans ((mul_le_mul_of_nonneg_right dist bn).trans ht')) space
  refine le_trans (le_of_eq (congrArg norm ?_)) both
  rw [show setT x (Frame.t x) = x from rfl, show setT x epoch = y from rfl]
  rw [epoch, sub_smul, sub_smul]
  abel

/-- Version comparing full phases, with a common winding offset L.
Assume exact phase data at zero, and that in space at the epoch
the arclength derivative mismatch costs M. -/
theorem two_leg_winding {f : Plain} (hp : Per f) (hx : x ∈ plain.dom)
    {A : 𝓡 → 𝓡} (ha : Regular A) {L : 𝓡} (hper : ∀ ξ, A (ξ + 1) = A ξ + L)
    (h0 : A 0 = 0) (V : 𝓡) {M B R : ℝ} (hm : 0 ≤ M)
    {ρ K : 𝓡 → 𝓒}
    (da : ∀ ξ, cOfReal (dirDerivWithin univ 1 A ξ) = MovingLoop.g (ChargingGeometry.calm, ξ) * ρ ξ)
    (dz : ∀ ξ, TrigonometricField.dz f (setZ (setT x epoch) ξ) = MovingLoop.g (epoch, ξ) * K ξ - L)
    (err : ∀ ξ, ‖K ξ - ρ ξ‖ ≤ M)
    (ht : ∀ t ∈ uIcc epoch (Frame.t x), ‖TrigonometricField.dt f (setT x t) + cOfReal V‖ ≤ B)
    (mark : f (setZ (setT x epoch) 0) = cOfReal (V * Slot.t0))
    (hz' : M ≤ R) (ht' : ‖1 - Frame.t x‖ * B ≤ R) :
    ‖f x - (cOfReal (A (Frame.z x) - L * Frame.z x) +
      (1 - Frame.t x) • cOfReal V)‖ ≤ R := by
  have hl : Regular (fun ξ => L * ξ) := (RegularOn.const _).mul .id
  refine two_leg hp hx ((ha.sub hl).ofReal) ?_ ?_ _ hm ?_ ht ?_ hz' ht'
  · intro ξ
    dsimp only
    rw [hper, mul_add, mul_one, add_sub_add_right_eq_sub]
  · rw [h0, mul_zero, sub_self, map_zero]
  · intro ξ
    have dL : dirDerivWithin univ 1 (fun z => L * z) ξ = L := by simp [dirDerivWithin]
    rw [dz, quiet_epoch.still.rest.g, (ha.sub hl).atPoint.cdr.dirDerivWithin_ofReal,
      ha.atPoint.cdr.dirDerivWithin_sub hl.atPoint.cdr, dL, map_sub, da,
      sub_sub_sub_cancel_right, ← mul_sub, norm_mul, norm_algebraMap', mul_comm]
    exact mul_le_mul_of_nonneg_right (err ξ) (norm_nonneg _)
  · rw [mark, Algebra.smul_def, map_mul, mul_comm, sub_self, norm_zero]
    exact hm.trans hz'

omit [Params] [FarApart] [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room] in
theorem drift_real {y : 𝓒} {A L V t : 𝓡} :
    L + cre y - (A + V * t) = cre (y - (cOfReal (A - L) + t • cOfReal V)) := by
  rw [map_sub, map_add, map_smul, cre_ofReal, cre_ofReal, smul_eq_mul, mul_comm]
  abel

theorem winding_dz_iff {f : Plain} {L : 𝓡} {K : 𝓒} (hx : x ∈ plain.dom) :
    TrigonometricField.dz f x = MovingLoop.g (point x) *
      K - L ↔ stride f x + L • (invG : Plain) x = K := by
  rw [stride_apply, TrigonometricField.mul_apply, Algebra.smul_def, mul_comm (L : 𝓒), ← mul_add,
    invG_apply hx, cOfReal_apply, map_inv₀, inv_mul_eq_iff_eq_mul₀, eq_sub_iff_add_eq]
  exact (map_ne_zero _).mpr (MovingLoop.g_pos _).ne'

end HarmonicTransfer.LayerCharging.Bright

end

end OAI.MathematicalPhysics.NavierStokes
