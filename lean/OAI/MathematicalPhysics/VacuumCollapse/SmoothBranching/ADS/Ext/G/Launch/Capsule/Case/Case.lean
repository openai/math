module

import Mathlib.Analysis.Real.Pi.Bounds
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Capsule.Shape
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Capsule.CapsuleOK
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Capsule.Pin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Spoke
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Metro.Tie
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.ExteriorEllAxialKAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.CanvasPolar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.CanvasAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Geometry of the capsule

Reflecting proof (ADS G end). The compatibility of the two legs at
their common wall patch. There are two levels:

* through the yard, common coordinates and nominal geometry;
* through the badge, overlap with both legs at once.

Importantly, in the wider yard one can sample coefficients back onto
individual leg charts, retaining the angular widths of variation, and
the results extend globally along the leg with the right palette.

Here we treat coordinates and reference geometry. The other main step
is fitting an actual Yang-Mills field through the yard before inserting
the individual waves.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Capsule.Case

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Ultra.Auction

open ZoomCalc AxK Wave Wave.Pr Screen
open scoped Matrix

variable [Request] [Design] [Block]

/-!
## Capsule pan

Polar coordinates and the capsule around the wall.
-/

section

class Spins [Loom] [Capsule] : Prop where
  lam : Price 100 (lam - 1)
  yaw : Price 100 yaw

variable {x y : KV 4} {p : ℝ} {r : K}

def Hot (r : K) : Prop := High 0 (r - K.pi / 2)

theorem Hot.sector (h : Hot r) : r ∈ Pulse.sector :=
  Pulse.sector_stay Pulse.sector_wall h

theorem Hot.unit (h : Hot r) : ExactPrice 0 r := by
  unfold Hot at h; zprice [h]

theorem Hot.big (h : Hot r) : 1 < r := by
  have : (3 : K) ≤ K.pi := by
    simpa only [map_ofNat, K.pi] using K.real_strictMono.monotone Real.pi_gt_three.le
  unfold Hot at h
  have := h.abs_lt (ExactPrice.real (show (1:ℝ)/2 ≠ 0 by norm_num)).low
  norm_num [map_ofNat] at this
  linarith [(abs_lt.mp this).1]

theorem Hot.pos (h : Hot r) : 0 < r := lt_trans zero_lt_one h.big

theorem srad_eq (x : KV 4) : srad x = krad (ksp x) := by
  rw [srad, ← krad_sq, K.sqrt_sq (krad_nonneg _)]

theorem Hot.rad (h : Hot (chi x)) : ExactPrice 0 (srad x) := by
  have a := Pulse.val_rho h.sector
  rw [chi, Pulse.rho_angle] at a
  rw [srad_eq]
  zprice [a, show ExactPrice 0 (Pulse.angle _) from h.unit]

theorem chi_eq (x : KV 4) : chi x = 2 * K.arctan (srad x) := by
  rw [chi, Pulse.angle, srad_eq, mul_div_cancel_left₀ _ two_ne_zero]

section
variable [AxK.Theory]
theorem srad_disc (h : y ∈ disc p x) : High p (srad y - srad x) :=
  let ⟨q, hq, h⟩ := h
  ⟨q, hq, AxK.Theory.price_srad_sub h⟩

theorem Hot.stay (h : Hot (srad x)) (hy : y ∈ disc 0 x) : Hot (srad y) := by
  simpa only [Hot, sub_add_sub_cancel] using (srad_disc hy).add h

theorem chi_disc (h : y ∈ disc p x) : High p (chi y - chi x) := by
  rw [chi_eq, chi_eq, ← mul_sub]
  obtain ⟨q, hq, h⟩ := srad_disc h
  exact ⟨q, hq, by simpa only [zero_add] using (Price.ofNat 2).mul h.arctan_sub⟩

theorem Hot.keep (h : Hot (chi x)) (hy : y ∈ disc 0 x) : Hot (chi y) := by
  simpa only [Hot, sub_add_sub_cancel] using (chi_disc hy).add h
end

theorem ray_smul (x : KV 4) : srad x • (rayUnit x).val = ksp x := by
  rw [srad_eq]
  exact KSph.krad_smul_toSph _

theorem tray (h : srad x ≠ 0) : sdir x = (rayUnit x).val := by
  rw [sdir, ← ray_smul, inv_smul_smul₀ h]

theorem rim_iff : x ∈ rim ↔ Hot (srad x) := by
  change High 0 (_ - _) ↔ High 0 (_ - _)
  exact ⟨fun h => by simpa only [neg_sub] using h.neg,
    fun h => by simpa only [neg_sub] using h.neg⟩

variable [Loom] [Capsule]

/-- Pan from polar coordinates. -/
def pan (u r : K) (n : KS2) : KV 4 :=
  rot (yaw * u) (ktx (lam * u) (r • n.val))

theorem pan_time (u r : K) (n : KS2) : pan u r n 0 = lam * u := rfl

theorem pan_rad [AxK.Theory] (u : K) (n : KS2) (hr : 0 ≤ r) :
    srad (pan u r n) = r := by
  rw [pan, AxK.Theory.srad_rot, srad_eq, ksp_ktx, krad_smul, KSph.krad_val, abs_of_nonneg hr, mul_one]

theorem Hot.chi (h : Hot (srad x)) (σ) : chi (disk σ x) = srad x :=
  Pulse.angleAt_pt _ _ h.sector h.pos

theorem Hot.hot (h : Hot (srad x)) (σ) : Hot (Launch.chi (disk σ x)) :=
  h.chi σ ▸ h

theorem Hot.aim (h : Hot (srad x)) (σ) : rayUnit (disk σ x) = aim x :=
  Pulse.dirAt_pt _ _ h.sector h.pos

theorem Hot.scale (h : Hot (srad x)) (σ) : kZ (disk σ x) = omega x :=
  Pulse.kZ_pt _ _ h.sector

variable [Spins]

theorem lu : ExactPrice 0 lam := by zprice [Spins.lam]

theorem pan_t (u r : K) (n : KS2) : t (pan u r n) = u :=
  mul_div_cancel_left₀ _ lu.ne_zero

omit [Spins] in
theorem enter_pan (σ) (x) :
    enter σ x = pan (x 0 + branch σ) (chi x) (rayUnit x) := by
  dsimp only [enter, pan]
  by_cases h : srad x = 0
  · rw [chi_eq, h, K.arctan_zero, mul_zero, zero_smul, zero_smul]
  rw [tray h]

variable [AxK.Theory]

omit [Spins] in
theorem enter_rad (σ) (x) : srad (enter σ x) = chi x := by
  rw [enter_pan, pan_rad]
  have := K.arctan_strictMono.monotone (AxK.Theory.srad_nonneg x)
  rw [K.arctan_zero] at this
  rw [chi_eq]; exact mul_nonneg zero_le_two this

theorem pan_aim (u : K) (n : KS2) (hr : 0 < r) :
    aim (pan u r n) = n := by
  have a := pan_rad u n hr.le
  rw [pan, AxK.Theory.srad_rot] at a
  rw [aim, pan_t, pan, neg_mul, AxK.Theory.rot_neg_rot]
  apply Subtype.ext
  apply smul_right_injective _ hr.ne'
  have h := ray_smul (ktx (lam * u) (r • n.val))
  rwa [a, ksp_ktx] at h

theorem pan_self (x) : pan (t x) (srad x) (aim x) = x := by
  let u := yaw * t x
  have h := ray_smul (rot (-u) x)
  rw [AxK.Theory.srad_rot] at h
  rw [pan, aim, neg_mul, h]
  have h₀ : lam * t x = rot (-u) x 0 :=
    mul_div_cancel₀ _ lu.ne_zero
  rw [h₀, ktx_ksp, AxK.Theory.rot_rot_neg]

omit [Spins] [AxK.Theory] in
theorem disk_t (σ) (x) : disk σ x 0 = t x - branch σ := rfl

theorem Hot.back (h : Hot (srad x)) (σ) : enter σ (disk σ x) = x := by
  rw [enter_pan, h.chi, h.aim, disk_t, sub_add_cancel, pan_self]

theorem Hot.enter (h : Hot (Launch.chi x)) (σ) : disk σ (enter σ x) = x := by
  rw [disk, enter_rad, enter_pan, pan_t, pan_aim _ _ h.pos, add_sub_cancel_right]
  exact Pulse.pt_at x

end

/-!
## Capsule charts

Reflecting proof (ADS G end). Holomorphic charts around the wall.
-/

section

open Cal

/-- A chart with standard regularity on a wide patch. -/
structure Palm (f : KV 4 → KV 4) (U : Set (KV 4)) : Prop where
  stay {x} : x ∈ U → disc 0 x ⊆ U
  lifts : LiftsOn f U
  hol {x} : x ∈ U → Hol f (disc 0 x)
  price {x y} : x ∈ U → y ∈ disc 0 x → Price 0 (f y - f x)

variable {x y : KV 4} {p : ℝ}

namespace Palm
variable {f : KV 4 → KV 4} {U : Set (KV 4)}

theorem regular (h : Palm f U) : RegularZ 0 f U :=
  ⟨h.lifts.mono (fun _ ⟨_, hu, hv⟩ => h.stay hu hv), fun _ hx => h.hol hx⟩

theorem jac_lift [TransferTheory] [FilterTheory] (h : Palm f U) : LiftsOn (Jac f) U :=
  Metro.jac_lift h.lifts (fun _ hx => ⟨h.stay hx, h.hol hx⟩)

variable [ArcTheory]

theorem jac (h : Palm f U) (hx : x ∈ U) : Price 0 (Jac f x) := by
  intro i j
  have a := (h.hol hx).apply i
  have b := (a.sub (.const (f x i))).price_difZ_disc
    (fun _ hy => (h.price hx hy).apply i) mem_disc_self
    (show Price 0 (Pi.single j (1 : K)) from fun k => by
      rw [Pi.single_apply]; split
      · exact .one
      · exact .zero)
  rw [(a.at_disc mem_disc_self).difZ_sub (.const _), difZ_const, sub_zero, add_zero, sub_zero] at b
  exact b

theorem maps (h : Palm f U) (hx : x ∈ U) (hp : 0 ≤ p) :
    Set.MapsTo f (disc p x) (disc p (f x)) :=
  Metro.jac_maps ((h.hol hx).mono (disc_anti hp))
    (fun _ hy => h.jac (h.stay hx (disc_anti hp hy)))

end Palm

theorem exact_ksp (h : ExactPrice 0 (srad x)) : ExactPrice 0 (ksp x) := by
  rwa [srad_eq, exactPrice_krad_iff] at h

theorem price_pair (a : Price p (x 0)) (b : Price p (ksp x)) : Price p x :=
  ktx_ksp x ▸ a.ktx b

variable [Loom] [Capsule]

def angle (x : KV 4) := -yaw * t x
def undo (x : KV 4) := rot (angle x) x

theorem lifts_t {U} : LiftsOn t U := by
  unfold t
  simp only [div_eq_mul_inv]
  exact .mul (LiftsOn.id.apply 0) (.const _)

theorem hol_t {U} : Hol t U := by
  unfold t
  simp only [div_eq_mul_inv]
  exact .mul (Hol.id.apply 0) (.const _)

variable [AxK.Theory]

theorem hot_undo (h : Hot (srad x)) : Hot (srad (undo x)) := by
  rwa [undo, AxK.Theory.srad_rot]

theorem lifts_undo {U} : LiftsOn undo U :=
  AxK.Theory.model_rot.lifts.comp (.pair (.mul (.const _) lifts_t) .id) (fun _ _ => trivial)

variable [Spins]

omit [AxK.Theory] in
theorem t_disc (h : y ∈ disc p x) : High p (t y - t x) := by
  rw [t, t, ← sub_div, div_eq_mul_inv]
  have h' : High p (y 0 - x 0) := (mem_disc.mp h).apply _
  simpa only [neg_zero, add_zero] using h'.mul_price lu.inv.price

omit [AxK.Theory] in
theorem cheap : Price 0 yaw := Spins.yaw.mono (by norm_num)

omit [AxK.Theory] in
theorem angle_disc (h : y ∈ disc p x) : angle y ∈ disc p (angle x) := by
  rw [mem_disc, angle, angle, ← mul_sub]
  simpa only [zero_add] using cheap.neg.mul_high (t_disc h)

theorem hol_undo (x) : Hol undo (disc 0 x) :=
  (AxK.Theory.hol_rot (angle x)).comp (.pair (.mul (.const _) hol_t) .id)
    (fun _ h => ⟨angle_disc h, trivial⟩)

variable [KmanTheory]

theorem aim_reg : RegularZ 0 aim {x | Hot (srad x)} where
  lifts := Pulse.lifts_dirAt.comp lifts_undo
    (fun _ ⟨_, h₀, h⟩ => (exact_ksp (hot_undo (Hot.stay h₀ h)).unit).ne_zero)
  hol _ hx := (Pulse.hol_dirAt 0).comp (hol_undo _)
    (fun _ h => Pulse.exactPrice_rhoAt.mpr (exact_ksp (hot_undo (Hot.stay hx h)).unit))

variable [ArcTheory] [ElemTheory]

theorem disk_palm (σ) : Palm (disk σ) {x | Hot (srad x)} where
  stay h _ := Hot.stay h
  lifts := Pulse.lifts_pt.comp
    (.pair (lifts_t.sub (.const _))
      (.pair (AxK.Theory.model_srad.lifts.mono (Set.subset_univ _))
        (aim_reg.lifts.mono subset_kThick)))
    (fun _ h => ⟨trivial, Hot.sector h, trivial⟩)
  hol h := Pulse.hol_pt.comp
    (.pair (hol_t.sub (.const _))
      (.pair (AxK.Theory.hol_srad (Hot.unit h).low) (aim_reg.hol _ h)))
    (fun _ hy => ⟨trivial, (Hot.stay h hy).sector, trivial⟩)
  price h hy := price_pair (by
      rw [Pi.sub_apply, disk_t, disk_t, sub_sub_sub_cancel_right]
      exact (t_disc hy).price)
    (by
      rw [ksp_sub]
      exact (exact_ksp ((Hot.stay h hy).hot σ).rad).price.sub
        (exact_ksp (Hot.hot h σ).rad).price)

section
omit [ArcTheory] [ElemTheory] [KmanTheory]
omit [Spins] in
theorem lifts_pan : Lifts (fun u : K × K × KS2 => pan u.1 u.2.1 u.2.2) :=
  AxK.Theory.model_rot.lifts.comp
    (.pair (.mul (.const yaw) LiftsOn.id.fst)
      ((Pulse.lifts_ktx 3).comp
        (.pair (.mul (.const lam) LiftsOn.id.fst)
          (LiftsOn.id.snd.fst.smul LiftsOn.id.snd.snd.ksph_val))
        (fun _ _ => trivial)))
    (fun _ _ => trivial)

theorem hol_pan (u : K) :
    Hol (fun u : K × K × KS2 => pan u.1 u.2.1 u.2.2) {a | a.1 ∈ disc 0 u} := by
  intro a h m
  have e := AxK.Theory.hol_rot (yaw * u)
    (.pair (.mul (.const yaw) h.fst)
      (.ktx (.mul (.const lam) h.fst) (h.snd.fst.smul h.snd.snd.ksph_val)))
    (fun _ ht => ⟨by
      dsimp only
      rw [mem_disc, ← mul_sub]
      simpa only [zero_add] using cheap.mul_high (mem_disc.mp (m ht)), trivial⟩)
  exact e

omit [Spins] in
theorem Hot.enter_hot (h : Hot (Launch.chi x)) (σ) : Hot (srad (Capsule.enter σ x)) := by
  rwa [enter_rad]
end

theorem enter_palm (σ) : Palm (enter σ) {x | Hot (chi x)} where
  stay h _ := Hot.keep h
  lifts := by
    rw [funext (enter_pan σ)]
    exact lifts_pan.comp (f := fun y : KV 4 => (y 0 + branch σ, chi y, rayUnit y))
      (.pair ((LiftsOn.id.apply 0).add (.const (branch σ)))
        (.pair (Pulse.lifts_angleAt.restrict _)
          (Pulse.lifts_dirAt.mono (fun _ h => (exact_ksp (Hot.rad h)).ne_zero))))
      (fun _ _ => trivial)
  hol {x} h := by
    rw [funext (enter_pan σ)]
    have g : ∀ y ∈ disc 0 x, ExactPrice 0 (Pulse.rhoAt y) := fun _ hy =>
      Pulse.exactPrice_rhoAt.mpr (exact_ksp (Hot.keep h hy).rad)
    exact (hol_pan (x 0 + branch σ)).comp (f := fun y : KV 4 => (y 0 + branch σ, chi y, rayUnit y))
      (.pair ((Hol.id.apply 0).add (.const (branch σ)))
        (.pair ((Pulse.hol_angleAt 0).mono (fun _ => g _)) ((Pulse.hol_dirAt 0).mono (fun _ => g _))))
      (fun y hy => by
        change High 0 (y 0 + branch σ - _)
        rw [add_sub_add_right_eq_sub]
        exact (mem_disc.mp hy).apply 0)
  price h hy := price_pair (by
      rw [Pi.sub_apply, enter_pan, enter_pan, pan_time, pan_time, ← mul_sub, add_sub_add_right_eq_sub]
      exact (lu.price.mul ((mem_disc.mp hy).price.apply 0)).mono (by simp))
    (by
      rw [ksp_sub]
      exact (exact_ksp ((Hot.keep h hy).enter_hot σ).unit).price.sub
        (exact_ksp (Hot.enter_hot h σ).unit).price)

theorem Hot.jac (h : Hot (srad x)) (σ) :
    Jac (Capsule.enter σ) (disk σ x) * Jac (disk σ) x = 1 := by
  rw [← Metro.jac_comp (show HolAt _ _ from ⟨0, (enter_palm σ).hol (h.hot σ)⟩)
      (show HolAt _ _ from ⟨0, (disk_palm σ).hol h⟩), ← Metro.jac_id (x := x)]
  exact Metro.jac_congr (Filter.mem_of_superset (disc_mem_nhdsZ 0)
    (fun _ hy => (h.stay hy).back σ))

end

/-!
## The capsule turn

Reflecting proof (ADS G end). Computing the chart differential and the reference geometry.
-/

section

open Cal Filter
variable {x : KV 4}

def dn (x v : KV 4) : KV 3 := (srad x)⁻¹ • (ksp v - (dr x ⬝ᵥ v) • sdir x)

theorem Hot.diff_rad [AxK.Theory] [ArcTheory] (h : Hot (srad x)) (v) :
    HasDifZ srad x v (dr x ⬝ᵥ v) :=
  AxK.Theory.difZ_srad h.pos v ▸
    (show HolAt srad x from ⟨_, AxK.Theory.hol_srad h.unit.low⟩).hasDifZ v

theorem Hot.diff_dir [AxK.Theory] [ArcTheory] (h : Hot (srad x)) (v) :
    HasDifZ sdir x v (dn x v) := by
  refine (((h.diff_rad v).inv h.unit.ne_zero).smul
    (show HasDifZ ksp x v (ksp v) from hasDifZ_pi_iff.mpr
      (fun i => HasDifZ.id.apply i.succ))).congr_value ?_
  unfold dn sdir
  rw [div_eq_mul_inv, ← inv_pow]
  module

theorem dn_radial [AxK.Theory] (h : Hot (srad x)) : dn x (dr x) = 0 := by
  rw [dn, AxK.Theory.dr_dot_self h.pos, one_smul, dr, ksp_ktx, sdir, sub_self, smul_zero]

theorem skew_cubic : (rotGen : Sq 3 K)^2 * rotGen = -rotGen := by
  rw [pow_two]
  apply vecExt3 <;> apply vecExt3 <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, rotGen]

theorem diff_yaw [ElemTheory] {f : KV 4 → K} {v a} (h : HasDifZ f x v a) :
    HasDifZ (fun y => Rigid.yaw3 (f y)) x v (a • (Rigid.yaw3 (f x) * rotGen)) := by
  simp only [Rigid.yaw3_poly]
  refine (((HasDifZ.const 1).add (h.sin.smul (.const rotGen))).add
    (((HasDifZ.const 1).sub h.cos).smul (.const _))).congr_value ?_
  rw [add_mul, add_mul, one_mul, smul_mul_assoc, smul_mul_assoc, skew_cubic, ← pow_two]
  module

def half (x : KV 4) : K := Pulse.rho (srad x) / 2

def factor (x : KV 4) : K := 1 + K.cos (srad x)

theorem Hot.factor_ne (h : Hot (srad x)) : factor x ≠ 0 :=
  (Pulse.one_add_cos_pos h.sector).ne'

theorem Hot.diff_half [AxK.Theory] [ArcTheory] [ElemTheory] (h : Hot (srad x)) (v) :
    HasDifZ half x v ((factor x)⁻¹ * (dr x ⬝ᵥ v)) := by
  unfold half
  simp only [div_eq_mul_inv]
  refine (((h.diff_rad v).comp (show HolAt Pulse.rho (srad x) from
    ⟨_, Pulse.regular_rho.hol _ h.sector⟩)).mul (.const _)).congr_value ?_
  rw [(Pulse.hasDifZ_rho h.sector _).difZ, factor, Pulse.factor_eq h.sector, inv_div]
  ring

variable [Loom] [Capsule]

def turn (x : KV 4) := Rigid.yaw3 (angle x)
def dtau (v : KV 4) := v 0 / lam
def step (x v : KV 4) :=
  ((factor x)⁻¹ * (dr x ⬝ᵥ v)) • sdir x +
    half x • ((-yaw * dtau v) • (rotGen *ᵥ sdir x) + dn x v)

theorem diff_t (x v) : HasDifZ t x v (dtau v) := by
  unfold t dtau
  simp only [div_eq_mul_inv]
  simpa only [mul_zero, add_zero] using
    ((HasDifZ.id (x := x) (v := v)).apply 0).mul (.const lam⁻¹)

theorem diff_angle (x v) : HasDifZ angle x v (-yaw * dtau v) :=
  (diff_t x v).const_smul (-yaw)

variable [AxK.Theory]

theorem Hot.spatial (h : Hot (srad x)) (σ) :
    ksp (disk σ x) = half x • (turn x *ᵥ sdir x) := by
  rw [disk, ksp_ktx, Capsule.aim]
  change half x • (rayUnit (undo x)).val = _
  rw [← tray (hot_undo h).unit.ne_zero]
  change half x • sdir (rot (angle x) x) = _
  rw [← Rigid.φ_yaw, Rigid.sdir_φ, Rigid.ortho_yaw, turn]

variable [ArcTheory] [ElemTheory]

theorem Hot.diff_space (h : Hot (srad x)) (σ v) :
    HasDifZ (fun y => ksp (disk σ y)) x v (turn x *ᵥ step x v) := by
  have a := (h.diff_half v).smul ((diff_yaw (diff_angle x v)).mulVecZ (h.diff_dir v))
  refine (a.congr_value ?_).congr
    (mem_of_superset (disc_mem_nhdsZ 0) (fun _ hy => ((h.stay hy).spatial σ).symm))
  rw [Matrix.smul_mulVec, step, Matrix.mulVec_add, Matrix.mulVec_smul,
    Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, turn]

theorem Hot.act (h : Hot (srad x)) (σ v) :
    HasDifZ (disk σ) x v (ktx (dtau v) (turn x *ᵥ step x v)) := by
  apply hasDifZ_pi_iff.mpr
  intro i
  cases i using Fin.cases with
  | zero =>
    simpa only [sub_zero, disk_t, ktx_zero] using (diff_t x v).sub (.const (branch σ))
  | succ i =>
    rw [ktx_succ]; exact (h.diff_space σ v).apply i

variable [KmanTheory] [Spins]

theorem Hot.jump (h : Hot (srad x)) (σ v) :
    Jac (disk σ) x *ᵥ v = ktx (dtau v) (turn x *ᵥ step x v) := by
  rw [Metro.jac_act ⟨_, (disk_palm σ).hol h⟩]
  exact (h.act σ v).difZ

theorem Hot.radial (h : Hot (srad x)) (σ) :
    ∃ a : K, Jac (disk σ) x *ᵥ dr x = a • ktx 0 (ksp (disk σ x)) := by
  have r : half x ≠ 0 :=
    (half_pos ((Pulse.rho_pos h.sector).mpr h.pos)).ne'
  refine ⟨(factor x)⁻¹ / half x, ?_⟩
  have d : dtau (dr x) = 0 := zero_div _
  rw [h.jump, step, d, dn_radial h, mul_zero, zero_smul, add_zero, smul_zero,
      add_zero, AxK.Theory.dr_dot_self h.pos, mul_one, h.spatial, Matrix.mulVec_smul,
      ← ktx_smul, mul_zero, smul_smul, div_mul_cancel₀ _ r]

end

/-!
## The capsule backdrop

Reflecting proof (ADS G end). Computing the blank metric.
-/

section

open Cal
variable {x : KV 4}

theorem split_dot (v w : KV 4) :
    v ⬝ᵥ w = v 0 * w 0 + ksp v ⬝ᵥ ksp w :=
  Fin.sum_univ_succ _

theorem dr_dot (v : KV 4) :
    dr x ⬝ᵥ v = sdir x ⬝ᵥ ksp v := by
  rw [split_dot, dr, ktx_zero, ksp_ktx, zero_mul, zero_add, sdir]

theorem vec {n} (u v : KV n) : Matrix.vecMulVec u u *ᵥ v = (u ⬝ᵥ v) • u := by
  rw [Matrix.vecMulVec_mulVec]
  funext i
  exact mul_comm _ _

theorem dtime (d : Drum K) (v) : d.dtime ⬝ᵥ v = d.rate * v 0 := by
  simp [Drum.dtime, dotProduct, Fin.sum_univ_four]

theorem dang (d : Drum K) (v) :
    d.dangle x *ᵥ v = (d.spin * v 0) • (rotGen *ᵥ sdir x) + dn x v := by
  let Q : Sq 3 K := 1 - Matrix.vecMulVec (sdir x) (sdir x)
  have a (i : Fin 3) : ksp (d.dangle x i) = (srad x)⁻¹ • (Q i) := by
    funext j
    change d.dangle x i j.succ = _ * Q i j
    rw [Drum.dangle, Drum.dangleAlg]
    dsimp only [Matrix.of_apply]
    rw [Fin.cons_succ, div_eq_inv_mul]
  have b : Q *ᵥ ksp v = ksp v - (dr x ⬝ᵥ v) • sdir x := by
    rw [dr_dot]
    unfold Q
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, vec]
  rw [dn, ← b]
  funext i
  change (d.dangle x i) ⬝ᵥ v = _
  rw [split_dot, a, smul_dotProduct, Pi.add_apply]
  change (d.turn *ᵥ sdir x) i * _ + _ = _
  congr 1
  rw [Drum.turn, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Pi.smul_apply, smul_eq_mul, mul_right_comm]

theorem skew (u : KV 3) : u ⬝ᵥ rotGen *ᵥ u = 0 := by
  simp [Matrix.mulVec, dotProduct, rotGen, Fin.sum_univ_three, mul_comm]

theorem Hot.dot (h : Hot (srad x)) : sdir x ⬝ᵥ sdir x = 1 := by
  rw [tray h.unit.ne_zero]
  exact (rayUnit x).property

theorem Hot.transpose (h : Hot (srad x)) (d : Drum K) (v) :
    sdir x ⬝ᵥ d.dangle x *ᵥ v = 0 := by
  rw [dang, dn, dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_sub,
      dotProduct_smul, h.dot, skew, dr_dot]
  simp

theorem blank (x) (d : Drum K) (v w) :
    v ⬝ᵥ d.blank x *ᵥ w = (dr x ⬝ᵥ w) * (dr x ⬝ᵥ v) - d.rate * w 0 * (d.rate * v 0) +
      K.sin (srad x)^2 * ((d.dangle x *ᵥ v) ⬝ᵥ d.dangle x *ᵥ w) := by
  dsimp only [Drum.blank, Drum.reference]
  rw [Matrix.add_mulVec, Matrix.sub_mulVec, vec, vec, dotProduct_add, dotProduct_sub,
      dotProduct_smul, dotProduct_smul, dotProduct_comm v, dotProduct_comm v, dtime, dtime,
      Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, dotProduct_smul, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, Drum.dangle]
  rfl

theorem tilt (d0 : K) (ω u : KV 3) (v : KV 4) :
    Collar.tilt d0 ω u *ᵥ v =
      ktx ((1+d0) * v 0) (ksp v - v 0 • Collar.spin ω u) := by
  have a (a : K) (b : KV 3) :
      Collar.put a b ⬝ᵥ v = a * v 0 + b ⬝ᵥ ksp v := by
    rw [split_dot, Collar.put_zero]
    change _ + Collar.tail _ ⬝ᵥ _ = _
    rw [Collar.tail_put]
  funext i
  change (Collar.tilt _ _ _ i) ⬝ᵥ v = _
  rw [Collar.tilt]
  cases i using Fin.cases with
  | zero =>
    rw [Collar.block_zero, a, zero_dotProduct, add_zero, ktx_zero]
  | succ i =>
    have e : (1 : Sq 3 K) i ⬝ᵥ ksp v = ksp v i :=
      congrFun (Matrix.one_mulVec (ksp v)) i
    rw [Collar.block_succ, a, e, ktx_succ, Pi.neg_apply, neg_mul, mul_comm, Pi.sub_apply,
        add_comm, sub_eq_add_neg, Pi.smul_apply, smul_eq_mul]

theorem background (y v w : KV 4) :
    v ⬝ᵥ Collar.g y *ᵥ w = -(w 0 * v 0) +
      ((1 + kZ y) • ksp v) ⬝ᵥ (1 + kZ y) • ksp w := by
  have a : ksp (Collar.g y *ᵥ w) = (1 + kZ y)^2 • ksp w := by
    funext i
    change (_ *ᵥ _) i.succ = _
    rw [Collar.g, Matrix.mulVec_diagonal, ite_eq_right (Fin.succ_ne_zero _), kZ, add_sub_cancel]
    rfl
  rw [split_dot, a, Collar.g, Matrix.mulVec_diagonal, ite_eq_left rfl]
  rw [smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_smul, ← pow_two,
      neg_one_mul, mul_neg, mul_comm (v 0)]

variable [Loom] [Dress] [DressBasic]

theorem speed_spin (u : KV 3) :
    Collar.spin Dress.speed.Ω u = Dress.speed.Ω 2 • (rotGen *ᵥ u) := by
  apply vecExt3 <;>
    simp [Collar.spin, Matrix.mulVec, dotProduct, rotGen, Fin.sum_univ_three,
      DressBasic.timing.axial 0 (by decide), DressBasic.timing.axial 1 (by decide)]

variable [Capsule]

def readout (x v : KV 4) :=
  ((factor x)⁻¹ * (dr x ⬝ᵥ v)) • sdir x + half x • (drum.dangle x *ᵥ v)

omit [DressBasic] in
theorem Hot.reado (h : Hot (srad x)) (v) : factor x • readout x v =
    (dr x ⬝ᵥ v) • sdir x + K.sin (srad x) • (drum.dangle x *ᵥ v) := by
  rw [readout, smul_add, smul_smul, smul_smul, mul_inv_cancel_left₀ h.factor_ne,
      Pulse.sin_eq h.sector, factor, half]
  rw [mul_comm (1 + _), div_mul_eq_mul_div, mul_div_assoc]

omit [DressBasic] in
theorem turned (x v) :
    step x v - dtau v • Dress.speed.Ω 2 • half x • (rotGen *ᵥ sdir x) = readout x v := by
  rw [step, readout, dang]
  have : drum.spin * v 0 = -(Dress.speed.Ω 2 + yaw) * dtau v :=
    (div_mul_eq_mul_div _ _ _).trans (mul_div_assoc _ _ _)
  rw [this]
  module

def tiltMat (y : KV 4) := Collar.tilt Dress.speed.d0 Dress.speed.Ω (ksp y)

variable [AxK.Theory] [ArcTheory] [ElemTheory] [KmanTheory] [Spins]

theorem Hot.shift (h : Hot (srad x)) (σ v) :
    tiltMat (disk σ x) *ᵥ Jac (disk σ) x *ᵥ v =
      ktx (drum.rate * v 0) (turn x *ᵥ readout x v) := by
  rw [tiltMat, tilt, speed_spin, h.jump, ktx_zero, ksp_ktx, h.spatial]
  congr 1
  · rw [dtau, ← mul_div_assoc, ← div_mul_eq_mul_div]; rfl
  · have e : turn x * rotGen = rotGen * turn x := (Rigid.yaw (angle x)).comm
    rw [← turned, Matrix.mulVec_sub]
    simp only [Matrix.mulVec_smul, Matrix.mulVec_mulVec, e]

theorem Hot.evaluate (h : Hot (srad x)) (σ v w) :
    v ⬝ᵥ wrap σ backdrop x *ᵥ w = v ⬝ᵥ drum.blank x *ᵥ w := by
  have b : backdrop (disk σ x) =
      (tiltMat (disk σ x))ᵀ * Collar.g (disk σ x) * tiltMat (disk σ x) := rfl
  have t : (turn x)ᵀ * turn x = 1 := (Rigid.yaw (angle x)).transpose_mul
  dsimp only [wrap]
  rw [blank, b]
  simp only [← Matrix.mulVec_mulVec]
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, h.shift, h.shift, background, ktx_zero, ktx_zero, ksp_ktx, ksp_ktx,
      ← Matrix.mulVec_smul, ← Matrix.mulVec_smul, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, t, Matrix.one_mulVec, h.scale]
  change _ + (factor x • _) ⬝ᵥ factor x • _ = _
  rw [h.reado, h.reado]
  have o : (drum.dangle x *ᵥ v) ⬝ᵥ sdir x = 0 := by
    rw [dotProduct_comm, h.transpose]
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    h.transpose, o, h.dot, smul_eq_mul]
  ring

theorem Hot.blank (h : Hot (srad x)) (σ) :
    wrap σ backdrop x = drum.blank x := by
  apply Matrix.ext_of_mulVec_single
  intro j
  funext i
  simpa using h.evaluate σ (Pi.single i 1) (Pi.single j 1)

theorem shape (σ) (x) (hx : x ∈ rim) : Shape σ x :=
  let h := rim_iff.mp hx
  ⟨h.back _, h.chi _, h.scale _, h.aim _, (disk_palm _).hol h,
   (exact_ksp (h.hot _).rad).price, (disk_palm _).jac h, h.jac _, h.radial _, h.blank _⟩

end

/-!
## Capsule corridors

Yard and patio correspondence.
-/

section

open Cal
variable {x y : KV 4} {p : ℝ} {σ : Bool}

theorem flip {a b : K} (h : High p (a - b)) : High p (b - a) := by
  simpa only [neg_sub] using h.neg

theorem yard_heat [Loom] [Capsule] (h : x ∈ yard) : Hot (srad x) :=
  (flip h.2).mono (by price [])

theorem patio_heat (h : x ∈ patio σ) : Hot (chi x) :=
  h.2.mono (by price [])

theorem patio_moat [Beacon] (σ) : patio σ ⊆ moat :=
  fun _ h => .inr (h.2.mono (by price []))

theorem patio_wide [AxK.Theory] (h : x ∈ patio σ) : disc (c 174) x ⊆ patio σ := by
  intro y hy
  have g : High (c 174) (y 0 + branch σ - (x 0 + branch σ)) := by
    rw [add_sub_add_right_eq_sub]; exact (mem_disc.mp hy).apply _
  exact ⟨by simpa only [sub_add_sub_cancel] using g.add h.1,
    by simpa only [sub_add_sub_cancel] using (chi_disc hy).add h.2⟩

theorem z_stay [AxK.Theory] (hx : High p (z x)) (hy : y ∈ disc p x) : High p (z y) := by
  simpa only [z, sub_add_sub_cancel] using hx.add (flip (srad_disc hy))

variable [Loom] [Capsule]

theorem wide [AxK.Theory] (h : x ∈ yard) : disc (c 174) x ⊆ yard := by
  intro y hy
  have a : High (c 174) (y 0 - x 0) := (mem_disc.mp hy).apply 0
  exact ⟨by simpa only [sub_add_sub_cancel] using a.add h.1, z_stay h.2 hy⟩

variable [Spins]

theorem yard_iff : x ∈ yard ↔ High (c 174) (t x - K.pi / 2) ∧ High (c 174) (z x) := by
  have e : x 0 - lam * (K.pi / 2) = lam * (t x - K.pi / 2) := by
    rw [mul_sub, t, mul_div_cancel₀ _ lu.ne_zero]
  rw [yard, Set.mem_ofPred, e]
  exact and_congr (by zprice [lu]) Iff.rfl

theorem in_patio (h : x ∈ yard) (σ) : disk σ x ∈ patio σ := by
  rw [patio, Set.mem_ofPred, disk_t, sub_add_cancel, (yard_heat h).chi]
  exact ⟨(yard_iff.mp h).1, flip h.2⟩

variable [AxK.Theory]

theorem in_yard (h : x ∈ patio σ) :
    enter σ x ∈ yard ∧ disk σ (enter σ x) = x := by
  refine ⟨?_, (patio_heat h).enter _⟩
  rw [yard_iff, z, enter_rad, enter_pan, pan_t]
  exact ⟨h.1, flip h.2⟩

omit [Capsule] [Spins] [AxK.Theory] in
theorem tier_nonneg [Dress] {ξ} (hp : DialTier p ξ) : 0 ≤ p := by price [hp.lo]

omit [Spins] [AxK.Theory] in
theorem plain [Dress] {A B : Type} [Reps A B] [Prices A] [Arcs A]
    {f : KV 4 → A}
    (a : LiftsOn f yard)
    (b : ∀ {x}, Hot (srad x) → Hol f (disc 0 x))
    (c : ∀ {x}, x ∈ yard → Price 0 (f x)) :
    Satin (fun _ => f) where
  lifts _ := a
  hol _ _ hp _ hx := (b (yard_heat hx)).mono (fun _ h => disc_anti (tier_nonneg hp) h.2)
  price _ _ hx := c hx
  twist _ _ _ _ _ := rfl
  arc _ _ _ := .const _

variable [KmanTheory] [ArcTheory] [ElemTheory]

theorem matching (σ) (h : x ∈ yard) : Match σ x :=
  let hx := yard_heat h
  ⟨h, in_patio h σ, hx.back _, hx.chi _, hx.scale _, hx.aim _, hx.jac _⟩

variable [Dress]

theorem satin_disk (σ) : Satin (fun _ => disk σ) := by
  have a := disk_palm σ
  refine plain (a.lifts.mono (fun _ => yard_heat)) a.hol fun {x} hx =>
    price_pair ?_ (exact_ksp ((yard_heat hx).hot σ).rad).price
  rw [disk_t]
  have hp : Price 0 (t x) := by
    have e : 0 ≤ (c 174 : ℝ) := by price []
    zprice [(yard_iff.mp hx).1.mono e]
  exact hp.sub (by cases σ <;> simp only [branch, Bool.cond_false, Bool.cond_true] <;> zprice [])

variable [TransferTheory] [FilterTheory]

theorem satin_jac (σ) : Satin (fun _ => Jac (disk σ)) :=
  let a := disk_palm σ
  plain (a.jac_lift.mono (fun _ => yard_heat))
    (fun h => Metro.jac_hol (a.hol h)) (fun h => a.jac (yard_heat h))

theorem satin_inv (σ) : Satin (fun _ x => Jac (enter σ) (disk σ x)) :=
  let a := disk_palm σ
  let b := enter_palm σ
  plain ((b.jac_lift.comp a.lifts (fun _ h => Hot.hot h σ)).mono (fun _ => yard_heat))
    (fun h => (Metro.jac_hol (b.hol (h.hot σ))).comp (a.hol h) (a.maps h le_rfl))
    (fun h => b.jac ((yard_heat h).hot σ))

end

/-!
## Capsule badge

Badge geometry.
-/

section

variable {x y : KV 4} {p : ℝ}

abbrev low : ℝ := 1 + 3 * a₁ / 5

omit [Block] in
theorem low_nn : 0 ≤ low := by unfold low; price []

theorem pitch : ExactPrice Pulse.pitchExp Pulse.pitch := .mon _

variable [Loom] [Capsule]

theorem aim_maps [Spins] [AxK.Theory] [ArcTheory] [KmanTheory]
    (hx : Hot (srad x)) (hp : 0 ≤ p) :
    Set.MapsTo aim (disc p x) (kBall p (aim x)) := by
  intro y hy
  have a : Hol (fun z => (aim z).val) (disc 0 x) :=
    fun _ h m => (aim_reg.hol _ hx h m).ksph_val
  have b (z) : Price 0 (aim z).val := by
    apply price_krad_iff.mp
    rw [KSph.krad_val]; exact .one
  have := a.high_sub_disc (fun z _ => b z) (disc_anti hp hy) mem_disc_self (mem_disc.mp hy)
  rw [zero_add, sub_zero] at this
  exact this

variable [Lens]

def top (q : K) (n : KS2) := Lens.cut n + Pulse.pitch * q

theorem aim_top (x) : top (offset x) (aim x) = t x := by
  rw [top, offset, mul_div_cancel₀ _ pitch.ne_zero, add_sub_cancel]

variable [Spins]

section
variable [AxK.Theory]

theorem mark_good {q} (hq : Price 0 q) (n) : AtMark q n := by
  have b : mark q n = pan (top q n) (K.pi/2) n := rfl
  have c : z (mark q n) = 0 := by rw [b, z, pan_rad _ _ (half_pos K.pi_pos).le, sub_self]
  have d : aim (mark q n) = n := by rw [b, pan_aim _ _ (half_pos K.pi_pos)]
  have e : offset (mark q n) = q := by
    rw [offset, d, b, pan_t, top, add_sub_cancel_left, mul_div_cancel_left₀ _ pitch.ne_zero]
  exact ⟨⟨e.symm ▸ hq, by rw [c]; exact .zero⟩, c, e, d⟩

theorem mark_eq (he : z x = 0) : mark (offset x) (aim x) = x := by
  change pan (top _ _) _ _ = _
  rw [sub_eq_zero.mp he, aim_top, pan_self]

end

variable [Dress] [Beacon] [Shade] [Spoke]
attribute [local price_def] Pulse.pitchExp low

omit [Capsule] [Spins] in
theorem top_close {q} (hq : Price 0 q) (n) : Price (s 570) (top q n - K.pi/2) := by
  rw [top, add_sub_right_comm]
  exact (Spoke.cut_price _).add ((pitch.price.mul hq).mono (by price []))

theorem badge_yard (h : x ∈ badge) : x ∈ yard := by
  rw [yard_iff, ← aim_top]
  exact ⟨(top_close h.1 _).high (by price []), h.2.mono (by price [])⟩

variable [AxK.Theory]

omit [Spins] in
theorem mark_lift : Lifts (Function.uncurry mark) :=
  lifts_pan.comp (f := fun a : K × KS2 => (top a.1 a.2, K.pi / 2, a.2))
    (.pair (.add (Spoke.cut_width.liftsOn.comp LiftsOn.id.snd (fun _ _ => trivial))
      (.mul (.const _) LiftsOn.id.fst)) (.pair (.const _) LiftsOn.id.snd))
    (fun _ _ => trivial)

variable [ArcTheory] [KmanTheory]

theorem offset_reg : RegularZ low offset yard := by
  unfold offset
  simp only [div_eq_mul_inv]
  constructor
  · exact .mul (.sub lifts_t (Spoke.cut_width.liftsOn.comp
        (aim_reg.liftsOn.mono (fun _ ⟨_, hx, hy⟩ => (yard_heat hx).stay (disc_anti low_nn hy)))
        (fun _ _ => trivial))) (.const _)
  · intro x hx
    have h := yard_heat hx
    exact .mul (.sub hol_t ((Spoke.cut_width.hol _ trivial).comp
        ((aim_reg.hol _ h).mono (disc_anti low_nn)) (aim_maps h low_nn))) (.const _)

theorem badge_wide (h : x ∈ badge) : disc (s 860) x ⊆ badge := by
  intro y hy
  have t0 : Price 0 (t x - K.pi/2) := (yard_iff.mp (badge_yard h)).1.price.mono (by price [])
  have b : ∀ z ∈ disc low x, Price (0 - Pulse.pitchExp) (offset z) := by
    intro z hz
    have u : Price 0 (t z - K.pi/2) := by
      simpa only [sub_add_sub_cancel] using ((t_disc hz).price.mono low_nn).add t0
    rw [offset, div_eq_mul_inv, sub_eq_add_neg (0:ℝ)]
    refine .mul ?_ pitch.inv.price
    simpa only [sub_sub_sub_cancel_right] using u.sub ((Spoke.cut_price (aim z)).mono (by price []))
  have d := (offset_reg.hol _ (badge_yard h)).high_sub_disc b (disc_anti (by price []) hy)
    mem_disc_self (mem_disc.mp hy)
  exact ⟨by simpa only [sub_add_cancel] using (d.price.mono (by price [])).add h.1, z_stay h.2 hy⟩

theorem mark_arc [ElemTheory] (lo : low ≤ p) (hi : p ≤ 1 + a₁) (q : K) (hq : Price 0 q) (n : KS2) :
    let D := kBall 0 q ×ˢ kBall p n
    let f := Function.uncurry mark
    Hol f D ∧ Set.MapsTo f D (hoops p (f (q, n))) := by
  intro D f
  have pn : 0 ≤ p := low_nn.trans lo
  have a : ∀ y ∈ D, Price 0 y.1 := fun y hy => by
    simpa only [sub_add_cancel] using (mem_disc.mp hy.1).price.add hq
  have b : ∀ y ∈ D, top y.1 y.2 ∈ disc p (top q n) := by
    intro y hy
    have h := ((top_close (a y hy) y.2).sub (top_close hq n)).high
      (by price [hi] : p < (s 570 : ℝ))
    rwa [sub_sub_sub_cancel_right] at h
  refine ⟨(hol_pan (top q n)).comp (f := fun y : K × KS2 => (top y.1 y.2, K.pi/2, y.2))
    (.pair (.add ((Spoke.cut_width.hol n trivial).comp Hol.id.snd
        (fun _ hy => kBall_anti lo hy.2)) (.mul (.const _) Hol.id.fst))
      (.pair (.const _) Hol.id.snd))
    (fun y hy => disc_anti pn (b y hy)), ?_⟩
  rintro ⟨q', n'⟩ h
  have m := (mark_good hq n).badge
  have m' := (mark_good (a (q', n') h) n').badge
  have hx := yard_heat (badge_yard m)
  refine ⟨m', ?_⟩
  change mark q' n' ∈ disc p (mark q n)
  rw [← hx.back true, ← (yard_heat (badge_yard m')).back true]
  refine (enter_palm true).maps (hx.hot true) pn (show disk true (mark q' n') ∈ disc p _ from ?_)
  have d (q n) : disk true (mark q n) = ktx (top q n) n.val := by
    have hw : Pulse.rho (K.pi/2) = 2 := Pulse.rho_wall
    change disk true (pan (top q n) (K.pi/2) n) = _
    rw [disk, pan_rad _ _ (half_pos K.pi_pos).le, pan_aim _ _ (half_pos K.pi_pos), pan_t,
        branch, Bool.cond_true, sub_zero, hw, div_self two_ne_zero, one_smul]
  rw [d, d, mem_disc, ← ktx_sub]
  exact (mem_disc.mp (b (q', n') h)).ktx h.2

end

/-!
## Across to the badge

Connecting leg pulse coordinates to the badge.
-/

section

variable [Loom] [Dress] [Beacon] [Lens] [Shade] [DressBasic] [Spoke]

variable {ξ : Dial} {p : ℝ}

def face (ξ : Dial) (σ : Bool) := (Shade.front ξ).face (way σ)

omit [DressBasic] in
theorem prog (hξ : Vol ξ) (hp : DialTier p ξ) : (stage p ξ).OK :=
  ((Spoke.tablet hξ).payload hp).choose_spec.ready

omit [DressBasic] in
theorem glyph_ok (hξ : Vol ξ) (hp : DialTier p ξ) :
    Pulse.GlyphOK (Shade.plan p) Lens.tri Beacon.pilot.width :=
  (prog hξ hp).good

omit [DressBasic] in
theorem cool (hξ : Vol ξ) (hp : DialTier p ξ) (σ) :
    Channel.Cool (Shade.plan p) (way σ) (c 160) (face ξ σ) :=
  (prog hξ hp).cool _

theorem face_wall (hξ : Vol ξ) (σ θ n) :
    face ξ σ θ (K.pi/2) n = Lens.cut n - branch σ := by
  have a := prog hξ (DialTier.top ξ)
  cases σ
  · rw [← (Spoke.tablet hξ).cut .minus]; exact a.minus θ n
  rw [← (Spoke.tablet hξ).cut .plus, branch, Bool.cond_true, sub_zero]
  exact a.plus θ n

omit [Loom] [Dress] [Beacon] [Lens] [Shade] [DressBasic] [Spoke] in
theorem track {r : K} (h : r ∈ disc (c 160) (K.pi/2)) :
    r ∈ Pulse.track (c 160) :=
  ⟨_, ⟨Pulse.wallAngle_pos.le, le_rfl⟩, h⟩

theorem face_near (hξ : Vol ξ) (σ θ n) {r}
    (h : r ∈ disc (c 160) (K.pi/2)) :
    Price (s 570) (face ξ σ θ r n - (way σ).val * r) :=
  (prog hξ (DialTier.top ξ)).price _ _ _ _ (track h)

theorem face_price (hξ : Vol ξ) (σ θ n) {r} (h : r ∈ disc (c 160) (K.pi/2)) :
    Price 0 (face ξ σ θ r n) := by
  have a := (face_near hξ σ θ n h).mono (by price [] : 0 ≤ (s 570 : ℝ))
  have b : Price 0 r :=
    (Hot.unit ((mem_disc.mp h).mono (by price []))).price
  have c : Price 0 (way σ).val := by cases σ; exact Price.one.neg; exact .one
  simpa only [sub_add_cancel] using a.add ((c.mul b).mono (by simp))

variable [Channel.Theory]

omit [DressBasic] in
theorem edge {r} (hξ : Vol ξ) (hp : DialTier p ξ)
    (h : r ∈ disc (c 160) (K.pi/2)) :
    Channel.Edge (Shade.plan p) r :=
  (glyph_ok hξ hp).wide.edge_of_price
    ((flip (mem_disc.mp h)).price.mono (by price []))

theorem neutral_face (hξ : Vol ξ) (σ θ φ n) {r}
    (h : r ∈ disc (c 160) (K.pi/2)) :
    face ξ σ θ r n = face ξ σ φ r n :=
  (cool hξ (DialTier.top ξ) σ).neutral _ (track h)
    (edge hξ (DialTier.top ξ) h).not_middle θ φ n

omit [DressBasic] in
theorem face_hol (hξ : Vol ξ) (hp : DialTier p ξ) (σ θ n) :
    Hol (Function.uncurry (face ξ σ θ)) (disc (c 160) (K.pi/2) ×ˢ kBall p n) := by
  have a : Channel.Wide (Shade.plan p) (c 160) := (glyph_ok hξ hp).wide.mono (by price [])
  have b := (Channel.edge_wall (Shade.plan p)).not_middle
  have d := (cool hξ hp σ).hol_end a.broad.toReady _ Channel.wall_halo b n
  rw [(Spoke.tablet hξ).tier hp] at d
  exact d.comp (f := fun y => (θ, y)) (.pair (.const _) .id) (fun _ h =>
    ⟨trivial, Channel.disc_sub_window (a.broad.low_radius Channel.wall_halo b) h.1, h.2⟩)

attribute [local price_def] Pulse.pitchExp

omit [Channel.Theory] in
theorem face_center (hξ : Vol ξ) (σ θ n) {r}
    (h : High (c 174) (r - K.pi/2)) :
    High (c 174) (face ξ σ θ r n + branch σ - K.pi/2) := by
  have a := (face_near hξ σ θ n (h.mono (by price []))).high
    (by price [] : (c 174 : ℝ) < s 570)
  cases σ
  · change High _ (face ξ false θ r n - -1 * r) at a
    rw [show face ξ false θ r n + branch false - K.pi/2 =
      (face ξ false θ r n - -1 * r) - (r - K.pi/2) by rw [branch, Bool.cond_false]; ring]
    exact a.sub h
  · change High _ (face ξ true θ r n - 1 * r) at a
    rw [one_mul] at a
    rw [branch, Bool.cond_true, add_zero]
    simpa only [sub_add_sub_cancel] using a.add h

theorem face_swing [ArcTheory] (hξ : Vol ξ) (σ θ n) {r}
    (h : High (s 860) (r - K.pi/2)) :
    Price (s 859) ((Lens.cut n - branch σ - face ξ σ θ r n) / Pulse.pitch) := by
  have a : Hol (fun r => face ξ σ θ r n) (disc (c 160) (K.pi/2)) :=
    (face_hol hξ (DialTier.top ξ) σ θ n).comp (f := fun r => (r, n))
      (.pair .id (.const _)) (fun _ hy => ⟨hy, mem_kBall⟩)
  rw [← face_wall hξ σ θ, div_eq_mul_inv]
  exact ((a.high_sub_disc (fun _ => face_price hξ σ θ n) mem_disc_self
    (h.mono (by price [])) (flip h)).price.mul pitch.inv.price).mono (by price [])

omit [Channel.Theory] in
theorem on_rim (hξ : Vol ξ) {σ θ x} (hx : (θ, x) ∈ rect σ true ξ)
    (hr : High (c 174) (chi x - K.pi/2)) :
    x ∈ patio σ := by
  have a := face_center hξ σ θ (rayUnit x) hr
  have b := (pitch.price.mul hx.2).high
    (by price [] : (c 174 : ℝ) < Pulse.pitchExp + 0)
  change High _ (Pulse.pitch * ((x 0 - face ξ σ θ (chi x) (rayUnit x)) / Pulse.pitch)) at b
  rw [mul_div_cancel₀ _ pitch.ne_zero] at b
  refine ⟨?_, hr⟩
  simpa only [← add_sub_assoc, ← add_assoc, sub_add_cancel] using b.add a

variable [Capsule]

omit [Dress] [Beacon] [DressBasic] [Spoke] [Channel.Theory] in
theorem diff {x} (h : x ∈ yard) (σ θ) :
    off σ true ξ θ (disk σ x) - offset x =
      (Lens.cut (aim x) - branch σ - face ξ σ θ (srad x) (aim x)) / Pulse.pitch := by
  rw [off, Bool.cond_true, disk_t, (yard_heat h).chi, (yard_heat h).aim, offset, ← sub_div, face]
  congr 1
  abel

omit [Channel.Theory] in
theorem off_wall (hξ : Vol ξ) (σ θ) {x} (h : x ∈ yard) (he : z x = 0) :
    off σ true ξ θ (disk σ x) = offset x := by
  rw [← sub_eq_zero, diff h, ← sub_eq_zero.mp he, face_wall hξ, sub_self, zero_div]

variable [Spins] [ArcTheory]

theorem hits (hξ : Vol ξ) (σ θ) {x} (hx : x ∈ badge) :
    (θ, disk σ x) ∈ rect σ true ξ ∧
    Price (s 859) (off σ true ξ θ (disk σ x) - offset x) := by
  have h := badge_yard hx
  have a := flip hx.2
  have b := face_swing hξ σ θ (aim x) a
  rw [← diff h] at b
  refine ⟨⟨?_, ?_⟩, b⟩
  · dsimp only
    rw [(yard_heat h).chi]
    exact Pulse.lane_wallBall (glyph_ok hξ (DialTier.top ξ)).w0 (a.mono (by price []))
  · simpa only [sub_add_cancel] using (b.mono (by price [])).add hx.1

variable [AxK.Theory]

theorem on_badge (hξ : Vol ξ) {σ θ x} (hx : (θ, x) ∈ rect σ true ξ)
    (hr : High (s 860) (chi x - K.pi / 2)) : enter σ x ∈ badge := by
  obtain ⟨h, e⟩ := in_yard (on_rim hξ hx (hr.mono (by price [])))
  rw [← enter_rad σ] at hr
  have b := face_swing hξ σ θ (aim (enter σ x)) hr
  rw [← diff h, e] at b
  exact ⟨by simpa only [sub_sub_cancel] using hx.2.sub (b.mono (by price [])), flip hr⟩

theorem theory [ElemTheory] [KmanTheory] [TransferTheory] [FilterTheory] :
    Capsule.Theory where
  yard_wide := wide
  patio_wide := patio_wide
  patio_moat := patio_moat
  disk σ := matching σ
  enter := in_yard
  disk_satin := satin_disk
  jac_satin := satin_jac
  inv_satin := satin_inv
  enter_regular σ := (enter_palm σ).regular.mono (fun _ => patio_heat)
  aim_regular := aim_reg.mono (fun _ => yard_heat)
  offset_regular := offset_reg
  badge_yard _ := badge_yard
  badge_wide := badge_wide
  mark := mark_good
  mark_eq _ := mark_eq
  mark_lifts := mark_lift.restrict _
  mark_arc := mark_arc
  on_rim := on_rim
  hits := hits
  off_wall := off_wall
  on_badge := on_badge

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.G.Launch.Capsule.Case.theory

end

/-!
## Into the badge

Transporting widths toward the badge.
-/

section

variable [Loom]

theorem Hot.far {w r} (h : Hot r) (hr : r ∈ Pulse.lane w) (P) : r ∈ Pulse.far P := by
  have b := Pulse.exact_burn.price.high (by price [] : 0 < (s 800 : ℝ) - s 430)
  exact ⟨.inl (by zprice +sign [h.pos, h.unit, b]), hr.2⟩

variable [Shade]

theorem pack_off (σ ξ θ x) :
    pack σ true ξ (off σ true ξ θ x) θ (chi x) (rayUnit x) = x := by
  dsimp only [pack, off, Bool.cond_true]
  rw [mul_div_cancel₀ _ pitch.ne_zero, add_sub_cancel]
  exact Pulse.pt_at _

variable [Dress] [Beacon] [Lens] [Spoke] [DressBasic] [Channel.Theory]
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  {σ : Bool} {f : Cell A} {ξ : Dial}

theorem neutral (hf : Strung σ true f) (hξ : Vol ξ) {θ x}
    (hx : (θ, x) ∈ rect σ true ξ)
    (hr : High (c 174) (chi x - K.pi / 2))
    (φ) : (φ, x) ∈ rect σ true ξ ∧ f ξ φ x = f ξ θ x := by
  have ht := hr.mono (by price [] : (c 160 : ℝ) ≤ c 174)
  have h : Hot (chi x) := ht.mono (by price [])
  have b : off σ true ξ θ x = off σ true ξ φ x := by
    change (_ - face ξ σ θ _ _) / _ = _
    rw [neutral_face hξ σ θ φ _ ht]
    rfl
  have hp := DialTier.top ξ
  refine ⟨⟨hx.1, ?_⟩, ?_⟩
  · dsimp only; rw [← b]; exact hx.2
  · have a := ((hf.glyph ξ hξ _ hp).color _ hx.2).neutral _ (h.far hx.1 _)
      (edge hξ hp ht).not_middle φ θ (rayUnit x)
    dsimp only [stow] at a
    rwa [pack_off, b, pack_off] at a

variable [ArcTheory] [Pulse.GlyphTheory] {p : ℝ}

omit [DressBasic] in
theorem edge_hol (hf : Strung σ true f) (hξ : Vol ξ) (hp : DialTier p ξ)
    (θ) (q) (hq : Price 0 q) (n) :
    Hol (fun y => stow σ true ξ (f ξ) y.1 θ y.2.1 y.2.2)
      (disc 0 q ×ˢ disc (c 180) (K.pi/2) ×ˢ kBall p n) := by
  have g := hf.glyph ξ hξ _ hp
  have ok := glyph_ok hξ hp
  apply hol_prod
  · intro q' h'
    have b : Price 0 q' := by simpa only [sub_add_cancel] using (mem_disc.mp h').price.add hq
    refine hol_prod (fun r hr => ?_) (fun n' _ => g.wall_hol ok q' b θ n')
    have h : Hot r := (mem_disc.mp hr).mono (by price [])
    have a := (g.color q' b).angle r (h.far (Pulse.lane_wallBall ok.w0 hr) _)
      (edge hξ hp (disc_anti (by price []) hr)).not_middle θ n
    rwa [(Spoke.tablet hξ).tier hp] at a
  · intro y hy
    exact g.qhol q hq θ y.1 (Pulse.lane_wallBall ok.w0 hy.1) y.2

variable [Capsule] [Spins] [AxK.Theory] [KmanTheory]

theorem hoop (hf : Strung σ true f) (hξ : Vol ξ) (hp : DialTier p ξ)
    (θ) {x} (hx : x ∈ badge) :
    Hol (fun y => f ξ θ (disk σ y)) (hoops p x) := by
  intro y a m
  have h := yard_heat (badge_yard hx)
  have H := tier_nonneg hp
  have maps : Set.MapsTo y delta (disc 0 x) := fun _ hb =>
    disc_anti H (m hb).2
  have aimA := aim_reg.hol _ h a maps
  have rA := AxK.Theory.hol_srad h.unit.low a maps
  have ma : ∀ b ∈ delta, aim (y b) ∈ kBall p (aim x) :=
    fun _ hb => aim_maps h H (m hb).2
  have mr : ∀ b ∈ delta, srad (y b) ∈ disc (c 180) (K.pi/2) :=
    fun _ hb => (flip (m hb).1.2).mono (by price [])
  let q := fun b => off σ true ξ θ (disk σ (y b))
  have qA : Arc q := by
    have fA := face_hol hξ hp σ θ (aim x) (rA.pair aimA)
      (fun _ hb => ⟨disc_anti (by price []) (mr _ hb), ma _ hb⟩)
    refine ((((hol_t a maps).sub (.const (branch σ))).sub fA).mul (.const Pulse.pitch⁻¹)).congr ?_
    intro b hb
    have g := h.stay (maps hb)
    dsimp only [q]
    rw [off, Bool.cond_true, disk_t, g.chi, g.aim, div_eq_mul_inv]
    rfl
  have qp : ∀ b ∈ delta, Price 0 (q b) :=
    fun _ hb => (hits hξ σ θ (m hb).1).1.2
  refine (edge_hol hf hξ hp θ _ (qp _ zero_mem_delta) (aim x) (qA.pair (rA.pair aimA))
    (fun _ hb => ⟨qA.high_sub qp hb zero_mem_delta, mr _ hb, ma _ hb⟩)).congr ?_
  intro b hb
  have g := h.stay (maps hb)
  dsimp only [stow, q]
  rw [← g.chi σ, ← g.aim σ, pack_off]

end

/-!
## Rim cutoff

Cutoff for extending from the through-yard.
-/

section

variable {r y : K}

def needle (r : K) : K := mon (-(c 175 : ℝ)) * (r - K.pi/2)

def band (r : K) := K.smoothTransition (1 - needle r ^ 2)

def snug (r : K) := K.pi/2 + band r * (r - K.pi/2)

theorem band_price (r) : Price 0 (band r) := Price.smoothTransition _

theorem needle_bound (h : band r ≠ 0) : Price 0 (needle r) :=
  Price.one.of_abs_le (by
    rw [abs_one]
    by_contra! hh
    have := one_lt_pow₀ hh (show (2:ℕ) ≠ 0 by decide)
    rw [sq_abs] at this
    exact h (K.smoothTransition.zero_of_nonpos (sub_nonpos.mpr this.le)))

theorem snug_hot (r) : High (c 174) (snug r - K.pi/2) := by
  rw [snug, add_sub_cancel_left]
  by_cases h : band r = 0
  · rw [h, zero_mul]; exact .zero
  have := needle_bound h
  have d : Price (c 175) (r - K.pi/2) := by
    unfold needle at this; zprice [this]
  exact ((band_price r).mul d).high (by price [])

theorem band_one (h : High (c 175) (r - K.pi/2)) : band r = 1 := by
  apply K.smoothTransition.one_of_small
  rw [sub_sub_cancel]
  unfold needle; zprice [h]

theorem snug_eq (h : High (c 175) (r - K.pi/2)) : snug r = r := by
  rw [snug, band_one h, one_mul, add_sub_cancel]

theorem snug_lane {w} (hw : 0 ≤ w) (h : r ∈ Pulse.lane w) : snug r ∈ Pulse.lane w := by
  have a : K.pi/2 ∈ Pulse.lane w := Pulse.lane_wall hw
  have b := Pulse.lane_ord hw
  have c : 0 ≤ band r := K.smoothTransition.nonneg _
  have d : band r ≤ 1 := K.smoothTransition.le_one _
  rcases le_total (K.pi/2) r with e | e
  · exact b.out a h ⟨le_add_of_nonneg_right (mul_nonneg c (sub_nonneg.mpr e)),
      (add_le_of_le_sub_left (mul_le_of_le_one_left (sub_nonneg.mpr e) d))⟩
  · exact b.out h a
      ⟨(sub_le_iff_le_add'.mp (by
          calc
            _ = 1 * (r - K.pi/2) := by rw [one_mul]
            _ ≤ _ := mul_le_mul_of_nonpos_right d (sub_nonpos.mpr e))),
        add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos c (sub_nonpos.mpr e))⟩

theorem band_lift : Lifts band :=
  .smoothTransition (.sub (.const _) ((LiftsOn.mul (.const _) (LiftsOn.id.sub (.const _))).pow 2))

theorem snug_lift : Lifts snug :=
  .add (.const _) (band_lift.mul (LiftsOn.id.sub (.const _)))

def pane (r : K) := Channel.window r (mon (c 180) + |Pulse.depth r|)

theorem needle_iff (h : y ∈ pane r) : Price 0 (needle y) ↔ Price 0 (needle r) := by
  obtain ⟨t, ht, rfl⟩ := h
  simp only [needle, Pulse.depth, Pulse.wallAngle, abs_sub_comm (K.pi/2), add_sub_right_comm r]
  have a : (c 175 : ℝ) < c 180 := by price []
  zprice [mem_delta.mp ht, a]

variable [ElemTheory]

theorem band_hol (r) : Hol band (pane r) := by
  intro f hf hm
  by_cases h : Price 0 (needle r)
  · have p : ∀ t ∈ delta, Price 0 (1 - needle (f t)^2) := by
      intro t ht; zprice [(needle_iff (hm ht)).mpr h]
    exact Arc.smoothTransition
      (.sub (.const _) ((Arc.mul (.const _) (hf.sub (.const _))).pow 2))
        (fun _ ht => (p _ ht).sub (p _ zero_mem_delta))
  refine (Arc.const 0).congr fun t ht => ?_
  symm; by_contra b; exact h ((needle_iff (hm ht)).mp (needle_bound b))

theorem snug_hol (r) : Hol snug (pane r) :=
  .add (.const _) ((band_hol r).mul (Hol.id.sub (.const _)))

end

/-!
## Extension dock

Extension map for capsule coefficients.
-/

section

variable [Loom] [Shade]

def dock (ξ : Dial) (σ : Bool) (q r : K) (n : KS2) : KV 4 :=
  pack σ true ξ q 0 (snug r) n

abbrev Pool : Set (K × K × KS2) := {a | Price 0 a.1}

def launchPad (σ : Bool) (n : KS2) : KV 4 :=
  ktx (K.pi/2 - branch σ) n.val

omit [Loom] [Shade] in
theorem hot_snug (r) : Hot (snug r) :=
  (snug_hot r).mono (by price [])

variable [Dress] [Beacon] [Lens] [Spoke] [DressBasic]
variable {ξ : Dial} {q : K}

theorem dock_lift (hξ : Vol ξ) (σ) :
    Lifts (fun a : K × K × KS2 => dock ξ σ a.1 a.2.1 a.2.2) := by
  have a : Lifts (fun a : K × K × KS2 => snug a.2.1) :=
    snug_lift.comp (f := fun y : K × K × KS2 => y.2.1) LiftsOn.id.snd.fst (fun _ _ => trivial)
  have b : Lifts (fun a : K × K × KS2 => face ξ σ 0 (snug a.2.1) a.2.2) :=
    (cool hξ (DialTier.top ξ) σ).lifts.comp (f := fun y : K × K × KS2 => (0, snug y.2.1, y.2.2))
      (.pair (.const _) (.pair a LiftsOn.id.snd.snd))
      (fun _ _ => track ((snug_hot _).mono (by price [])))
  exact Pulse.lifts_pt.comp
    (f := fun y : K × K × KS2 => (face ξ σ 0 (snug y.2.1) y.2.2 + Pulse.pitch * y.1, snug y.2.1, y.2.2))
    (.pair (b.add (.mul (.const _) LiftsOn.id.fst)) (.pair a LiftsOn.id.snd.snd))
    (fun _ _ => ⟨trivial, (hot_snug _).sector, trivial⟩)

theorem dock_patio (hξ : Vol ξ) (σ) (hq : Price 0 q) (r n) :
    dock ξ σ q r n ∈ patio σ := by
  constructor
  · change High _ (face ξ σ 0 _ n + Pulse.pitch * q + _ - _)
    rw [add_right_comm, add_sub_right_comm]
    exact (face_center hξ σ 0 n (snug_hot r)).add
      ((pitch.price.mul hq).high (by unfold Pulse.pitchExp; price []))
  · have b : chi (dock ξ σ q r n) = snug r :=
      Pulse.angleAt_pt _ n (hot_snug r).sector (hot_snug r).pos
    rw [b]; exact snug_hot r

theorem dock_pad (hξ : Vol ξ) (σ) (hq : Price 0 q) (r n) :
    dock ξ σ q r n ∈ disc (c 174) (launchPad σ n) := by
  have b := (dock_patio hξ σ hq r n).1
  rw [dock, pack, Bool.cond_true, ktx_zero] at b
  rw [dock, pack, Bool.cond_true, launchPad, mem_disc, ← ktx_sub]
  refine High.ktx ?_ ?_
  · rwa [sub_sub_eq_add_sub]
  · have v := Pulse.val_rho_sub (hot_snug r).sector Pulse.sector_wall
    rw [Pulse.rho_wall, Pulse.wallAngle] at v
    have w : High (c 174) (Pulse.rho (snug r) / 2 - 1) := by
      rw [← div_self two_ne_zero, ← sub_div]
      zprice [snug_hot r, v]
    have a := w.smul_price (show Price 0 n.val from price_krad_iff.mp (by
      rw [KSph.krad_val]; exact .one))
    rwa [sub_smul, one_smul, add_zero] at a

variable {p : ℝ}

theorem pad_patio [AxK.Theory] (hξ : Vol ξ) (σ n) :
    launchPad σ n ∈ patio σ :=
  patio_wide (dock_patio hξ σ (q := 0) .zero 0 n)
    (kBall_symm (dock_pad hξ σ (q := 0) .zero 0 n))

theorem dock_stay (hξ : Vol ξ) (hp : DialTier p ξ) (σ)
    (hq : Price 0 q) (r) {n n'} (hn : n' ∈ kBall p n) :
    dock ξ σ q r n' ∈ disc p (launchPad σ n) := by
  refine disc_subset ?_ (disc_anti (by price [hp.hi]) (dock_pad hξ σ hq r n'))
  rw [launchPad, launchPad, mem_disc, ← ktx_sub, sub_self]
  exact High.ktx .zero hn

theorem dock_arc {g} (hg : FullLine g)
    (σ q r n) (hr : r ∈ Pulse.lane Beacon.pilot.width) :
    Arc (fun t => dock (g t) σ q r n) := by
  have v : Vol (g 0) := hg.vol _ zero_mem_delta
  exact (Spoke.arc_face hg (way σ) 0
      (snug_lane (glyph_ok v (DialTier.top _)).w0 hr) n).add (.const (Pulse.pitch * q))
      |>.ktx (.const _)

variable [Channel.Theory]

theorem dock_twist {ξ' φ} (hξ : Vol ξ) (hξ' : Vol ξ') (hφ : Twist φ ξ ξ')
    (σ q r n) (hr : r ∈ Pulse.lane Beacon.pilot.width) :
    dock ξ' σ q r n = dock ξ σ q r n := by
  have e : face ξ' σ 0 (snug r) n = face ξ σ 0 (snug r) n :=
    (Spoke.twist_face hξ hξ' hφ _ _
      (snug_lane (glyph_ok hξ (DialTier.top ξ)).w0 hr) n).trans
      (neutral_face hξ σ _ _ n ((snug_hot r).mono (by price [])))
  unfold face at e
  rw [dock, dock, pack, pack, Bool.cond_true, Bool.cond_true, e]

variable [ArcTheory] [ElemTheory]

omit [DressBasic] in
theorem dock_hol (hξ : Vol ξ) (hp : DialTier p ξ) (σ r n) :
    Hol (fun a : K × K × KS2 => dock ξ σ a.1 a.2.1 a.2.2)
      (Set.univ ×ˢ pane r ×ˢ kBall p n) := by
  intro a h m
  have b := snug_hol r h.snd.fst (fun _ ht => (m ht).2.1)
  have c := face_hol hξ hp σ 0 n (b.pair h.snd.snd)
    (fun _ ht => ⟨(snug_hot _).mono (by price []), (m ht).2.2⟩)
  have e := Pulse.hol_pt ((c.add ((Arc.const Pulse.pitch).mul h.fst)).pair (b.pair h.snd.snd))
    (fun _ _ => ⟨trivial, (hot_snug _).sector, trivial⟩)
  exact e

end

/-!
## Capsule extension

From wide capsule coefficients to the pencil palette.
-/

section

variable [Loom] [Dress] [Beacon] [Lens] [Shade] [Capsule]
variable {A B : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A B]

def cargo (f : Dial → KV 4 → A) (σ : Bool) (ξ : Dial)
    (q r : K) (n : KS2) : A :=
  band r • f ξ (enter σ (dock ξ σ q r n))

variable [DressBasic] [Spoke] [Spins] [AxK.Theory]
variable {f : Dial → KV 4 → A} {ξ : Dial} {p : ℝ} {q : K}

theorem cargo_price (hf : Satin f) (σ) (hξ : Vol ξ) (hq : Price 0 q) (r n) :
    Price 0 (cargo f σ ξ q r n) :=
  ((band_price r).smul (hf.price hξ (in_yard (dock_patio hξ σ hq r n)).1)).mono (by simp)

variable [KmanTheory] [ArcTheory] [ElemTheory]

omit [AddCommGroup A] [Module K A] [Cart A] in
theorem sleeve_arc (hf : Satin f) (σ) (hξ : Vol ξ) (hp : DialTier p ξ) (n)
    {u : K → KV 4} (a : Arc u)
    (m : Set.MapsTo u delta (patio σ))
    (c : Set.MapsTo u delta (disc p (launchPad σ n))) :
    Arc (fun t => f ξ (enter σ (u t))) := by
  have h := pad_patio hξ σ n
  have g := patio_heat h
  have hn := tier_nonneg hp
  exact hf.hol hξ hp (in_yard h).1
    ((enter_palm σ).hol g a (fun _ ht => disc_anti hn (c ht)))
    (fun _ ht => ⟨(in_yard (m ht)).1, (enter_palm σ).maps g hn (c ht)⟩)

theorem cargo_arc (hf : Satin f) (σ) {g} (hg : FullLine g)
    (hq : Price 0 q) {r} (hr : r ∈ Pulse.lane Beacon.pilot.width) (n) :
    Arc (fun t => cargo f σ (g t) q r n) := by
  have d := dock_arc hg σ q r n hr
  have m := fun t h => dock_patio (hg.vol t h) σ hq r n
  refine (Arc.const (band r)).smul (arc_diag
      (fun t u => f (g t) (enter σ (dock (g u) σ q r n)))
      (fun t ht => ?_) (fun u hu => hf.arc hg (in_yard (m u hu)).1))
  exact sleeve_arc hf σ (hg.vol t ht) (DialTier.top _) n d m
    (fun u hu => dock_stay (hg.vol u hu) (DialTier.top _) σ hq r mem_kBall)

theorem cargo_hol [Channel.Theory] (hf : Satin f) (σ) (hξ : Vol ξ)
    (hp : DialTier p ξ) (r n) :
    Hol (fun a => cargo f σ ξ a.1 a.2.1 a.2.2)
      ({q | Price 0 q} ×ˢ pane r ×ˢ kBall p n) := by
  intro u a m
  have d := dock_hol hξ hp σ r n a (fun _ h => ⟨trivial, (m h).2⟩)
  exact (band_hol r a.snd.fst (fun _ h => (m h).2.1)).smul
    (sleeve_arc hf σ hξ hp n d (fun _ h => dock_patio hξ σ (m h).1 _ _)
      (fun _ h => dock_stay hξ hp σ (m h).1 _ (m h).2.2))

variable [AddCommGroup B] [Module ℝ B] [RepsCart A B]

theorem cargo_lift (hf : Satin f) (σ) (hξ : Vol ξ) :
    LiftsOn (fun a => cargo f σ ξ a.1 a.2.1 a.2.2) Pool :=
  (band_lift.comp LiftsOn.id.snd.fst (fun _ _ => trivial)).smul
    ((hf.lifts hξ).comp ((enter_palm σ).lifts.comp
        ((dock_lift hξ σ).restrict _) (fun _ h => patio_heat (dock_patio hξ σ h _ _)))
      (fun _ h => (in_yard (dock_patio hξ σ h _ _)).1))

variable [Channel.Theory] [Pulse.GlyphTheory]

theorem cargo_glyph (hf : Satin f) (σ) (hξ : Vol ξ) (hp : DialTier p ξ) :
    Pulse.Glyph (Shade.plan p) Lens.tri Beacon.pilot.width (way σ)
      (fun q _ => cargo f σ ξ q) := by
  have L := cargo_lift hf σ hξ
  have H := cargo_hol hf σ hξ hp
  have B := fun q (hq : Price 0 q) => cargo_price hf σ hξ hq
  have P (q : K) (hq : Price 0 q) :
      Pulse.Glyph (Shade.plan p) Lens.tri Beacon.pilot.width (way σ)
        (fun _ _ => cargo f σ ξ q) := by
    refine Pulse.Glyph.edge (glyph_ok hξ hp)
      (L.comp (f := fun y : K × KS2 => (q, y)) (.pair (.const _) .id) (fun _ _ => hq))
      (fun r _ => B q hq r)
      (fun r _ nh n => ?_)
      (fun r _ _ n => ?_)
    · by_cases h : band r = 0
      · rw [cargo, h, zero_smul]
      have a := needle_bound h
      have b : Price (c 175) (r - K.pi/2) := by unfold needle at a; zprice [a]
      exact (nh (edge hξ hp (b.high (by price [])))).elim
    · rw [(Spoke.tablet hξ).tier hp]
      exact (H r n).comp (f := fun y : K × KS2 => (q, y))
        (.pair (.const _) .id) (fun _ h => ⟨hq, h⟩)
  exact
    { bound := ⟨0, fun q hq _ r _ => B q hq r⟩
      lifts_coord := fun i =>
        (L.coord.apply i).comp
          (f := fun y : K × Phase × K × KS2 => (y.1, y.2.2))
          (.pair LiftsOn.id.fst LiftsOn.id.snd.snd) (fun _ h => h.1)
      qhol := fun q hq _ r _ n => (H r n).comp (f := fun y : K => (y, r, n))
        (.pair .id (.const _))
        (fun _ h => ⟨by
          simpa only [Set.mem_ofPred, sub_add_cancel] using (mem_disc.mp h).price.add hq,
          Channel.self_mem_window _ _, mem_kBall⟩)
      color := fun q hq => (P q hq).color q hq
      both := fun q hq => (P q hq).both q hq
      neutral := fun q hq => (P q hq).neutral q hq
      near_hol := fun q hq => (P q hq).near_hol q hq }

theorem extend (hf : Satin f) (σ : Bool) :
    ∃ g : Cell A, Strung σ true g ∧
      ∀ ξ, Vol ξ → ∀ θ x, (θ, x) ∈ rect σ true ξ →
        Price 0 (g ξ θ x) ∧
        (High (c 175) (chi x - K.pi / 2) → g ξ θ x = f ξ (enter σ x)) := by
  let g : Cell A := fun ξ θ x =>
    cargo f σ ξ (off σ true ξ θ x) (chi x) (rayUnit x)
  have e (ξ) (hξ : Vol ξ) (q θ r) (hr : r ∈ Pulse.lane Beacon.pilot.width) (n) :
      stow σ true ξ (g ξ) q θ r n = cargo f σ ξ q r n := by
    have a := Pulse.lane_afloat (glyph_ok hξ (DialTier.top _)).w0 hr
    let y := pack σ true ξ q θ r n
    have i : chi y = r := Pulse.angleAt_pt _ n a.sector a.pos
    have j : rayUnit y = n := Pulse.dirAt_pt _ n a.sector a.pos
    change cargo _ _ _ (off σ true ξ θ y) (chi y) (rayUnit y) = _
    rw [off, i, j, Bool.cond_true]
    unfold y
    rw [pack, ktx_zero, Bool.cond_true, add_sub_cancel_left, mul_div_cancel_left₀ _ pitch.ne_zero]
  refine ⟨g, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · refine ⟨0, fun ξ hξ q hq θ r hr n => ?_⟩
    rw [e ξ hξ q θ r hr]
    exact cargo_price hf σ hξ hq r n
  · intro ξ hξ p hp
    exact (cargo_glyph hf σ hξ hp).congr (glyph_ok hξ hp)
      (fun q _ θ r hr n => (e ξ hξ q θ r hr n).symm)
  · intro ξ hξ q hq θ r hr n
    exact (cargo_arc hf σ hξ hq hr n).congr (fun _ h => (e _ (hξ.vol _ h) q θ r hr n).symm)
  · intro φ ξ ξ' hξ hξ' hφ q hq θ r hr n
    rw [e ξ hξ q _ r hr, e ξ' hξ' q θ r hr, cargo, cargo, dock_twist hξ hξ' hφ σ q r n hr,
        hf.twist hξ hξ' hφ (in_yard (dock_patio hξ σ hq r n)).1]
  · intro ξ hξ θ x hx
    refine ⟨cargo_price hf σ hξ hx.2 _ _, fun h => ?_⟩
    have a := neutral_face hξ σ 0 θ (rayUnit x) (h.mono (by price []))
    have b := pack_off σ ξ θ x
    unfold face at a
    unfold g
    rw [cargo, band_one h, one_smul, dock, snug_eq h, pack, Bool.cond_true, a]
    rw [pack, Bool.cond_true] at b
    rw [b]

theorem pin : Pin where
  hoops := fun hf _ hξ _ hp => hoop hf hξ hp
  neutral := fun hf _ hξ => neutral hf hξ
  match_rim := extend

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.G.Launch.Capsule.Case.pin

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Capsule.Case
