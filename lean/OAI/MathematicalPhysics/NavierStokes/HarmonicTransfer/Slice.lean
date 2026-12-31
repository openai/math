module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Rate
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerCharging.Edge
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerCharging.Stride
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SkylineLaw
public import OAI.Analysis.AsymptoticField.Tropical.NormRules
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Horizontal and vertical slices

Crop a Plain field horizontally at fixed passive parameters. Lift fixed
vertical masks and speeds as Plain fields. A few product rules.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

public noncomputable section
namespace HarmonicTransfer
open Analysis.AsymptoticField
open scoped FastPack
namespace LayerCharging

/-! ## Density variables -/

section
variable [Scale] [Params] [FarApart]
variable [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room]
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Frame X] {a : Tile X} [Screen a]

theorem dt_metric_mul (f : TrigonometricField a) :
    TrigonometricField.dt (metric * f) = metric * PiT f := by
  rw [PiT_apply, mul_add]
  have d := TrigonometricField.pd_mul Frame.et metric f
  change TrigonometricField.dt _ = TrigonometricField.dt metric * f + _ at d
  rw [d, dt_metric, mul_comm strain, mul_assoc, add_comm]

theorem metric_stride (f : TrigonometricField a) : metric * stride f = TrigonometricField.dz f := by
  rw [stride_apply, ← mul_assoc, metric_invG, one_mul]

end

/-! ## Horizontal restriction -/

section
variable [Scale] [Params] [FarApart]

/-- Fixed passive parameters. -/
structure Fiber where
  y : 𝓡
  q : 𝓡
  hy : y ∈ yBand.dom
  hq : q ∈ qBand.dom

namespace Fiber
variable (m : Fiber) {p : SkinPt}

abbrev atP (p : SkinPt) := ((p, m.y), m.q)
theorem mem (hp : p ∈ skin.dom) : m.atP p ∈ plain.dom := ⟨⟨hp, m.hy⟩, m.hq⟩

abbrev here {x} (hx : x ∈ plain.dom) : Fiber := ⟨_, _, hx.1.2, hx.2⟩

/-- Restriction at fixed passive parameters. -/
def crop : Plain →L[𝓒] Skin := (TrigonometricField.slice m.y).comp (TrigonometricField.slice m.q)

theorem crop_apply (f) (hp : p ∈ skin.dom) : m.crop f p = f (m.atP p) :=
  (TrigonometricField.slice_apply _ m.hy hp).trans (TrigonometricField.slice_apply _ m.hq ⟨hp, m.hy⟩)

theorem norm_crop (f) : ‖m.crop f‖ ≤ ‖f‖ :=
  (TrigonometricField.norm_slice_le ..).trans (TrigonometricField.norm_slice_le ..)

theorem crop_mul (f g) : m.crop (f * g) = m.crop f * m.crop g := by rfl
theorem crop_one : m.crop 1 = 1 := by rfl
theorem crop_star (f) : m.crop (star f) = star (m.crop f) := by rfl

theorem crop_castSkin (f) : m.crop (castSkin f) = f :=
  TrigonometricField.ext fun _ hp => (m.crop_apply _ hp).trans (castSkin_apply _ (m.mem hp))

theorem pd_crop (f) (v) : TrigonometricField.pd v (m.crop f) =
    m.crop (TrigonometricField.pd ((v, 0), 0) f) := by
  unfold crop
  rw [ContinuousLinearMap.comp_apply, TrigonometricField.pd_slice, TrigonometricField.pd_slice]
  rfl

theorem crop_dt (f) : m.crop (TrigonometricField.dt f) =
    TrigonometricField.dt (m.crop f) := (m.pd_crop ..).symm
theorem crop_dz (f) : m.crop (TrigonometricField.dz f) =
    TrigonometricField.dz (m.crop f) := (m.pd_crop ..).symm

theorem crop_since (f) : m.crop (since f) = since (m.crop f) := by
  ext p hp
  rw [m.crop_apply _ hp, since_apply _ (m.mem hp), since_apply _ hp]
  refine intervalIntegral_congr fun t ht => ?_
  have ts := hours.ordConnected.uIcc_subset join_mem hp.1 ht
  rw [m.crop_apply _ (Screen.setT_mem hp ts), Frame.setT_prod, Frame.setT_prod]

theorem period {f : Plain} (hf : Function.Periodic f Frame.ez) :
    Function.Periodic (m.crop f) Frame.ez := by
  refine periodic_of_mem ez_mem_iff (fun p hp => ?_)
  rw [m.crop_apply _ ((ez_mem_iff _).mpr hp), m.crop_apply _ hp, ← hf (m.atP p)]
  exact congrArg f (Prod.ext (Prod.ext rfl (add_zero _).symm) (add_zero _).symm)

variable [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room]

theorem crop_metric : m.crop metric = metric :=
  (congrArg (m.crop ·) fromSkin_metric.symm).trans (m.crop_castSkin _)
theorem crop_invG : m.crop invG = invG :=
  (congrArg (m.crop ·) fromSkin_invG.symm).trans (m.crop_castSkin _)
theorem crop_strain : m.crop strain = strain :=
  (congrArg (m.crop ·) fromSkin_strain.symm).trans (m.crop_castSkin _)

theorem crop_stride (f) : m.crop (stride f) = stride (m.crop f) := by
  rw [stride_apply, stride_apply, crop_mul, crop_invG, crop_dz]

theorem crop_pi (f) : m.crop (PiT f) = PiT (m.crop f) := by
  rw [PiT_apply, PiT_apply, map_add, crop_dt, crop_mul, crop_strain]

end Fiber

variable [MovingLoop] {slow : Bool} {f : Plain}

theorem Silk.crop (hf : Silk slow f) (m : Fiber) : Silk slow (m.crop f) :=
  (hf.slice m.hq).slice m.hy

theorem Clean.crop (hf : Clean slow f) (m : Fiber) : Clean slow (m.crop f) where
  toSilk := hf.toSilk.crop m
  real := by rw [← m.crop_star, hf.real]

end

open Set Filter Topology

/-! ## Plain cap -/

section
variable [Scale] [MovingLoop] {x : PlainPt} {r : ℝ} {slow : Bool}

theorem test_eq_horizCap (slow) (p) : ChargingGeometry.test slow p = horizCap slow p := by
  have h : (tempo slow p.1)⁻¹ = if slow then 1 else ‖1 - p.1‖ := by
    cases slow <;> simp [tempo]
  rw [horizCap, h]
  rfl

theorem zero_mem_plainCap (hr : 1 ≤ r) : 0 ∈ plainCap slow r x := by
  have t : 0 ≤ tempo slow (Frame.t x) := by unfold tempo; split <;> positivity
  exact ⟨⟨⟨norm_zero.trans_le (inv_nonneg_of_nonneg t),
    norm_zero.trans_le (inv_nonneg_of_nonneg (norm_nonneg _))⟩, yBand.tile.zero_mem_cap⟩,
    norm_zero.trans_le (inv_nonneg_of_nonneg (zero_le_one.trans hr))⟩

theorem plainCap_q_map (hr : 1 ≤ r) :
    PositiveOrderJetBound (plainCap slow r x) Prod.snd x {v | ‖v‖ ≤ 1} :=
  positiveOrderJetBound_snd (norm_zero.trans_le zero_le_one)
    (fun _ h => le_trans h.2 (inv_le_one_of_one_le₀ hr))

end

section
variable [Scale]
variable [Params] [FarApart] [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room]

theorem Clear.inverse_rel {f} {slow : Bool} {r : ℝ} (hf : Clear slow r f)
    (hr : 1 ≤ r) (u : IsUnit f)
    (hj : ∀ x ∈ plain.dom, JetBound (plainCap slow r x) f x ‖f x‖) :
    Clear slow r (Ring.inverse f) := by
  refine clear_of_jet (A := ‖Ring.inverse f‖) hr ?_ ?_ ?_
  · refine TrigonometricField.ext fun x _ => ?_
    rw [TrigonometricField.star_apply, TrigonometricField.inverse_apply u,
      star_inv₀, ← TrigonometricField.star_apply, hf.real]
  · intro x
    rw [TrigonometricField.inverse_apply u, TrigonometricField.inverse_apply u, hf.period]
  · intro x hx
    apply JetBound.mono _ ((Ring.inverse f).norm_apply_le x)
    rw [TrigonometricField.inverse_apply u, norm_inv]
    exact ((hj x hx).inv (TrigonometricField.ne_zero_apply u _) le_rfl).congr
      (Eventually.of_forall (TrigonometricField.inverse_apply u))

end

/-! ## Vertical lifts -/

variable [Scale] [Params]

/-- Unit-rate, regular input on the transverse interval. -/
structure Pickable (f : 𝓡 → 𝓡) : Prop where
  reg : RegularOn f qBand.dom
  jet : ∃ A, ∀ q ∈ qBand.dom, JetBound {v | ‖v‖ ≤ 1} f q A

variable [FarApart]

/-- The corresponding Plain field. -/
def pick (f : 𝓡 → 𝓡) : Plain :=
  TrigonometricField.snd (TrigonometricField.build qBand.tile (fun q => f q))

variable {x : PlainPt} {f : 𝓡 → 𝓡}

omit [Params] [FarApart] in
private theorem fits (hf : Pickable f) : qBand.tile.Fits (fun q => f q) := by
  obtain ⟨A, hA⟩ := hf.jet
  exact ⟨hf.reg.ofReal, A, fun _ h => ((hA _ h).mono_set fun _ hv =>
    le_trans hv (qBand.radius_le.trans qBand.margin_lt.le)).ofReal⟩

theorem Pickable.apply (hf : Pickable f) (hx : x ∈ plain.dom) : pick f x = f x.2 :=
  (TrigonometricField.snd_apply _ hx).trans (TrigonometricField.build_apply (fits hf) hx.2)

theorem dq_real (u : Plain) (hx : x ∈ plain.dom)
    (hu : ∀ q ∈ qBand.dom, u (x.1, q) = f q) {d} (hd : HasDerivAt f d x.2) :
    dqP u x = d :=
  (u.along ((hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id' _)) hx).unique
    ((cOfReal_hasDerivAt hd).congr_of_eventuallyEq
      ((qBand.isOpen_dom.eventually_mem hx.2).mono hu))

theorem Pickable.dq (hf : Pickable f) (hx : x ∈ plain.dom) :
    dqP (pick f) x = deriv f x.2 :=
  dq_real _ hx (fun _ h => hf.apply ⟨hx.1, h⟩)
    (hf.reg.regAt (qBand.isOpen_dom.mem_nhds hx.2)).diff.hasDerivAt

theorem dt_pick (f) : TrigonometricField.dt (pick f) = 0 := TrigonometricField.pd_snd_eq_zero _ rfl

theorem dz_pick (f) : TrigonometricField.dz (pick f) = 0 := TrigonometricField.pd_snd_eq_zero _ rfl

variable [MovingLoop] {slow : Bool} {r : ℝ}

theorem stride_pick (f) : stride (pick f) = 0 := by
  rw [stride_apply, dz_pick, mul_zero]

theorem Pickable.clear [MovingLoop.Wind] [MovingLoop.Room] (hf : Pickable f) (hr : 1 ≤ r) :
    Clear slow r (pick f) := by
  obtain ⟨A, hA⟩ := hf.jet
  obtain ⟨ft, cl⟩ := build_plain (slow := slow)
    (hf.reg.comp RegularOn.id.snd (fun _ h => h.2))
    (fun x _ => congrArg f (add_zero _))
    (fun _ h => (hA _ h.2).comp (plainCap_q_map le_rfl)) le_rfl (by trop [])
  have e : pick f = TrigonometricField.build plain (fun x => f x.2) :=
    TrigonometricField.ext fun _ h => (hf.apply h).trans (TrigonometricField.build_apply ft h).symm
  rw [e]
  exact cl.mono le_rfl hr

end LayerCharging
open LayerCharging
variable [Scale]

theorem SkyMask.pickable {f} (hf : SkyMask f) : Pickable f :=
  ⟨hf.reg.mono (Set.subset_univ _), 1, fun q _ => (hf.cjet q).mono (hf.norm_le q)⟩

theorem SkyMask.pick_le [Params] [FarApart] {f} (hf : SkyMask f) : ‖pick f‖ ≤ 1 :=
  TrigonometricField.norm_le fun x hx => by
    rw [hf.pickable.apply hx, norm_algebraMap']
    exact hf.norm_le x.2

theorem LayerCharging.lab_pickable [Params] [Layout]
    [ChargingGeometry.Selected] [Skyline] [SkylineLaw] (b i) :
    Pickable (lab b i) :=
  ⟨(SkylineLaw.lab_regular b i).mono (Set.subset_univ _), _, fun _ h =>
    (SkylineLaw.lab_cjet b i h).mono (SkylineLaw.lab_norm_le b i h)⟩

end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
