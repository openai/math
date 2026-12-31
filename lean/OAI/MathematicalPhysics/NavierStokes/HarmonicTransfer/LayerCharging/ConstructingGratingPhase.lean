module

public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerCharging.ProtocolLaw
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerCharging.Bright.IntegratingPhaseError
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerCharging.Series
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Rate
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FldIntegral


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.LayerCharging
namespace Bright

open Analysis.AsymptoticField Set Filter Topology
open scoped FastPack

variable [Scale] [Params] [FarApart]

/-!
## Masks for the bright solver and construction of the charge protocol
-/

section

variable [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room]

theorem protocol_nonempty [Layout] [Choir] [Skyline] [ChargingGeometry.Selected] [SkylineLaw] :
    ∃ _ : Protocol, ProtocolLaw := by
  let : Protocol := ⟨Ready, fun b s => (pick (Skyline.thread b s)) ^ 2⟩
  have mask (b s) := SkylineLaw.thread_mask b s
  refine ⟨inferInstance, ⟨.rfl, ?_, ?_, ?_⟩⟩
  · intro b s x hx
    change ((pick (Skyline.thread b s)) ^ 2 : Plain) x = _
    rw [TrigonometricField.pow_apply, (mask b s).pickable.apply hx]
  · exact fun b s => ((mask b s).pickable.clear le_rfl).pow le_rfl 2
  · intro b s
    change ‖pick (Skyline.thread b s) ^ 2‖ ≤ _
    exact (norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) (mask b s).pick_le)

end

/-!
## Primitive on the reference-loop label

A variant of the listener (angular kernel), for ξ.
We normalize to value zero at ξ = 0.
-/

section

private def dropZ : PlainPt →L[𝓡] PlainPt :=
  (((ContinuousLinearMap.id 𝓡 𝓡).prodMap 0).prodMap (.id ..)).prodMap (.id ..)

private theorem dropZ_maps : plain.Maps plain dropZ :=
  .linear dropZ (fun _ hx => setZ_mem hx 0) (fun _ hv =>
    ⟨⟨⟨hv.1.1.1, mem_of_mem_nhds axisTile.cap_mem⟩, hv.1.2⟩, hv.2⟩)

@[no_expose] def atZero : Plain →L[𝓒] Plain := TrigonometricField.pull dropZ_maps

theorem atZero_apply (f) {x} (hx : x ∈ plain.dom) : atZero f x = f (setZ x 0) :=
  TrigonometricField.pull_apply _ _ hx

private theorem pd_atZero (v f) :
    TrigonometricField.pd v (atZero f) = atZero (TrigonometricField.pd (setZ v 0) f) :=
  TrigonometricField.pd_pull _ _ _ (dropZ v)
    (fun _ _ => by rw [dirDerivWithin_univ, ContinuousLinearMap.fderiv])

theorem dz_atZero (f) : TrigonometricField.dz (atZero f) = 0 := by
  rw [TrigonometricField.dz, pd_atZero, show setZ Frame.ez 0 =
    0 from rfl, TrigonometricField.pd_zero_dir, map_zero]

theorem dt_atZero (f) : TrigonometricField.dt (atZero f) =
    atZero (TrigonometricField.dt f) := pd_atZero _ _

theorem dq_atZero (f) : dqP (atZero f) = atZero (dqP f) := pd_atZero _ _

theorem atZero_star (f) : atZero (star f) = star (atZero f) := TrigonometricField.pull_star _ _

theorem atZero_per (f) : Per (atZero f) := periodic_of_mem ez_mem_iff fun x hx => by
  rw [atZero_apply _ ((ez_mem_iff _).mpr hx), atZero_apply _ hx, cycle]
  rfl

private def sawKernel : TrigonometricField.Convolution plain where
  hi := 1
  shift t := t • Frame.ez
  weight t := t
  mem _ _ hx := (zplus_eq _ _) ▸ setZ_mem hx _
  ni_shift := NearlyInternalOn.id.smul (.const _)
  ni_weight := NearlyInternalOn.id.ofReal
  le_on t ht := by
    rw [uIcc_of_le zero_le_one] at ht
    rw [norm_algebraMap']
    exact (norm_mono ht.1 ht.2).trans_eq norm_one

/-- Sawtooth convolution along ξ. -/
@[no_expose] def saw : Plain →L[𝓒] Plain := sawKernel.run

theorem pd_saw (v u) : TrigonometricField.pd v (saw u) =
    saw (TrigonometricField.pd v u) := sawKernel.pd_run v u

variable {x : PlainPt}

private theorem saw_apply (u) (hx : x ∈ plain.dom) :
    saw u x = intervalIntegral 0 1 (fun s => s • u (zplus x s)) := by
  simp_rw [zplus_eq]
  refine (sawKernel.run_apply u hx).trans (intervalIntegral_congr ?_)
  intro s _
  exact (Algebra.smul_def s (u (x + s • Frame.ez))).symm

theorem saw_per {u} (hu : Per u) : Per (saw u) :=
  periodic_of_mem ez_mem_iff fun x hx => by
    rw [saw_apply _ ((ez_mem_iff _).mpr hx), saw_apply _ hx]
    refine intervalIntegral_congr fun s _ => ?_
    rw [zplus_eq, add_right_comm, hu, zplus_eq]

private theorem slide (u : Plain) (hx : x ∈ plain.dom) :
    NearlyInternalOn (fun s => u (zplus x s)) (uIcc 0 1) :=
  (setZ_regular u hx).ni.comp ((NearlyInternalOn.const _).add .id) (fun _ _ => trivial)

theorem saw_star (u) : saw (star u) = star (saw u) :=
  sawKernel.run_star u (fun t _ => star_ofReal t)

theorem saw_dz {u} (hu : Per u) (hx : x ∈ plain.dom) :
    saw (TrigonometricField.dz u) x = u x - intervalIntegral 0 1 (fun s => u (setZ x s)) := by
  rw [saw_apply _ hx, intervalIntegral_parts NearlyInternalOn.id (.const 1) (slide u hx) (slide _ hx)
    (fun s _ => (hasDerivAt_id' s).hasDerivWithinAt)
    (fun s _ => (by
      simpa only [one_smul] using!
        (setZ_deriv u hx _).scomp s ((hasDerivAt_id' s).const_add (Frame.z x))
      : HasDerivAt _ _ s).hasDerivWithinAt)]
  simp only [zero_smul, one_smul, sub_zero, ← cycle, hu x]
  rw [← intervalIntegral_shift_period (setZ_regular u hx).ni (setZ_per hu) (Frame.z x)]

def zeta (f) := saw f - atZero (saw f)

theorem zeta_dz {u} (hu : Per u) : zeta (TrigonometricField.dz u) = u - atZero u := by
  apply TrigonometricField.ext
  intro x hx
  rw [zeta, TrigonometricField.sub_apply,
    TrigonometricField.sub_apply, atZero_apply _ hx, atZero_apply _ hx,
    saw_dz hu hx, saw_dz hu (setZ_mem hx 0)]
  exact sub_sub_sub_cancel_right _ _ _

/-- Potential of a closed pair (`T` dt + `Z` dξ). The ξ-mean obstruction
to exactness is automatically subtracted. -/
def potential (t : 𝓡) (T Z : Plain) : Plain :=
  atZero (clock.prim t T) + zeta Z

variable {t : 𝓡} {T Z : Plain}

theorem dt_potential (ht : t ∈ hours.dom) (hp : Per T)
    (hc : TrigonometricField.dt Z = TrigonometricField.dz T) :
    TrigonometricField.dt (potential t T Z) = T := by
  have e : TrigonometricField.dt (saw Z) = saw (TrigonometricField.dz T) := hc ▸ pd_saw _ _
  rw [potential, map_add, dt_atZero, show TrigonometricField.dt
    (clock.prim t T) = T from clock.pd_prim ht T,
    zeta, map_sub, dt_atZero, e, ← zeta, zeta_dz hp]
  exact add_sub_cancel ..

theorem dz_potential (t T) (hp : Per Z) (hx : x ∈ plain.dom) :
    TrigonometricField.dz (potential t T Z) x = Z x -
      intervalIntegral 0 1 (fun s => Z (setZ x s)) := by
  rw [potential, map_add, dz_atZero, zero_add, zeta, map_sub,
    dz_atZero, sub_zero, TrigonometricField.dz, pd_saw]
  exact saw_dz hp hx

theorem potential_mark (T Z) (hx : x ∈ plain.dom) (hz : Frame.z x = 0) :
    potential (Frame.t x) T Z x = 0 := by
  rw [potential, zeta, TrigonometricField.add_apply,
    TrigonometricField.sub_apply, atZero_apply _ hx, atZero_apply _ hx,
    show setZ x 0 = x from hz ▸ rfl, sub_self, add_zero,
    clock.prim_apply (s := Frame.t x) hx.1.1.1 T hx]
  exact intervalIntegral_same _ _

theorem potential_clear [MovingLoop] {r slow} (ht : t ∈ hours.dom)
    (hT : Clear slow r T) (hZ : Clear slow r Z)
    (hd : TrigonometricField.dt (potential t T Z) = T)
      (hz : TrigonometricField.dz (potential t T Z) = Z) :
    Clear slow r (potential t T Z) where
  time := TrigonometricField.Rate.of_pd zero_lt_one
    (fun x hx => tempo_one_le hx.1.1.1) (hd.symm ▸ hT.time)
  space := TrigonometricField.Rate.of_pd zero_lt_one
    (fun x _ => MovingLoop.one_le_g _) (hz.symm ▸ hZ.space)
  real := by
    simp only [potential, zeta, star_add, star_sub, ← atZero_star,
      ← clock.prim_star ht, hT.real, ← saw_star, hZ.real]
  period := by
    intro x
    simp only [potential, zeta, TrigonometricField.add_apply,
      TrigonometricField.sub_apply, atZero_per _ x, saw_per hZ.period x]
  q := by
    have u := hZ.q.map_const saw _ (pd_saw (0, 1))
    exact ((hT.q.map_const _ _ (fun f => clock.pd_prim_perp ht f (v := (0, 1)) rfl)).map_const
      atZero _ dq_atZero).add (u.sub (u.map_const atZero _ dq_atZero))

end

/-!
## Integrating for the phase
-/

open Skyline

variable [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room] [Layout] [ChargingGeometry.Selected]
    [Skyline] [SkylineLaw] [Choir]

-- Work in the fixed solver context to formulate properties of this phase.

open HarmonicTransfer.Seam (epoch)

def top (b : Block) (s : Strip) : Plain := pick (day b s)

def speed (b : Block) (s : Strip) : Plain := pick (lab b s)

def length (b : Block) (s : Strip) : Plain := TrigonometricField.const (dial b s).period

def zForm (b s) (k : Plain) := top b s * (metric * k - length b s)

def tForm (b s) (v k : Plain) := -(top b s * (v * k))

/-- Periodic part of the grating phase. -/
def phase (b s) (v k : Plain) :=
  Slot.t0 • speed b s + potential Seam.epoch (tForm b s v k) (zForm b s k)

omit [MovingLoop.Wind] [MovingLoop.Room] [ChargingGeometry.Selected] [SkylineLaw] in
theorem phase_disc (b s) {v k} (hv : Disc v) (hk : Disc k) :
    Disc (fun z => phase b s (v z) (k z)) := by
  have z : Disc (fun z => saw (zForm b s (k z))) :=
    ((Disc.const _).mul (((Disc.const _).mul hk).sub (.const _))).map
      (saw.restrictScalars 𝓡)
  have t : Disc (fun z => tForm b s (v z) (k z)) :=
    ((Disc.const _).mul (hv.mul hk)).neg
  exact (Disc.const _).add (((t.map ((clock.prim _).restrictScalars 𝓡)).map
    (atZero.restrictScalars 𝓡)).add (z.sub (z.map (atZero.restrictScalars 𝓡))))

omit [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room] [Choir] in
theorem top_apply (b s) {x} (hx : x ∈ plain.dom) : top b s x = day b s x.2 :=
  (SkylineLaw.day_mask b s).pickable.apply hx

omit [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room] [Choir] in
theorem speed_apply (b s) {x} (hx : x ∈ plain.dom) : speed b s x = lab b s x.2 :=
  (lab_pickable b s).apply hx

theorem compat (b s) (k v : Plain)
    (h : ∀ x ∈ plain.dom, day b s x.2 ≠ 0 → PiT k x + stride (v * k) x = 0) :
    TrigonometricField.dt (zForm b s k) = TrigonometricField.dz (tForm b s v k) := by
  rw [zForm, tForm, map_neg, TrigonometricField.pd_mul, TrigonometricField.pd_mul Frame.ez]
  simp only [top, length, dt_pick, dz_pick, zero_mul,
    zero_add, map_sub, TrigonometricField.pd_const, sub_zero]
  rw [← top, dt_metric_mul, ← metric_stride, ← mul_neg, ← mul_neg]
  apply TrigonometricField.ext
  intro x hx
  simp only [TrigonometricField.mul_apply, TrigonometricField.neg_apply, top_apply _ _ hx]
  by_cases hd : day b s x.2 = 0
  · simp [hd]
  · rw [eq_neg_of_add_eq_zero_left (h _ hx hd)]

variable [Choir.Law] [ChargingGeometry.Ray] [Mallet] {slow : Bool} {b : Block} {s : Strip} {c : 𝓡}
    {h : Co Plain} {z : Blank}
local notation "d" => dial b s
local notation "v" => h.vel z.ub
variable (hz : Blank.Result slow (dial b s).qRate b s c h z)
include hz

omit [Choir.Law] in
private theorem t_clear : Clear slow (d).qRate (tForm b s v z.k) :=
  (((SkylineLaw.day_mask b s).pickable.clear (d).one_le_qRate).mul
    ((vel_clear hz).mul hz.k_clear)).neg

omit [Choir.Law] in
private theorem z_clear : Clear slow (d).qRate (zForm b s z.k) :=
  ((SkylineLaw.day_mask b s).pickable.clear (d).one_le_qRate).mul
    (((Clear.metric (d).one_le_qRate).mul hz.k_clear).sub (Clear.const (d).one_le_qRate _))

local notation "F" => potential Seam.epoch (tForm b s v z.k) (zForm b s z.k)

omit [Choir.Law] in
private theorem dt_F : TrigonometricField.dt F = tForm b s v z.k :=
  dt_potential epoch_mem (t_clear hz).period (compat _ _ _ _
    (fun _ hx h => hz.k_continuity hx (.inl h)))

private theorem dz_F : TrigonometricField.dz F = zForm b s z.k := by
  apply TrigonometricField.ext
  intro x hx
  rw [dz_potential _ _ (z_clear hz).period hx, sub_eq_self]
  have g := (setZ_regular (metric * z.k) hx).ni.onSet (S := uIcc 0 1)
  rw [intervalIntegral_congr (g := fun u => day b s x.2 • ((metric * z.k : Plain) (setZ x u) -
      cOfReal (d).period)) ?_,
    intervalIntegral_smul (g.sub (.const (cOfReal (d).period))) _,
    intervalIntegral_sub g (.const _), intervalIntegral_const, sub_zero, one_smul]
  · by_cases hd : day b s x.2 = 0
    · rw [hd, zero_smul]
    rw [Choir.Law.period, ← hz.k_mass hx.1.1.1 hx.1.2 hx.2 (.inl hd)]
    apply smul_eq_zero_of_right
    apply sub_eq_zero.mpr
    apply intervalIntegral_congr
    intro u _
    dsimp only
    rw [TrigonometricField.mul_apply, metric_apply (setZ_mem hx u), Algebra.smul_def]
    rfl
  · intro u _
    dsimp only
    rw [zForm, TrigonometricField.mul_apply, top_apply b s
      (setZ_mem hx u), TrigonometricField.sub_apply, length,
      TrigonometricField.const_apply, Algebra.smul_def]

local notation "ψ" => phase b s v z.k

theorem phase_clear : Clear slow (d).qRate ψ :=
  (((lab_pickable b s).clear (d).one_le_qRate).smul _).add
    (potential_clear epoch_mem (t_clear hz) (z_clear hz) (dt_F hz) (dz_F hz))

omit [Choir.Law] in
theorem dt_phase : TrigonometricField.dt ψ = tForm b s v z.k := by
  simp only [phase, speed, map_add, ContinuousLinearMap.map_smul_of_tower, dt_pick,
    smul_zero, zero_add, dt_F hz]

theorem dz_phase : TrigonometricField.dz ψ = zForm b s z.k := by
  simp only [phase, speed, map_add, ContinuousLinearMap.map_smul_of_tower, dz_pick,
    smul_zero, zero_add, dz_F hz]

omit hz [MovingLoop.Wind] [MovingLoop.Room] [Choir.Law] [ChargingGeometry.Ray] [Mallet] in
theorem phase_mark {x} (hx : x ∈ plain.dom) (ht : Frame.t x = Seam.epoch) (hz : Frame.z x = 0) :
    ψ x = cOfReal (lab b s x.2 * Slot.t0) := by
  rw [phase, TrigonometricField.add_apply, TrigonometricField.smul_apply, speed_apply b s hx,
    ← ht, potential_mark _ _ hx hz, add_zero, Algebra.smul_def, mul_comm, map_mul]

end HarmonicTransfer.LayerCharging.Bright

namespace HarmonicTransfer.LayerCharging
open Analysis.AsymptoticField

theorem protocolStep : WStep (MovingLoop.Room MovingLoop.Wind Choir SkylineLaw FarApart)
    (Protocol : ProtocolLaw) := by
  filter_upwards
  intros
  exact Bright.protocol_nonempty

end HarmonicTransfer.LayerCharging

end

end OAI.MathematicalPhysics.NavierStokes
