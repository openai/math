module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Motion
public import OAI.MathematicalPhysics.NewtonianGravity.Three.CF.Drive
public import OAI.MathematicalPhysics.NewtonianGravity.Three.CE.TickSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Lab.Physical
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Rates
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Workshop
import OAI.MathematicalPhysics.NewtonianGravity.Three.KnobTac
import OAI.MathematicalPhysics.NewtonianGravity.Analytic
import OAI.MathematicalPhysics.NewtonianGravity.Three.Prediction
import OAI.MathematicalPhysics.NewtonianGravity.Three.Cal.Facts
import OAI.MathematicalPhysics.NewtonianGravity.Three.SettingNC
import OAI.MathematicalPhysics.NewtonianGravity.NC.Elementary
import OAI.MathematicalPhysics.NewtonianGravity.Three.ProgramNC
import OAI.MathematicalPhysics.NewtonianGravity.NC.LateCore

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CF
open Filter Mask NC Two Final Cal

variable {D : Dim} {A : CB.Alphabet D.d} {E : CB.Engine A} {k : Knobs}

open scoped FastCore
open CE

/-! ## Inputs, frames and reference data -/

/-- Passage port: in normalized coordinates, placed at the given isolated
frame (usually packet), read out by the lab crossing.

No prediction of physical placement (maps into physical space) is needed
for prediction of tick error dynamics. -/
def port (k : Knobs) {l : Lab E} (p : Lab.Physical D l)
    (n : ℕ) (b : NBScale D) (m : Arr D.d) (x : D.NPhase) : D.State :=
  p.emb n (push b.idx (m * CE.unit _ (l.s n) (k.h n)) (l.g n) (args b x))

abbrev Call (D : Dim) := Tick.Row D × Mask.State

/-- Separation conditions for construction of the calibration model. -/
structure Regime (D : Dim) (k : Knobs) : Prop where
  strong : k.Strong
  rho : k.ρ * ((D.maxMoment : ℝ) + 1.5) < 0.000001 * k.A

theorem eventually_regime (D : Dim) : ∀ᶠ k in hierarchy, Regime D k := by
  have : ∀ᶠ k in hierarchy, k.ρ * ((D.maxMoment : ℝ) + 1.5) < 0.000001 * k.A := by knobs
  exact (Knobs.eventually_strong.and this).mono fun _ h => ⟨h.1, h.2⟩

/-- Installed lab, program and nominal paths, before specializing settings
or calls. -/
structure Rig (E : CB.Engine A) (k : Knobs) where
  setup : Setup D
  lab : Lab E
  phys : Lab.Physical D lab
  installed : phys.Good setup k D.maxMoment
  ctrl : Tick.Row D → Controller (Cmd D.d)
  output : Output (Setting.ctx setup k) k Cmd.blank Cmd.hatch ctrl
  ticks : Tick.Row D → Tick.Data E
  family : Tick.Family lab k setup (Tick.machine k ctrl) ticks
  regime : Regime D k

namespace Rig

variable (I : Rig E k)

abbrev C := Setting.ctx I.setup k
abbrev l := I.C.l
abbrev code := Tick.machine k I.ctrl
abbrev calls := Mask.calls I.l I.code

def nb (i : Tick.Row D) : NBScale D :=
  I.setup.nb I.lab.j k i.1 i.2

def frame (i : Tick.Row D) := port k I.phys i.1 (I.nb i)

def start (x : Call D) := I.frame x.1 ((I.ticks x.1).start x.2)
def arrival (x : Call D) := I.frame x.1 ((I.ticks x.1).arrival x.2)

abbrev book (i : Tick.Row D) := (I.ticks i).book
abbrev trail (x : Call D) := (I.ticks x.1).trail x.2

def prim (i : Tick.Row D) :=
  Tick.gauge (I.lab.track true i.1) (k.h i.1)

def units (i : Tick.Row D) :=
  CE.unit D.d (I.lab.s i.1) (k.h i.1)

def realized (i : Tick.Row D) (t : Lab.Tag E) :=
  I.phys.realize true t i.1

/-! ### Calibration references -/

def scale : Scale I.l where
  X i := k.X i.1
  tends := k.tendsto_X.comp (Setting.tendsto_ctx ..)
  pos _ := k.X_pos _

/-- Aperture scale. -/
def rad (i : Tick.Row D) : ℝ :=
  k.h i.1 * I.lab.τ i.1

/-- `S_h / s_c`, the action in triple units. -/
def action (i : Tick.Row D) (a : Alpha) : ℝ :=
  (I.prim i).scale ((I.nb i).raw a)

/-- Calibration reference for duration, in triple units. -/
def omega (i : Tick.Row D) : ℝ :=
  (I.book i).cmp.time (I.nb i).center (I.prim i)

/-- Reference amplitude of the extreme, from the designated slot. -/
def moment (m : ℕ) (i : Tick.Row D) : ℂ :=
  let z := (I.book i).longRead
  (I.realized i (Lab.special E)).h m ((I.nb i).center, z.1) *
    Harmonic.phase m z.2.2

def width (b : NBScale D) : Alpha →L[ℝ] Alpha :=
  ContinuousLinearMap.prodMap (b.ell • 1) (b.ellμ • 1)

/-- Translation response to normalized deviations. -/
def V (i : Tick.Row D) : Alpha →L[ℝ] D.Z :=
  (pairsPC _).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((k.h i.1)⁻¹ • (I.book i).cmp.response.V.comp (width (I.nb i)))

/-- Its spin-column entry. -/
def t (i : Tick.Row D) : ℝ :=
  (k.h i.1)⁻¹ * (I.nb i).ell

end Rig

/-!
## Calibration model of a physical lab

These proofs place our explicit reference measurements in the framework
of the algebra of calibrated Hamiltonians.

For example, the normalization on α offsets uses two slightly different
widths. The angular-momentum column of the reset response gives a prescribed
translation direction, while the mass columns cost `L^tiny`. With a slightly
smaller mass width we absorb that cost: all columns of `V` are bounded
on the scale of the prescribed translation. We retain quantitative rank.
-/

open Topology Asymptotics Rates

section Aux

variable {ι F : Type} [Norm F] {l : Filter ι} {f : ι → F} {x y : ι → ℝ}

theorem big_of_bound (h : ∀ᶠ i in l, ‖f i‖ ≤ x i) : f =O[l] x :=
  .of_bound' <| h.mono fun _ h => h.trans (le_abs_self _)

theorem big_of_le (h : ∀ᶠ i in l, 0 ≤ x i ∧ x i ≤ y i) : x =O[l] y :=
  big_of_bound <| h.mono fun _ h => (Real.norm_of_nonneg h.1).le.trans h.2

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] {a : ι → B}

theorem est_index (w : ι → ℝ) : AEst l a 1 (fun i _ => w i) w :=
  .const (.of_forall fun _ => zero_lt_one) (isBigO_refl ..)

theorem est_id [CompleteSpace B] (p : B) :
    AEst l (fun _ => p) 1 (fun _ x => x) 1 :=
  .fixed analyticAt_id tendsto_const_nhds

end Aux

namespace Rig
variable (I : Rig E k)

/-! ### Background rates -/

include I

theorem strong : k.Strong := I.regime.strong

theorem settings : ∀ᶠ i in I.l, i.2.Good I.setup k i.1 := Setting.good_ctx ..

theorem n_top : Tendsto Prod.fst I.l atTop := Setting.tendsto_ctx ..

theorem large : Tendsto (fun i => scaleL i.1) I.l atTop := scaleL.tendsto.comp I.n_top

theorem sound : ∀ᶠ i in I.l,
    Tick.Sound I.lab k i.1 (I.nb i).center (I.code i) (I.ticks i) :=
  I.family.sound

theorem good : I.lab.Good k := I.installed.lab

theorem nb_pos (i) : (I.nb i).Pos := Setup.nb_pos ..

theorem nb_valid : NBScale.Valid I.nb I.l :=
  Setup.nb_valid I.good.j_pos I.n_top I.settings

theorem center_tendsto : Tendsto (fun i => (I.nb i).center) I.l (𝓝 I.lab.ref) := by
  have h := Setup.tendsto_setting_mass I.n_top I.settings
  rw [← I.installed.mass] at h
  exact tendsto_const_nhds.prodMk_nhds h

theorem scale_bounds :
    ∃ C, 0 < C ∧ ∀ᶠ i in I.l, I.lab.ScaleBounds k C i.1 := by
  obtain ⟨C, axes, hC, h⟩ := I.good.bounds
  exact ⟨C, hC, I.n_top.eventually (h.mono fun _ h => h.scale)⟩

theorem depth_wt :
    Weight I.l (fun i => scaleL i.1) (fun i => I.lab.τ i.1) (-k.b) := by
  obtain ⟨C, hC, h⟩ := I.scale_bounds
  have p : ∀ᶠ i in I.l, 0 < (scaleL i.1) ^ (-k.b) := by rates I.large
  have t := (p.and h).mono fun _ hh => hh.1.trans_le hh.2.depth.1
  refine ⟨t, .of_bound C ?_, big_of_le <| (p.and h).mono fun _ hh => ⟨hh.1.le, hh.2.depth.1⟩⟩
  filter_upwards [h, p, t] with i h p t
  rw [Real.norm_of_nonneg t.le, Real.norm_of_nonneg p.le]
  exact h.depth.2

theorem rad_wt :
    Weight I.l (fun i => scaleL i.1) I.rad (-k.A - k.b) := by
  have := I.strong
  rates I.large [I.depth_wt]

/-! ### Offsets and action -/

theorem width_est (a : Alpha) :
    AEst I.l (fun _ => a) 1 (fun i => ⇑(Rig.width (I.nb i)))
      (fun i => (I.nb i).ell) := by
  have := I.strong
  have h := est_id (l := I.l) a
  exact AEst.prodMk
    (((est_index (fun i => (I.nb i).ell)).mul h.fst).mono (by rates I.large))
    (((est_index (fun i => (I.nb i).ellμ)).smul h.snd).mono (by rates I.large))

theorem raw_eq (i : Tick.Row D) (a : Alpha) :
    (I.nb i).raw a = (I.nb i).center + Rig.width (I.nb i) a := rfl

theorem raw_est (a : Alpha) :
    AEst I.l (fun _ => a) 1 (fun i => (I.nb i).raw) 1 := by
  have := I.strong
  exact (AEst.const (.of_forall fun _ => zero_lt_one) (I.center_tendsto.isBigO_one ℝ)).add
    ((I.width_est a).mono (by rates I.large))

theorem raw_tendsto (a : Alpha) :
    Tendsto (fun i => (I.nb i).raw a) I.l (𝓝 I.lab.ref) := by
  have := I.strong
  have h := (isLittleO_one_iff ℝ).mp
    ((I.width_est a).isBigO.trans_isLittleO (by rates I.large))
  exact add_zero I.lab.ref ▸ I.center_tendsto.add h

theorem params {x : Tick.Row D → Param} (hx : Tendsto x I.l (𝓝 I.lab.ref)) :
    ∀ᶠ i in I.l, x i ∈ I.lab.params :=
  hx.eventually (Metric.closedBall_mem_nhds _ I.good.rad)

theorem scale_est {x : Tick.Row D → Param} (hx : Tendsto x I.l (𝓝 I.lab.ref)) :
    AEst I.l x 1 (fun i => I.lab.s i.1) (fun i => I.lab.τ i.1 ^ 2) := by
  obtain ⟨C, -, h⟩ := I.scale_bounds
  refine .of_bound (.of_forall fun _ => zero_lt_one) I.good.rad
    ((isBigO_refl ..).const_mul_left C) ?_
  filter_upwards [I.params hx, h] with i hi h
  rw [Pi.one_apply, mul_one]
  exact h.scale _ hi

theorem prim_est {x : Tick.Row D → Param} (hx : Tendsto x I.l (𝓝 I.lab.ref)) :
    AEst I.l x 1 (fun i => (I.prim i).scale) (I.rad ^ 2) := by
  have := I.strong
  exact ((est_index (fun i : Tick.Row D => k.h i.1 ^ (2 : ℕ))).mul (I.scale_est hx)).mono
    (by rates I.large [I.depth_wt])

theorem prim_pos {x : Tick.Row D → Param} (hx : Tendsto x I.l (𝓝 I.lab.ref)) :
    ∀ᶠ i in I.l, 0 < (I.prim i).scale (x i) := by
  obtain ⟨C, -, h⟩ := I.scale_bounds
  exact ((I.params hx).and h).mono fun _ ⟨hi, h⟩ =>
    mul_pos (pow_pos (grain_pos ..) _) (h.pos _ hi)

theorem scale_lower {x : Tick.Row D → Param} (hx : Tendsto x I.l (𝓝 I.lab.ref)) :
    (fun i => I.lab.τ i.1 ^ 2) =O[I.l] (fun i => I.lab.s i.1 (x i)) := by
  obtain ⟨C, -, h⟩ := I.scale_bounds
  refine .of_bound C ?_
  filter_upwards [I.params hx, h, I.depth_wt.pos] with i hi h p
  have hp := h.pos _ hi
  have hb := (h.scale_inv _ hi).norm_le I.good.rad
  rw [Real.norm_of_nonneg (inv_pos.mpr hp).le, le_div_iff₀ (pow_pos p _),
    ← div_eq_inv_mul, div_le_iff₀ hp] at hb
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg hp.le]
  exact hb

theorem prim_lower {x : Tick.Row D → Param} (hx : Tendsto x I.l (𝓝 I.lab.ref)) :
    (I.rad ^ 2) =O[I.l] (fun i => (I.prim i).scale (x i)) :=
  ((isBigO_refl (fun i : Tick.Row D => k.h i.1 ^ (2 : ℕ)) I.l).mul (I.scale_lower hx)).congr_left
    fun i => (mul_pow (k.h i.1) (I.lab.τ i.1) 2).symm

theorem action_est (x : Alpha) : AEst I.l (fun _ => x) 1 I.action (I.rad ^ 2) :=
  (I.raw_est x).post (I.prim_est (I.raw_tendsto x))

/-! ### Propagation time and moment -/

theorem omega_sandwich : ∀ᶠ i in I.l,
    scaleL i.1 ^ k.ρ ≤ I.omega i ∧ I.omega i ≤ scaleL i.1 ^ k.tiny :=
  I.sound.mono fun _ h => ⟨h.book.cmp_good.time_lower, h.book.cmp_good.time_upper⟩

theorem omega_upper : I.omega =O[I.l] I.scale.w 0.0001 := by
  have := I.strong
  refine IsBigO.trans (g := fun i => scaleL i.1 ^ k.tiny) (big_of_le ?_) (by rates I.large)
  exact I.omega_sandwich.mono fun i h =>
    ⟨(Real.rpow_pos_of_pos (scaleL.pos i.1) _).le.trans h.1, h.2⟩

theorem omega_lower : (fun i => scaleL i.1 ^ k.ρ) =O[I.l] I.omega :=
  big_of_le (I.omega_sandwich.mono fun i h =>
    ⟨(Real.rpow_pos_of_pos (scaleL.pos i.1) _).le, h.1⟩)

theorem moment_theta {m} (hm : D.Required m) :
    I.moment m =Θ[I.l] (fun i => scaleL i.1 ^ (k.ρ * (m + 1.5))) := by
  exact (Harmonic.phase_theta ..).trans (I.installed.amplified m hm.1 hm.2 I.n_top
    (I.sound.mono fun _ s => s.book.long_mem))

theorem moment_upper {m} (hm : D.Required m) :
    I.moment m =O[I.l] I.scale.w 0.0001 := by
  have := I.strong
  exact (I.moment_theta hm).1.trans
    (by rates I.large [I.regime.rho, (Nat.cast_le (α := ℝ)).mpr hm.2])

theorem moment_lower {m} (hm : D.Required m) :
    (fun i => scaleL i.1 ^ k.ρ) =O[I.l] I.moment m := by
  have := I.strong
  refine IsBigO.trans ?_ (I.moment_theta hm).2
  rates I.large

/-! ### Normalized translation response -/

section
omit I

variable {b : NBScale D} {B : ℝ} {r : Response D}

theorem width_apply (b : NBScale D) (x : Alpha) :
    Rig.width b x = (b.ell * x.1, b.ellμ • x.2) := rfl

private theorem width_ej (b : NBScale D) : Rig.width b ej = b.ell • ej := by
  refine Prod.ext rfl ?_
  change b.ellμ • (0 : ℝ × ℝ) = b.ell • 0
  rw [smul_zero, smul_zero]

private theorem width_split (b : NBScale D) (x : Alpha) :
    Rig.width b x = (b.ell * x.1) • ej + (0, b.ellμ • x.2) := by
  apply Prod.ext
  · change _ = b.ell * x.1 * 1 + 0
    rw [mul_one, add_zero]
    rfl
  · change _ = (b.ell * x.1) • (0 : ℝ × ℝ) + _
    rw [smul_zero, zero_add]
    rfl

private theorem first_norm : ‖CE.first D‖ = 1 := by
  rw [CE.first, Prod.norm_mk, Pi.norm_single, norm_one, norm_zero, max_eq_left zero_le_one]

private theorem response_upper (hb : b.Pos) (hr : r.Good B) (h : B * b.ellμ ≤ b.ell)
    (x : Alpha) : ‖r.V (Rig.width b x)‖ ≤ (2 * b.ell) * ‖x‖ := by
  rw [width_split, map_add, map_smul, hr.spin, two_mul, add_mul]
  refine (norm_add_le ..).trans (add_le_add ?_ ?_)
  · rw [norm_smul, first_norm, mul_one, norm_mul, Real.norm_of_nonneg hb.ell.le]
    exact mul_le_mul_of_nonneg_left (le_max_left ..) hb.ell.le
  · refine (r.V.le_opNorm _).trans ?_
    rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _), norm_smul,
      Real.norm_of_nonneg hb.ellμ.le, ← mul_assoc]
    exact mul_le_mul ((mul_le_mul_of_nonneg_right hr.small hb.ellμ.le).trans h)
      (le_max_right ..) (norm_nonneg _) hb.ell.le

private theorem response_lower (hb : b.Pos) (hr : r.Good B) (h : b.ellμ ≤ b.ell)
    (x : Alpha) : b.ellμ * ‖x‖ ≤ B * ‖r.V (Rig.width b x)‖ := by
  apply le_trans _ (mul_le_mul_of_nonneg_right hr.left_small (norm_nonneg _))
  apply le_trans _ (r.left.le_opNorm _)
  rw [hr.left_apply, width_apply, Prod.norm_def x, Prod.norm_mk (b.ell * x.1),
    norm_smul, norm_mul, Real.norm_of_nonneg hb.ell.le,
    Real.norm_of_nonneg hb.ellμ.le, mul_max_of_nonneg _ _ hb.ellμ.le]
  exact max_le_max (mul_le_mul_of_nonneg_right h (norm_nonneg _)) le_rfl

private theorem first_single (t : ℝ) :
    (pairsPC _).symm (t • CE.first D) = Pi.single D.firstAxis t := by
  funext i
  cases i with
  | inl i =>
    change t * Pi.single (M := fun _ => ℝ) 0 1 i =
      Pi.single (M := fun _ => ℝ) D.firstAxis t (.inl i)
    rw [Pi.single_apply, Pi.single_apply, Dim.firstAxis]
    simp only [Sum.inl.injEq]
    split
    · exact mul_one _
    · exact mul_zero _
  | inr i =>
    change t * 0 = Pi.single (M := fun _ => ℝ) D.firstAxis t (.inr i)
    rw [mul_zero, Pi.single_eq_of_ne]
    exact Sum.inr_ne_inl

end

theorem V_apply (i : Tick.Row D) (x : Alpha) :
    I.V i x = (pairsPC _).symm ((k.h i.1)⁻¹ •
      (I.book i).cmp.response.V (Rig.width (I.nb i) x)) := rfl

theorem norm_V_apply (i : Tick.Row D) (x : Alpha) :
    ‖I.V i x‖ = (k.h i.1)⁻¹ *
      ‖(I.book i).cmp.response.V (Rig.width (I.nb i) x)‖ := by
  rw [V_apply, LinearIsometryEquiv.norm_map, norm_smul,
    Real.norm_of_nonneg (inv_pos.mpr (grain_pos ..)).le]

theorem V_upper : I.V =O[I.l] I.scale.w (-0.001) := by
  have := I.strong
  have absorb : ∀ᶠ i in I.l, scaleL i.1 ^ k.tiny * (I.nb i).ellμ ≤ (I.nb i).ell := by
    rates I.large
  refine IsBigO.trans (g := fun i => (k.h i.1)⁻¹ * (2 * (I.nb i).ell))
    (big_of_bound ?_) (by rates I.large)
  filter_upwards [I.sound, absorb] with i hi ha
  have p := (inv_pos.mpr (grain_pos k.A i.1)).le
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg p
    (mul_nonneg zero_le_two (I.nb_pos i).ell.le)) fun x => ?_
  rw [norm_V_apply, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (response_upper (I.nb_pos i) hi.book.cmp_good.response_good ha x) p

theorem V_column :
    ∀ᶠ i in I.l, I.V i ej = Pi.single D.firstAxis (I.t i) := by
  filter_upwards [I.sound] with i hi
  rw [V_apply, width_ej, map_smul _ _ ej, hi.book.cmp_good.response_good.spin,
    smul_smul, first_single]
  rfl

theorem V_lower :
    ∀ᶠ i in I.l, ∀ x, ‖x‖ ≤ I.scale.w 0.00102 i * ‖I.V i x‖ := by
  have := I.strong
  have w : ∀ᶠ i in I.l, (I.nb i).ellμ ≤ (I.nb i).ell := by rates I.large
  have b : ∀ᶠ i in I.l, scaleL i.1 ^ k.tiny ≤
      (I.nb i).ellμ * (I.scale.w 0.00102 i * (k.h i.1)⁻¹) := by rates I.large
  filter_upwards [I.sound, w, b] with i hi hw hb x
  rw [norm_V_apply, ← mul_assoc]
  apply le_of_mul_le_mul_left _ (I.nb_pos i).ellμ
  apply le_trans (response_lower (I.nb_pos i) hi.book.cmp_good.response_good hw x)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)

/-! ### Model -/

/-- Calibrate with the explicit lab references. -/
def M : Model D I.l where
  toScale := I.scale
  nb := I.nb
  rad := I.rad
  action := I.action
  omega := I.omega
  moment := I.moment
  V := I.V
  t := I.t
  valid := I.nb_valid
  dq_upper := isBigO_refl ..
  dq_lower := isBigO_refl ..
  ell_upper := isBigO_refl ..
  ell_lower := isBigO_refl ..
  rad_pos := I.rad_wt.pos
  rad_upper := by have := I.strong; rates I.large [I.rad_wt]
  rad_lower := by have := I.strong; rates I.large [I.rad_wt]
  action_est := I.action_est
  action_pos x := I.prim_pos (I.raw_tendsto x)
  action_lower x := I.prim_lower (I.raw_tendsto x)
  omega_upper := I.omega_upper
  omega_lower := by
    have := I.strong
    exact IsBigO.trans (by rates I.large) I.omega_lower
  moment_upper := I.moment_upper
  moment_lower hm := by
    have := I.strong
    exact IsBigO.trans (by rates I.large) (I.moment_lower hm)
  V_upper := I.V_upper
  V_lower := I.V_lower
  V_column := I.V_column
  t_lower := by have := I.strong; rates I.large

end Rig

def Rig.N (I : Rig E k) (i : Tick.Row D) : ℕ :=
  (I.book i).len + 1

abbrev Rig.ctx (I : Rig E k) := callCtx I.C I.code

abbrev Rig.Mc (I : Rig E k) : Model D I.calls :=
  I.M.reindex Mask.calls_fst

/-!
## Predicting model data

Inputs to small-rate prediction. For the Poisson structure data used
in later manipulations, we have in fact NC algorithms here (normalized
placement data and appropriate scales at the lab section).
-/

namespace Rig

variable (I : Rig E k)
variable {ι : Type} {C : Ctx ι} {j : ι → Tick.Row D}

theorem runs_h (C : Ctx ι) (k : Knobs) :
    RunsR .nc C (fun i => k.h (C.n i)) := by
  change RunsR _ _ (fun i => ((2 : ℝ) ^ (k.yawBits (C.n i)))⁻¹)
  apply RunsR.real_inv
  · nc
  · exact (Guarded.const zero_lt_one).mono (Eventually.of_forall fun _ =>
      (one_le_pow₀ one_le_two).trans (le_abs_self _))

theorem precise : NBScale.Precise I.C I.nb :=
  I.setup.nb_precise k I.good.j_rat (s := Prod.snd) Runs.inp

theorem pred_tensor (r p : ℝ) : GPred I.C r p I.M.tensor.tensor := by
  have := I.strong
  have hell : (fun i => (I.nb i).ell⁻¹) =O[I.l] (fun i => scaleL i.1) := by rates I.large
  exact I.precise.tensor I.nb_valid hell r p

theorem raw_local :
    Tendsto (fun z => (I.nb z.1).raw z.2) (ADom.local I.l Set.univ).filter (𝓝 I.lab.ref) := by
  refine tendsto_iSup.mpr fun a => tendsto_iSup.mpr fun _ => ?_
  rw [← near_const]
  have h := (isLittleO_one_iff ℝ).mp (I.raw_est a).littleO
  have h' := h.add ((I.raw_tendsto a).comp tendsto_fst_near)
  simpa only [Function.comp_apply, sub_add_cancel, zero_add] using! h'

section Runs

variable (e : NC.Ext I.C C j)
include e

theorem runs_action {a : ι → Alpha}
    (ha : Lands a C.l Set.univ) (hra : RunsR .nc C a) :
    RunsR .nc C (fun i => I.action (j i) (a i)) := by
  let x := fun i => (I.nb (j i)).raw (a i)
  have hx : RunsR .nc C x := (I.precise.reindex e).runs_raw hra
  have hx' : Tendsto x C.l (𝓝 I.lab.ref) :=
    (I.raw_local.comp (ha.tendsto_local e.tendsto) :)
  have hs := I.good.predict.scale ((I.n_top.comp e.tendsto).congr e.n) hx
    (hx'.eventually (Metric.closedBall_mem_nhds _ I.good.rad))
  refine (((runs_h C k).pow 2).mul hs).congr ?_
  refine .of_forall fun i => ?_
  dsimp only
  rw [← e.n]
  rfl

variable {x : ι → D.NB} (hx : Lands x C.l D.nbDom) (hr : RunsR .nc C x)
include hx hr

theorem runs_s :
    RunsR .nc C (fun i => I.M.sFun (j i) (x i)) := by
  have hs := (I.precise.reindex e).runs_sc (I.M.reindex e.tendsto).valid hx hr
  have ha : Lands (fun i => (x i).alpha) C.l Set.univ :=
    hx.map (f := fun x => x.alpha)
      (fun _ _ => continuousAt_fst.snd.fst) (Set.mapsTo_univ _ _)
  have h := I.runs_action e ha hr.fst.snd.fst
  exact ((hs.mul h).sqrt :)

theorem runs_s_inv :
    RunsR .nc C (fun i => (I.M.sFun (j i) (x i))⁻¹) := by
  have hp : ∀ᶠ i in C.l, 0 < I.M.sFun (j i) (x i) :=
    ((hx.tendsto_local e.tendsto).eventually I.M.sFun_pos :)
  refine (I.runs_s e hx hr).real_inv ((Guarded.of_inv hp ?_).mono
    (Eventually.of_forall fun _ => le_abs_self _))
  have est : GEst (I.scale.w 1.00005) I.M.s⁻¹.val := I.M.est_s_inv
  have := I.strong
  have small : I.scale.w 1.00005 =o[I.l] (fun i => scaleL i.1) := by rates I.large
  have q := (((est.loc I.M.s_inv_rep).move e.tendsto hx).isBigO.trans_isLittleO
    (small.comp_tendsto e.tendsto)).bound zero_lt_one
  refine (Moderate.two_pow NC.IsPoly.self).mono ?_
  filter_upwards [q] with i h
  have hi : (j i).1 = C.n i := e.n i
  rw [one_mul, Function.comp_apply, Function.comp_apply, hi, Real.norm_of_nonneg
    (show 0 ≤ scaleL (C.n i) from pow_nonneg zero_le_two _)] at h
  exact (le_abs_self _).trans h

end Runs

theorem pred_s (r p : ℝ) : GPred I.C r p I.M.s.val := by
  intro t
  refine ((I.runs_s t.ext t.lands t.arg).approx p).up.congr ?_
  exact (t.lands.tendsto_local t.tends).eventually I.M.s_rep.rep_eq |>.mono fun _ => Eq.symm

theorem pred_s_inv (r p : ℝ) : GPred I.C r p I.M.s⁻¹.val := by
  intro t
  refine ((I.runs_s_inv t.ext t.lands t.arg).approx p).up.congr ?_
  exact (t.lands.tendsto_local t.tends).eventually I.M.s_inv_rep.rep_eq |>.mono fun _ => Eq.symm

theorem accurate : I.M.Accurate I.C k where
  tends := I.n_top
  X := rfl
  tensor := I.pred_tensor _ _
  s := I.pred_s _ _
  inv := I.pred_s_inv _ _
  scInv := I.precise.scInv I.nb_valid _ _

/-! ### Operands for predicting drives on calls -/

theorem runs_call : Runs .nc I.ctx (fun x => (x.1.2, x.2)) :=
  Runs.pair (Mask.callCtx_ext I.C I.code).inp I.output.machine.runs_state

theorem runs_time : RunsR .nc I.ctx (τ I.Mc)⁻¹ := by
  have hL : RunsR .nc I.ctx (fun i => scaleL (I.ctx.n i)) := by unfold scaleL; nc
  have hX : RunsR .nc I.ctx (fun i => k.X (I.ctx.n i)) :=
    hL.rpow_const ((Guarded.const one_pos).mono (.of_forall fun _ => scaleL.one_le _))
      (k.runsQ_lo 1000).runsR
  have hg := (Guarded.const (C := I.ctx) one_pos).mono
    (.of_forall fun i => k.one_le_X (I.ctx.n i))
  refine (hX.rpow_const hg (y := 0.0005) (by nc)).congr (.of_forall fun i => ?_)
  exact (congrArg Inv.inv (Real.rpow_neg (k.X_pos (I.ctx.n i)).le _)).trans (inv_inv _) |>.symm

end Rig

/-!
## Hamiltonian for the comparison error: specification

At the end of the nominal trail, factoring out the desired command,
one comparison lift remains. We need a drive for this lift leading
to the calibrated rotation, clock and translation. This file is the
interface, with the raw evaluation property for recognizing this lift.
-/

namespace Mid

variable (I : Rig E k) (d : Drive D (Call D))

/-- Extension property for locality. Dependence through the single radix
value, with joint analytic estimates including that real variable. -/
def Extends : Prop :=
  ∃ f : Tick.Row D → ℝ → ℝ × D.NPhase → ℝ,
    d.h = (fun x => f x.1 ((I.ticks x.1).value x.2)) ∧
    LocEst I.calls ({0} ×ˢ BCH.slow D.phaseDom) (I.Mc.w 1)
      (fun x v => f x.1 ((I.ticks x.1).value x.2 + v.1) v.2)

def Gives : Prop :=
  ∀ᶠ z in (ADom.local I.calls D.phaseDom).filter,
    let i := z.1.1
    let a := args (I.nb i) z.2
    let cmp := (I.ticks i).cmp z.1.2
    LiftOK I.setup.idx cmp (I.prim i) (I.prim i) a ∧
    args (I.nb i) ((d.flow I.Mc).rep z.1 z.2) =
      push I.setup.idx cmp (I.prim i) a

structure Good : Prop where
  drive : let N : Call D → ℝ := fun x => I.N x.1
          d.Good I.Mc N N 0
  gives : Gives I d
  extension : Extends I d
  pred : GPred I.ctx (k.lo 27000) (k.hi 27000) d.germ

/-- Ordered-flow realization of comparison error, with calibration. -/
def Spec : Prop :=
  ∀ {D : Dim} {A : CB.Alphabet D.d} (E : CB.Engine A), ∀ᶠ k in hierarchy,
    ∀ I : Rig E k, ∃ d, Good I d

end Mid

end OAI.MathematicalPhysics.NewtonianGravity.Three.CF
