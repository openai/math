module

public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerCharging.Edge
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChargingGeometry.ChargingGeometryRay
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SkylineLaw
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Room
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerCharging.Stride
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerCharging.Stave.Path
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Cubic
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MovingLoop.Arclength
import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerCharging.Hours


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.Flow
open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace HarmonicTransfer.LayerCharging.Stave
open Analysis.AsymptoticField Filter Topology Set
open scoped FastNormed FastPack
variable [Scale]

/-! ## Coordinates; early times -/

/-- Point on the y-slice with given time and longitude/label pair. -/
def xpt (y t : 𝓡) (a : 𝓡 × 𝓡) : PlainPt := (((t, a.1), y), a.2)

section

open ContinuousLinearMap

def lateral : Pairing →L[𝓡] PlainPt :=
  (((0 : Pairing →L[𝓡] 𝓡).prod (fst ..)).prod 0).prod (snd ..)

theorem dxpt (y t) (a) : HasFDerivAt (xpt y t) lateral a :=
  (((hasFDerivAt_const _ _).prodMk hasFDerivAt_fst).prodMk
    (hasFDerivAt_const _ _)).prodMk hasFDerivAt_snd

variable {a : 𝓡 → Pairing} {t d J}

theorem pair_deriv (h : HasDerivWithinAt a d J t) :
    HasDerivWithinAt (fun t => (a t).1) d.1 J t ∧
    HasDerivWithinAt (fun t => (a t).2) d.2 J t := by
  have l := hasFDerivAt_fst.comp_hasDerivWithinAt t h
  have r := hasFDerivAt_snd.comp_hasDerivWithinAt t h
  exact ⟨l, r⟩

theorem txpt (h : HasDerivWithinAt a d J t) (y) :
    HasDerivWithinAt (fun t => xpt y t (a t)) (xpt 0 1 d) J t :=
  (((hasDerivWithinAt_id t J).prodMk (pair_deriv h).1).prodMk
    (hasDerivWithinAt_const t J y)).prodMk (pair_deriv h).2

end

variable [Params] [FarApart]

theorem early {t} (m : t ∈ hours.dom) (h : t ≤ 0.85) (b) : tempo b t = 1 := by
  unfold tempo
  split
  · rfl
  · have l : (1 / 10 : 𝓡) ≤ 1 - t :=
      le_trans (show (1 / 10 : 𝓡) ≤ 1 - 0.85 by norm_num) (sub_le_sub_left h _)
    trop [norm_mono (by norm_num) l, norm_one_sub_le m]

variable [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room]

omit [FarApart] in
theorem metric_bound (p) : ‖MovingLoop.g p‖ ≤ scalePowerNorm 3 := by
  trop [MovingLoop.Room.g_upper p]

/-! ## Root fields -/

section
variable {slow : Bool} {r : ℝ} {a : Plain}

/-- Square root and reciprocal square root, both clear. -/
theorem root (hr : 1 ≤ r) (ha : Clear slow r a) (n : ‖a‖ ≤ fine) :
    ∃ k j : Plain, Clear slow r k ∧ Clear slow r j ∧ k ^ 2 = 1 + a ∧
      k * j = 1 ∧ ‖k - 1‖ ≤ fine := by
  let k := Cub.sqrt (1 + a)
  have small : ‖1 + a - 1‖ < 1 := by rw [add_sub_cancel_left]; trop [n]
  have tiny : ‖k - 1‖ ≤ fine := (Cub.norm_sqrt_sub_one small).trans (by rwa [add_sub_cancel_left])
  have ck : Clear slow r k := by
    rw [← sub_add_cancel k 1]
    refine Clear.add (Cub.sqrt_induction small (isClosed_clear hr) Clear.zero ?_) (Clear.one hr)
    intro y hy
    have half : (Cub.half : Plain) = algebraMap 𝓡 Plain 2⁻¹ := by
      rw [IsScalarTower.algebraMap_apply 𝓡 𝓒 Plain, map_inv₀, map_ofNat]
      rfl
    rw [add_sub_cancel_left, half, ← Algebra.smul_def]
    exact (ha.sub (hy.mul hy)).smul _
  have d : ‖k - 1‖ < 1 := by trop [tiny]
  exact ⟨k, Ring.inverse k, ck,
    inverse_induction d ck (isClosed_clear hr) (Clear.one hr)
      (fun _ _ h => h.sub) (fun _ _ h => h.mul),
    Cub.sq_sqrt small, Ring.mul_inverse_cancel _ (near_unit d), tiny⟩

end

/-! ## Differential algebra of clear fields -/

structure Pallet where
  slow : Bool
  r : ℝ
  one : 1 ≤ r

namespace Pallet

variable (p : Pallet)

def ring : Subring Plain where
  carrier := {f | Clear p.slow p.r f}
  add_mem' := Clear.add
  mul_mem' := Clear.mul
  zero_mem' := Clear.zero
  one_mem' := Clear.one p.one
  neg_mem' := Clear.neg

abbrev R := ↥p.ring

theorem clear (f : p.R) : Clear p.slow p.r f.val := f.property

theorem real (x : PlainPt) (f : p.R) : cOfReal (cre (f.val x)) = f.val x :=
  TrigonometricField.ofReal_cre_apply (p.clear f).real x

def eval (x : PlainPt) : p.R →+* 𝓡 where
  toFun f := cre (f.val x)
  map_one' := by
    change cre ((1 : Plain) x) = 1
    rw [TrigonometricField.one_apply, cre_one]
  map_zero' := map_zero cre
  map_add' _ _ := map_add cre _ _
  map_mul' f g := by
    change cre ((f.val * g.val) x) = _
    rw [TrigonometricField.mul_apply]
    conv_lhs =>
      rw [← p.real x f, ← p.real x g, ← map_mul, cre_ofReal]

theorem ofReal_eval (x : PlainPt) (f : p.R) : cOfReal (p.eval x f) = f.val x :=
  p.real _ _

theorem norm_eval (x : PlainPt) (f : p.R) : ‖p.eval x f‖ = ‖f.val x‖ := by
  rw [← p.ofReal_eval]; simp

def pd (v : PlainPt) : Op p.R where
  run f := ⟨TrigonometricField.pd v f.val, (p.clear f).pd p.one v⟩
  add f g := Subtype.ext (map_add (TrigonometricField.pd v) f.val g.val)
  mul f g := Subtype.ext (TrigonometricField.pd_mul v f.val g.val)

def S : Op p.R where
  run f := ⟨stride f.val, (p.clear f).stride p.one⟩
  add f g := Subtype.ext (map_add stride f.val g.val)
  mul f g := Subtype.ext (stride_mul f.val g.val)

def T := p.pd Frame.et
def Z := p.pd Frame.ez
def Q := p.pd (0, 1)

def g : p.R := ⟨metric, Clear.metric p.one⟩
def gi : p.R := ⟨invG, Clear.invG p.one⟩
def m : p.R := ⟨strain, Clear.strain p.one⟩
def h : p.R := ⟨(2⁻¹ : 𝓡) • 1, (Clear.one p.one).smul _⟩

theorem half : p.h + p.h = 1 := by
  apply Subtype.ext
  change (2⁻¹ : 𝓡) • (1 : Plain) + (2⁻¹ : 𝓡) • (1 : Plain) = 1
  rw [← add_smul, ← two_mul, mul_inv_cancel₀ (by norm_num), one_smul]

theorem qg : p.Q p.g = 0 := by
  apply Subtype.ext
  change dqP metric = 0
  rw [← fromSkin_metric]
  exact dqP_castSkin _

theorem qm : p.Q p.m = 0 := by
  apply Subtype.ext
  change dqP strain = 0
  rw [← fromSkin_strain]
  exact dqP_castSkin _

theorem pd_comm (v w) (f) : p.pd v (p.pd w f) = p.pd w (p.pd v f) :=
  Subtype.ext (TrigonometricField.pd_comm v w f.val)

theorem gg : p.g * p.gi = 1 := Subtype.ext (metric_invG (a := plain))
theorem time : p.T p.g = p.m * p.g := Subtype.ext (dt_metric (a := plain))
theorem sz (f) : p.S f = p.gi * p.Z f := Subtype.ext (stride_apply f.val)

theorem eval_g {x} (hx : x ∈ plain.dom) : p.eval x p.g = MovingLoop.g (point x) := by
  change cre ((metric : Plain) x) = _
  rw [metric_apply hx, cre_ofReal]

theorem eval_m {x} (hx : x ∈ plain.dom) : p.eval x p.m = MovingLoop.m (point x) := by
  change cre ((strain : Plain) x) = _
  rw [strain_apply hx, cre_ofReal]

theorem eval_t_m {x} (hx : x ∈ plain.dom) :
    p.eval x (p.T p.m) = dirDerivWithin Set.univ (1, 0) MovingLoop.m (point x) := by
  have hp : point x ∈ skin.dom := hx.1.1
  have h : (strain : Skin) =ᶠ[𝓝 (point x)] (fun p => (MovingLoop.m p : 𝓒)) :=
    Eventually.mono (skin.isOpen.mem_nhds hp) (fun _ hu => strain_apply hu)
  change cre (TrigonometricField.dt (strain : Plain) x) = _
  rw [← fromSkin_strain, dt_fromSkin, fromSkin_apply _ hx,
    TrigonometricField.dt, TrigonometricField.pd_germ hp h,
    (MovingLoop.regular_m.regAt univ_mem).cdr.dirDerivWithin_ofReal, cre_ofReal]
  rfl

/-! ### Evaluate fields and find their derivatives in longitude/label variables -/

def sample (f : p.R) (x : PlainPt) := p.eval x f

theorem reg (f : p.R) : RegularOn (p.sample f) plain.dom := f.val.reg.cre

def ds (f : p.R) (x : PlainPt) : PlainPt →L[𝓡] 𝓡 :=
  cre.comp (fderiv 𝓡 f.val x)

theorem deriv (f : p.R) {x} (hx : x ∈ plain.dom) :
    HasFDerivAt (p.sample f) (p.ds f x) x :=
  cre.hasFDerivAt.comp x
    (f.val.diff hx).hasFDerivAt

theorem ds_eq (f : p.R) {x} (hx : x ∈ plain.dom) (v) :
    p.ds f x v = p.eval x (p.pd v f) := by
  change cre (fderiv 𝓡 f.val x v) = cre (TrigonometricField.pd v f.val x)
  rw [TrigonometricField.pd_apply _ _ hx, dirDerivWithin_univ]

theorem ds_xpt (f : p.R) {x} (hx : x ∈ plain.dom) (t) (v) :
    p.ds f x (xpt 0 t v) = t * p.eval x (p.T f) +
      v.1 * p.eval x (p.Z f) + v.2 * p.eval x (p.Q f) := by
  have e : xpt 0 t v =
      t • Frame.et + v.1 • Frame.ez + v.2 • ((0, 1) : PlainPt) := by
    rw [show (Frame.et : PlainPt) = (((1, 0), 0), 0) from rfl,
      show (Frame.ez : PlainPt) = (((0, 1), 0), 0) from rfl]
    ext <;> simp [xpt]
  rw [e, map_add, map_add, map_smul, map_smul, map_smul, p.ds_eq f hx, p.ds_eq f hx, p.ds_eq f hx]
  rfl

end Pallet

/-! ## Preparing audited fields for clear-strand variation -/

variable [Layout] [Skyline] [ChargingGeometry.Selected] [ChargingGeometry.Ray] [Mallet]

structure Setup where
  p : Pallet
  b : Block
  i : Strip
  c : 𝓡
  h : Co Plain
  z : Blank
  result : Blank.Result p.slow p.r b i c h z
  audit : Blank.Audit b i h z
  k : p.R
  ki : p.R
  root : k.val ^ 2 = 1 + h.a
  unit : k.val * ki.val = 1
  tiny : ‖k.val - 1‖ ≤ fine

namespace Setup

variable (s : Setup)

theorem verified : Blank.Verified s.p.slow s.p.r s.b s.i s.h s.z :=
  s.result.verify s.audit

def u : s.p.R := ⟨_, s.result.ub_clear⟩
def B : s.p.R := ⟨s.h.b, s.result.fed.clear.2.1⟩
def I : s.p.R := ⟨s.h.i, s.result.fed.clear.2.2⟩
def w : s.p.R := ⟨_, s.verified.wind_clear⟩

theorem flux :
    (s.p.h * (s.k ^ 2 * s.u ^ 2) + s.B * s.u + s.I).val = Co.flux s.h s.z.ub := by
  change (2⁻¹ : 𝓡) • 1 * (s.k.val ^ 2 * s.z.ub ^ 2) + s.h.b * s.z.ub + s.h.i = _
  rw [s.root, smul_mul_assoc, one_mul]
  rw [Co.flux, one_div]

def score : Score s.p.R where
  T := s.p.T
  Z := s.p.Z
  Q := s.p.Q
  S := s.p.S
  g := s.p.g
  gi := s.p.gi
  m := s.p.m
  k := s.k
  ki := s.ki
  h := s.p.h
  u := s.u
  B := s.B
  I := s.I
  w := s.w
  half := s.p.half
  tz := s.p.pd_comm _ _
  tq := s.p.pd_comm _ _
  zq := s.p.pd_comm _ _
  sz := s.p.sz
  gg := s.p.gg
  time := s.p.time
  qg := s.p.qg
  qs f := Subtype.ext (dqP_stride f.val)
  qm := s.p.qm
  kk := Subtype.ext s.unit
  mom := by
    apply Subtype.ext
    have h := s.verified.momentum
    rw [Blank.residual, ← s.flux] at h
    exact h

theorem eval_v {x} (hx : x ∈ plain.dom) :
    s.p.eval x s.score.v =
      cre (Co.vel s.h s.z.ub x) / MovingLoop.g (point x) := by
  have e : s.p.eval x s.score.gi = (MovingLoop.g (point x))⁻¹ := by
    change cre ((invG : Plain) x) = _
    rw [invG_apply hx, cre_ofReal]
  rw [Score.v, s.score.speed, RingHom.map_mul, e, mul_comm, div_eq_mul_inv]
  change cre ((s.k.val ^ 2 * s.z.ub + s.h.b) x) * _ = _
  rw [s.root]
  rfl

theorem drift {y t a} (hx : xpt y t a ∈ plain.dom) :
    s.z.drift s.h y t a =
      (s.p.eval (xpt y t a) s.score.v, s.p.eval (xpt y t a) s.score.w) := by
  rw [s.eval_v hx]
  rfl

/-! ## Rate budget on the corridors -/

def Region (x : PlainPt) : Prop :=
  x ∈ plain.dom ∧ tempo s.p.slow (Frame.t x) = 1 ∧ Corridor s.b s.i x.2

def L := s.p.eval '' {x | s.Region x}

theorem sp {f A} (h : Small s.L f A) {x} (hx : s.Region x) :
    ‖f.val x‖ ≤ A := by
  rw [← s.p.norm_eval]
  exact h ⟨_, hx, rfl⟩

theorem dt {f A} (h : Small s.L f A) : Small s.L (s.p.T f) A := by
  rintro _ ⟨x, ⟨hx, t, c⟩, rfl⟩
  rw [s.p.norm_eval]
  apply le_trans ((s.p.clear f).dt_bound hx (A := A) ?_) (by rw [t, mul_one])
  intro u hu d
  refine s.sp h ⟨Screen.setT_mem hx hu, ?_, ?_⟩
  · rw [Frame.t_setT, tempo_eq d, t]
  · rw [Frame.setT_prod]; exact c

theorem dx {f A} (h : Small s.L f A) : Small s.L (s.p.S f) A := by
  rintro _ ⟨x, ⟨hx, t, c⟩, rfl⟩
  rw [s.p.norm_eval]
  apply (s.p.clear f).stride_bound hx
  intro z _
  refine s.sp h ⟨Screen.setZ_mem hx z, ?_, ?_⟩
  · rw [Frame.t_setZ, t]
  · rw [Frame.setZ_prod]; exact c

theorem dq [SkylineLaw] {f A} (h : Small s.L f A) :
    Small s.L (s.p.Q f) (A * scalePowerNorm 1) := by
  rintro _ ⟨x, ⟨hx, t, c⟩, rfl⟩
  rw [s.p.norm_eval]
  have ha : 0 ≤ A := (norm_nonneg _).trans (s.sp h (x := x) ⟨hx, t, c⟩)
  apply le_trans ((s.p.clear f).dqP_bound s.p.one hx (A := A) ?_)
    (by trop [ha, s.result.fed.rate_le])
  intro q hq d
  have r := d.trans_le (inv_le_one_of_one_le₀ s.p.one)
  exact s.sp h ⟨⟨hx.1, hq⟩, t,
    fun e => c.1 (((SkylineLaw.day_mask ..).one_iff r).mp e),
    fun e => c.2 (((SkylineLaw.night_mask ..).one_iff r).mp e)⟩

theorem ub [SkylineLaw] : Small s.L s.u (scalePowerNorm 2) := by
  rintro _ ⟨x, ⟨hx, _, _⟩, rfl⟩
  rw [s.p.norm_eval]
  apply le_trans (s.result.ub_bound hx)
  trop [SkylineLaw.lab_norm_le s.b s.i hx.2]

theorem global {f : s.p.R} {A} (h : ‖f.val‖ ≤ A) : Small s.L f A := by
  rintro _ ⟨x, _, rfl⟩
  rw [s.p.norm_eval]
  exact (f.val.norm_apply_le _).trans h

theorem budget [SkylineLaw] : Budget s.score s.L where
  g := by
    rintro _ ⟨x, ⟨hx, _, _⟩, rfl⟩
    change ‖s.p.eval x s.p.g‖ ≤ _
    rw [s.p.eval_g hx]; exact metric_bound _
  g1 := by
    rintro _ ⟨x, ⟨hx, _, _⟩, rfl⟩
    change 1 ≤ ‖s.p.eval x s.p.g‖
    rw [s.p.eval_g hx]; exact MovingLoop.one_le_g _
  m := by
    rintro _ ⟨x, ⟨hx, _, _⟩, rfl⟩
    change ‖s.p.eval x s.p.m‖ ≤ _
    rw [s.p.eval_m hx]
    exact (MovingLoop.jet_m _).norm
  k := s.global s.tiny
  u := s.ub
  w := s.global s.verified.wind_bound
  B := s.global ((le_max_left _ _).trans ((le_max_right _ _).trans s.result.fed.norm))
  I := s.global ((le_max_right _ _).trans ((le_max_right _ _).trans s.result.fed.norm))
  qk2 := by
    rintro _ ⟨x, ⟨hx, _, c⟩, rfl⟩
    rw [s.p.norm_eval]
    change ‖dqP (s.k.val ^ 2) x‖ ≤ dust
    have one : dqP 1 = 0 := TrigonometricField.pd_const _ _
    rw [s.root, map_add, one, zero_add]
    exact (s.audit.tiny hx c).1
  qB := by
    rintro _ ⟨x, ⟨hx, _, c⟩, rfl⟩
    rw [s.p.norm_eval]; exact (s.audit.tiny hx c).2.1
  qI := by
    rintro _ ⟨x, ⟨hx, _, c⟩, rfl⟩
    rw [s.p.norm_eval]; exact (s.audit.tiny hx c).2.2
  steep := by
    rintro _ ⟨x, ⟨hx, _, c⟩, rfl⟩
    rw [s.p.norm_eval]; exact s.verified.slope_lower hx c
  t := s.dt
  x := s.dx
  q := s.dq

/-! ## Derivatives along paths -/

theorem jump_eq (f : s.p.R) {x} (hx : x ∈ plain.dom) (d) :
    s.p.ds f x (lateral d) = s.score.jump (s.p.eval x) d f := by
  rw [show lateral d = xpt 0 0 d from rfl, s.p.ds_xpt f hx, zero_mul, zero_add]
  rfl

theorem linear {y t a} (hx : xpt y t a ∈ plain.dom) (d) :
    fderiv 𝓡 (s.z.drift s.h y t) a d =
      (s.score.jump (s.p.eval (xpt y t a)) d s.score.v,
        s.score.jump (s.p.eval (xpt y t a)) d s.score.w) := by
  have dz := ((s.p.deriv s.score.v hx).prodMk (s.p.deriv s.score.w hx)).comp a (dxpt y t a)
  have k := (dxpt y t a).continuousAt.eventually (plain.isOpen.mem_nhds hx)
  rw [(dz.congr_of_eventuallyEq (f₁ := s.z.drift s.h y t)
    (k.mono fun _ h => s.drift h)).fderiv]
  exact Prod.ext (s.jump_eq _ hx _) (s.jump_eq _ hx _)

theorem ride (f : s.p.R) {a : 𝓡 → Pairing} {y t J}
    (ha : HasDerivWithinAt a (s.z.drift s.h y t (a t)) J t)
    (hx : xpt y t (a t) ∈ plain.dom) :
    HasDerivWithinAt (fun t => s.p.eval (xpt y t (a t)) f)
      (s.p.eval (xpt y t (a t)) (s.score.ride f)) J t := by
  have h := (s.p.deriv f hx).comp_hasDerivWithinAt t (txpt ha y)
  rw [s.p.ds_xpt f hx, one_mul, s.drift hx] at h
  rw [Score.ride_at]
  exact h

/-! ## Passive stability in clear strands -/

variable [SkylineLaw]
open Skyline

variable {a d : 𝓡 → Pairing} {y : 𝓡} {J : Set 𝓡}

theorem trail
    (hx : ∀ t ∈ J, s.Region (xpt y t (a t)))
    (ha : CTraj (s.z.drift s.h y) a J)
    (hd : CTraj (clin (s.z.drift s.h y) a) d J) :
    Trail s.score s.L (fun t => s.p.eval (xpt y t (a t))) J (fun t => (a t).1) d where
  good := s.budget
  mem ht := ⟨_, hx _ ht, rfl⟩
  ni f := (s.p.reg f).ni.comp
    (((NearlyInternalOn.id.prod ha.ni.fst).prod (NearlyInternalOn.const y)).prod ha.ni.snd)
    (fun _ ht => (hx _ ht).1)
  rides f _ ht := s.ride f (ha.deriv _ ht) (hx _ ht).1
  metric ht := (s.p.eval_g (hx _ ht).1).symm
  strain ht := (s.p.eval_m (hx _ ht).1).symm
  jac {t} ht := by
    have h := (hx t ht).1
    change _ = s.p.eval _ (s.p.T s.p.m) + (s.p.eval _ s.p.m) ^ 2
    rw [s.p.eval_t_m h, s.p.eval_m h]
    rfl
  paths := ha.ni.fst
  smooth := hd.ni
  vel ht := by
    have h := ha.deriv _ ht
    rw [s.drift (hx _ ht).1] at h
    exact (pair_deriv h).1
  dx ht := by
    have h := hd.deriv _ ht
    rw [clin, s.linear (hx _ ht).1] at h
    exact (pair_deriv h).1
  dq ht := by
    have h := hd.deriv _ ht
    rw [clin, s.linear (hx _ ht).1] at h
    exact (pair_deriv h).2

theorem bound [ChargingGeometry.Stability] (hy : y ∈ yBand.dom) :
    qBand.ClearBound hours.dom {q | day s.b s.i q = 0 ∧ night s.b s.i q = 0}
      (s.z.drift s.h y) (scalePowerNorm 1000) := by
  intro u v h hu hv a ha e d hd
  have m : uIcc u v ⊆ Icc ChargingGeometry.start 1 :=
    h.trans (hours_band.subset.trans Ioo_subset_Icc_self)
  refine (s.trail ?_ ha hd).estimate metric_bound (m left_mem_uIcc) (m right_mem_uIcc)
  intro t ht
  have hq := e t ht
  exact ⟨⟨⟨⟨h ht, trivial⟩, hy⟩, hq.1⟩, early (h ht) (ht.2.trans (max_le hu hv)) _,
    fun o => zero_ne_one (hq.2.1.symm.trans o), fun o => zero_ne_one (hq.2.2.symm.trans o)⟩

end Setup

theorem drift [SkylineLaw] [ChargingGeometry.Stability] : DriftLaw where
  clearBound {slow r b i c h z y} g a hy := by
    obtain ⟨k, j, hk, hj, e, u, tiny⟩ := root g.fed.rate_one g.fed.clear.1
      ((le_max_left _ _).trans g.fed.norm)
    let s : Setup := ⟨⟨slow, r, g.fed.rate_one⟩, b, i, c, h, z, g, a, ⟨k, hk⟩, ⟨j, hj⟩, e, u, tiny⟩
    exact s.bound hy

end HarmonicTransfer.LayerCharging.Stave
end

public noncomputable section
namespace HarmonicTransfer.LayerCharging
open Analysis.AsymptoticField

theorem putDriftLaw :
    WStep (Mallet ChargingGeometry.Stability SkylineLaw ChargingGeometry.Ray MovingLoop.Room)
      (: DriftLaw) := by
  filter_upwards with p
  intros
  exact Stave.drift

end HarmonicTransfer.LayerCharging

end

end OAI.MathematicalPhysics.NavierStokes
