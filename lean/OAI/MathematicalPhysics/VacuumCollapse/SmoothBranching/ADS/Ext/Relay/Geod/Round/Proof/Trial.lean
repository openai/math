module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Round.Proof.Climate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZDiff

/-!
# An explicit trial phase path

Obtain the explicit trial path, its launch discrepancy, and an
estimate of the geodesic vector field relative to the trial tangent
(`Trails.residual`). All through jets on launch and endpoint data.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Round.Proof

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped ZoomCalc.KRing ZoomCalc.ZDiff

open Ultra Set ZoomCalc DSL AxK ZoomCalc.Cloud
open ZoomCalc.Cart (size)
open scoped Matrix ZoomCalc.Fast.Table ZoomCalc.Fast

set_option genSizeOf false
set_option genInjectivity false

section

variable [Zoom] (s : K) (g : Background K) (z : Phase K) (t : K)

/-- Trial R derivative. -/
def breeze : K :=
  (R s z.1 - pitch s g z) * sinh t + V s g z * cosh t

/-- Elapsed T of the trial. -/
def elapsed : K :=
  t + 2 * s / 3 * ((R s z.1 - pitch s g z) * t - (breeze s g z t - V s g z))

def flight : Flight :=
  let Rval := trialR s g z t
  let τ := elapsed s g z t
  { R := Rval
    b := breeze s g z t
    κ := 2 / 3 * (R s z.1 - Rval)
    d := turn (s / 3 * τ) (K.cos τ • sdir z.1 + K.sin τ • star s g z)
    u := turn (s / 3 * τ) (-K.sin τ • sdir z.1 + K.cos τ • star s g z) }

/-- The trial phase (position, momentum). -/
def jetPlane : Phase K :=
  let f := flight s g z t
  (vec (T z.1 + elapsed s g z t) (f.radius s • f.d), f.p s)

/-- Explicit tangent of the trial phase. -/
def jetTangent : Phase K :=
  let f := flight s g z t
  (f.vel4 s, ktx 0 (f.pDot s))

theorem flight_pitch : (flight s g z t).c = pitch s g z := by
  simp only [Flight.c, flight, axial_turn, turn_dot, pitch_write, ← cross_last, cross_linear]
  rw [mul_neg, sub_neg_eq_add, ← pow_two, ← pow_two, add_comm, K.sin_sq_add_cos_sq, one_smul]

theorem plane_time : T (jetPlane s g z t).1 = T z.1 + elapsed s g z t := vec_time ..

theorem plane_space :
    ksp (jetPlane s g z t).1 = (flight s g z t).radius s • (flight s g z t).d :=
  ksp_ktx ..

theorem p_time : (flight s g z t).p s 0 =
    (9 + s * (6 * R s z.1 - 3 * pitch s g z)) / K.sqrt 27 := by
  rw [Flight.p, flight_pitch, ktx_zero]
  simp only [flight]
  kring +merge

theorem trialR_zero : trialR s g z 0 = R s z.1 := by
  simp only [trialR, cosh, sinh, neg_zero, K.exp_zero]; kring +merge

theorem breeze_zero : breeze s g z 0 = V s g z := by
  simp only [breeze, cosh, sinh, neg_zero, K.exp_zero]; kring +merge

theorem elapsed_zero : elapsed s g z 0 = 0 := by rw [elapsed, breeze_zero]; kring +merge

theorem flight_zero : flight s g z 0 =
    ⟨R s z.1, V s g z, 0, sdir z.1, star s g z⟩ := by
  simp only [flight, trialR_zero, breeze_zero, elapsed_zero, sub_self, mul_zero,
    K.sin_zero, K.cos_zero, one_smul, zero_smul, neg_zero, turn_zero, add_zero, zero_add]

theorem plane_start (hs : s ≠ 0) (hd : srad z.1 ≠ 0) :
    (jetPlane s g z 0).1 = z.1 := by
  simp only [jetPlane, flight_zero, elapsed_zero, add_zero, vec, t_zero, Flight.radius, R]
  rw [mul_div_cancel₀ _ hs, add_sub_cancel, ← space_d hd, ktx_ksp]

variable {s g z t}

theorem flight_duo (h : Duo (sdir z.1) (star s g z)) :
    Duo (flight s g z t).d (flight s g z t).u :=
  (h.travel _).rot _

structure PlaneAt (s : K) (g : Background K) (z : Phase K) (t : K) : Prop where
  pos : 0 < (flight s g z t).radius s
  duo : Duo (flight s g z t).d (flight s g z t).u

namespace PlaneAt

variable (h : PlaneAt s g z t)
include h

theorem rad : srad (jetPlane s g z t).1 = (flight s g z t).radius s := by
  rw [srad, plane_space, smul_dotProduct, dotProduct_smul, h.duo.dd,
    smul_eq_mul, smul_eq_mul, mul_one, ← pow_two, K.sqrt_sq h.pos.le]

theorem dir : sdir (jetPlane s g z t).1 = (flight s g z t).d := by
  rw [sdir, h.rad, plane_space, inv_smul_smul₀ h.pos.ne']

theorem ang : n s (jetPlane s g z t).1 = trialN s g z (elapsed s g z t) := by
  rw [n, h.dir, plane_time, flight, trialN_write]
  simp only [← turn_add, φ]
  congr 1
  kring +merge

end PlaneAt

theorem T_center (q : KV 4) (c : K) : T (q - vec c 0) = T q - c := by
  rw [T, T, Pi.sub_apply, vec, ktx_zero]
  kring +merge [sqrt27_ne]

end

section

def timePhase [Zoom] (c : K) : Phase K := (vec c 0, 0)

variable [Overcast]
variable {A : [Drop] → Type}
    [∀ [Drop], AddCommGroup A] [∀ [Drop], Module K A]
    [∀ [Drop], Prices A] [∀ [Drop], Arcs A] [∀ [Drop], Cart A]
  {w : Spot A} {s c r : HK}
  {g : [Drop] → Background K}
  {z : [Drop] → A → Phase K}
  {a b t : [Drop] → A → K}

/-- A launch jet on which the basic dimensionless quantities are
bounded (c is an origin for T; its value doesn't matter). -/
structure Pilot (w : Spot A) (c s : HK) (g : [Drop] → Background K)
    (z : [Drop] → A → Phase K) : Prop where
  small : s ≺ᶜ 1
  time : Tame w (fun y => T (z y).1 - c)
  rad : Tame w (fun y => R s (z y).1)
  rate : Tame w (fun y => V s g (z y))
  dir : Tame w (fun y => sdir (z y).1)
  heading : Tame w (fun y => star s g (z y))
  basis : Local w.x (fun y => Duo (sdir (z y).1) (star s g (z y)))

variable [GenericTheory] [ArcTheory] [ElemTheory]

theorem Like.coshZ (h : Like w r a b) :
    Like w r (fun y => cosh (a y)) (fun y => cosh (b y)) :=
  (h.exp.add h.neg.exp).half

theorem Like.sinhZ (h : Like w r a b) :
    Like w r (fun y => sinh (a y)) (fun y => sinh (b y)) :=
  (h.exp.sub h.neg.exp).half

namespace Pilot

variable (h : Pilot w c s g z)
include h

omit [ElemTheory] in
theorem pitchT : Tame w (fun y => pitch s g (z y)) := by
  simp only [pitch_write]
  exact (((h.dir.like s).axial3.dot (h.heading.like s)).neg).fstT

theorem trialR_like (p : Like w r a b) :
    Like w r (fun y => trialR s g (z y) (a y)) (fun y => trialR s g (z y) (b y)) :=
  let q := h.pitchT.like r
  (q.add (((h.rad.like r).sub q).mul p.coshZ)).add ((h.rate.like r).mul p.sinhZ)

theorem breeze_like (p : Like w r a b) :
    Like w r (fun y => breeze s g (z y) (a y)) (fun y => breeze s g (z y) (b y)) :=
  (((h.rad.like r).sub (h.pitchT.like r)).mul p.sinhZ).add ((h.rate.like r).mul p.coshZ)

theorem trialN_like (p : Like w r a b) :
    Like w r (fun y => trialN s g (z y) (a y)) (fun y => trialN s g (z y) (b y)) := by
  simp only [trialN_write]
  refine Like.rotateShift (-(s / 3 * c)) ?_
    ((p.trig.1.smul (h.dir.like r)).add (p.trig.2.smul (h.heading.like r)))
  simp only [φ, ← neg_mul, ← mul_sub]
  exact (Like.constK s h.small.bound).third.neg.mul (h.time.like r)

variable (p : Tame w t)
include p

theorem elapsed_like : Like w s (fun y => elapsed s g (z y) (t y)) t := by
  have S : Like w s (fun _ => s) (fun _ => 0) :=
    (Split.self h.small.bound).constant h.small.bound
  have k := (((h.rad.like s).sub (h.pitchT.like s)).mul (p.like s)).sub
    ((h.breeze_like (p.like s)).sub (h.rate.like s))
  refine ((p.like s).add ((Like.two.mul S).third.mul k)).congrRight ?_
  simp

theorem flyer : Flyer w s (fun y => flight s g (z y) (t y)) := by
  have T := h.elapsed_like p
  have R := h.trialR_like (p.like s)
  have D := h.dir.like s
  have U := h.heading.like s
  have A := (Like.constK s h.small.bound).third.mul T
  refine ⟨h.small, R.fstT, (h.breeze_like (p.like s)).fstT,
    (Like.two.third.mul ((h.rad.like s).sub R)).fstT,
    (A.rotate ((T.trig.1.smul D).add (T.trig.2.smul U))).fstT,
    (A.rotate ((T.trig.2.neg.smul D).add (T.trig.1.smul U))).fstT, ?_⟩
  hereof [h.basis]
  exact fun _ k => ⟨(flight_duo k).dd, (flight_duo k).de⟩

theorem atPlane : Local w.x (fun y => PlaneAt s g (z y) (t y)) := by
  have f := h.flyer p
  hereof [h.basis, f.r₁.like.fstT.pos (by cost [f.band_r])]
  exact fun _ k l => ⟨l, flight_duo k⟩

theorem radial :
    srad (jetPlane s g (z w.x) (t w.x)).1 - 3 ≺ᶜ 1 := by
  cost! [(h.flyer p).band_r, (h.atPlane p).self.mono fun k => k.rad]

theorem shell : Fell ((jetPlane s g (z w.x) (t w.x)).1 ∈ band) := by
  change Fell (|srad (jetPlane s g (z w.x) (t w.x)).1 - 3| ≤ 0.01)
  cost [h.radial p]

theorem tame :
    Tame w (fun y => jetPlane s g (z y) (t y) - timePhase c) := by
  have f := h.flyer p
  have D := f.r₁.like.fstT.smulL f.d
  have T := Like.sqrt27.mul ((h.time.like s).add (h.elapsed_like p))
  refine ((T.tx (D.like s)).fstT.pair f.p_like.fstT).congr (.of_forall ?_)
  intro _ y
  rw [jetPlane, timePhase, Prod.mk_sub_mk, vec, vec, ← ktx_sub, sub_zero, sub_zero,
    ← mul_sub, sub_add_eq_add_sub]

end Pilot

variable {x y : [Drop] → A → KV 4}

omit [ElemTheory] in
theorem Like.spatial (h : Like w r (fun z => x z - vec c 0) (fun z => y z - vec c 0)) :
    Like w r (fun z => ksp (x z)) (fun z => ksp (y z)) := by
  simpa only [ksp_sub, vec, ksp_ktx, sub_zero] using h.sp

/-- Once the launch data are under control, postprocessing angular
and radial errors needs only accuracy of the position compared
to the explicit trial. -/
structure Lock (w : Spot A) (c s : HK) (g : [Drop] → Background K)
    (z : [Drop] → A → Phase K) (t : [Drop] → A → K) (r : HK) : Prop where
  pilot : Pilot w c s g z
  headings : Like w s (fun y => star s g (z y)) (fun y => star 0 g (z y))
  nz : Fell (s ≠ 0)
  clock : Tame w t
  shell : Fell ((sail g (z w.x) (t w.x)).1 ∈ band)
  lower : s^2 ≲ᶜ r
  upper : r ≲ᶜ 1
  diff : Tiny w r (fun y => (sail g (z y) (t y)).1 - (jetPlane s g (z y) (t y)).1)

namespace Lock

variable (h : Lock w c s g z t r)
include h

theorem coords_like :
    Like w r (fun y => (sail g (z y) (t y)).1 - vec c 0)
      (fun y => (jetPlane s g (z y) (t y)).1 - vec c 0) :=
  Like.of_right h.upper (h.pilot.tame h.clock).fst
    (by simp only [sub_sub_sub_cancel_right]; exact h.diff)

theorem view :
    View w r (fun y => (sail g (z y) (t y)).1)
      (fun y => (jetPlane s g (z y) (t y)).1) :=
  ⟨h.coords_like.spatial, h.shell, h.pilot.shell h.clock⟩

theorem tau_like :
    Like w r (fun y => tau g (z y) (t y)) (fun y => elapsed s g (z y) (t y)) := by
  have a := h.coords_like.time.sub (h.pilot.time.like r)
  simpa only [tau, T_center, sub_sub_sub_cancel_right, plane_time, add_sub_cancel_left] using a

theorem tau_err {p : HK} (a : r ≲ᶜ p) (b : s ≲ᶜ p) :
    Like w p (fun y => tau g (z y) (t y)) t :=
  (h.tau_like.mono a).trans ((h.pilot.elapsed_like h.clock).mono b)

theorem angle :
    Like w r (fun y => n s (sail g (z y) (t y)).1)
      (fun y => trialN s g (z y) (tau g (z y) (t y))) := by
  have a := h.coords_like.time
  simp only [T_center] at a
  refine Like.trans ?_ (h.pilot.trialN_like h.tau_like.symm)
  refine (h.view.angle s c h.pilot.small.bound a).congr (.of_forall fun _ => rfl) ?_
  hereof [h.pilot.atPlane h.clock]
  exact fun _ p => p.ang

omit [ElemTheory] [GenericTheory] [ArcTheory] [∀ [Drop], Cart A] in
theorem rates : r ≲ᶜ r / s ∧ s ≲ᶜ r / s := by cost [h.nz, h.pilot.small, h.lower]

theorem rad_trial :
    Tiny w (r / s) (fun y => R s (sail g (z y) (t y)).1 - trialR s g (z y) (t y)) := by
  have m : Tiny w (1 / s) (fun _ => s⁻¹) := .const (by simp only [Cart.size_k]; cost [])
  refine ((m.smul h.view.rad.diff).mono (by cost [])).congr ?_
  hereof [h.pilot.atPlane h.clock, Local.of_fell h.nz]
  intro _ y p nz
  rw [p.rad, Flight.radius, R]
  simp only [flight]
  kring +merge [nz]

theorem n_error : Tiny w r (fun y => errN s g (z y) (t y)) :=
  h.angle.diff

theorem r_error : Tiny w (r / s) (fun y => errR s g (z y) (t y)) := by
  have a := h.pilot.trialR_like (h.tau_err h.rates.1 h.rates.2)
  refine (h.rad_trial.sub a.diff).congr (.of_forall fun _ => ?_)
  rw [errR, sub_sub_sub_cancel_right]

theorem fixed_r : Tiny w (r / s) (fun y => errFixedR s g (z y) (t y)) := by
  have c₁ : Like w s (fun y => pitch s g (z y)) (fun y => pitch 0 g (z y)) := by
    simp only [pitch_write]
    exact ((h.pilot.dir.like s).axial3.dot h.headings).neg
  have t₁ := h.clock.like s
  have a : Like w s (fun y => trialR s g (z y) (t y))
      (fun y => fixedR s g (z y) (t y)) :=
    (c₁.add (((h.pilot.rad.like s).sub c₁).mul t₁.coshZ)).add
      ((h.pilot.rate.like s).mul t₁.sinhZ)
  refine (h.rad_trial.add (a.diff.mono h.rates.2)).congr (.of_forall fun _ => ?_)
  rw [errFixedR, sub_add_sub_cancel]

theorem fixed_n : Tiny w (r / s) (fun y => errFixedN g (z y) (t y)) := by
  have m : Like w s (fun y => sdir (jetPlane s g (z y) (t y)).1)
      (fun y => trialN 0 g (z y) (t y)) := by
    have S : Like w s (fun _ => s) (fun _ => 0) :=
      (Split.self h.pilot.small.bound).constant h.pilot.small.bound
    have e := h.pilot.elapsed_like h.clock
    refine ((S.third.mul e).rotate ((e.trig.1.smul (h.pilot.dir.like s)).add
      (e.trig.2.smul h.headings))).congr ?_ (.of_forall ?_)
    · hereof [h.pilot.atPlane h.clock]
      exact fun _ p => p.dir.symm
    · intro _ y
      simp only [trialN_write, φ, zero_div, zero_mul, neg_zero]
  exact ((h.view.dir.mono h.rates.1).trans (m.mono h.rates.2)).diff

end Lock

end

/-!
## Tangents to flight and flow
-/

section
open scoped KArith.Vector

variable [Zoom]

namespace Calc

variable {A : Type} [Add A] [SMul K A]
  {x v : A} {a b c : A → K} {a' b' c' : K}
  {u : A → KV 3} {u' : KV 3}
  {X : A → KV 4} {X' : KV 4}

@[scoped zdiff] theorem tx (h : HasDifZ a x v a') (k : HasDifZ u x v u') :
    HasDifZ (fun z => ktx (a z) (u z)) x v (ktx a' u') :=
  ZDiff.dif_cons h k

@[scoped zdiff] theorem sp (h : HasDifZ X x v X') :
    HasDifZ (fun z => ksp (X z)) x v (ksp X') :=
  hasDifZ_pi_iff.mpr fun i => h.apply i.succ

@[scoped zdiff] theorem three
    (p : HasDifZ a x v a') (q : HasDifZ b x v b') (r : HasDifZ c x v c') :
    HasDifZ (fun z => vec3 (a z) (b z) (c z)) x v (vec3 a' b' c') := by
  refine hasDifZ_pi_iff.mpr ?_
  intro i
  fin_cases i
  · exact p
  · exact q
  · exact r

@[scoped zdiff] theorem axial3 (h : HasDifZ u x v u') :
    HasDifZ (fun z => axial (u z)) x v (axial u') :=
  three (h.apply 1).neg (h.apply 0) (.const _)

@[scoped zdiff] theorem time (h : HasDifZ X x v X') :
    HasDifZ (fun z => T (X z)) x v (T X') := by
  unfold T
  zdiff [h]

@[scoped zdiff] theorem velocity (h : HasDifZ a x v a') (k : HasDifZ u x v u') :
    HasDifZ (fun z => vec (a z) (u z)) x v (vec a' u') := by
  unfold vec
  zdiff [h, k]
  rw [zero_mul, zero_add]

variable [ElemTheory]

@[scoped zdiff] theorem rotate (p : HasDifZ a x v a') (h : HasDifZ u x v u') :
    HasDifZ (fun z => turn (a z) (u z)) x v
      (turn (a x) u' + a' • axial (turn (a x) (u x))) := by
  simp only [turn_write, axial]
  zdiff [p, h]
  apply ext3
  all_goals
    simp only [Pi.add_apply, Pi.smul_apply, vec3_0, vec3_1, vec3_2]
    kring +merge

@[scoped zdiff] theorem rad (h : HasDifZ X x v X') (p : srad (X x) ≠ 0) :
    HasDifZ (fun z => srad (X z)) x v (dr (X x) ⬝ᵥ X') := by
  unfold srad
  zdiff [h]
  · rw [dr_dot, sdir, smul_dotProduct, dotProduct_comm]
    unfold srad at *
    kring +merge
  · rw [← radial_sq]
    exact sq_pos_of_ne_zero p

@[scoped zdiff] theorem dir (h : HasDifZ X x v X') (p : srad (X x) ≠ 0) :
    HasDifZ (fun z => sdir (X z)) x v
      ((srad (X x))⁻¹ • (ksp X' - (dr (X x) ⬝ᵥ X') • sdir (X x))) := by
  unfold sdir
  zdiff [h]
  · rw [div_eq_mul_inv, ← inv_pow]; kmodule K
  all_goals exact p

theorem angular (s : K) (h : HasDifZ X x v X') (p : srad (X x) ≠ 0) :
    HasDifZ (fun z => n s (X z)) x v (dn s (X x) X') := by
  unfold n
  zdiff [h]
  · rw [turn_smul, turn_subv, turn_smul, dn, n]
    kmodule K
  · exact p

theorem quad (s k : K) (w : KV 3) {q : KV 4} (b : KV 4)
    (p : srad q ≠ 0) (m : srad q - 2 ≠ 0) :
    HasDifZ (fun z => quadratic s (srad z) (sdir z) k w) q b
      (-2 * (force s (srad q) (sdir q) k w ⬝ᵥ ksp b)) := by
  unfold quadratic
  zdiff
  · simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, force, dotProduct_zero,
      axial_smul, axial_sub, add_dotProduct, sub_dotProduct, smul_dotProduct, neg_dotProduct, dr_dot]
    kring +merge [p, m, axial_skew (ksp b) w, dotProduct_comm (ksp b) w]
  · exact p
  · exact p
  · exact m
  · exact pow_ne_zero _ p

end Calc

open Filter
open scoped Calc

def push (g : Background K) (q v : KV 4) : KV 4 :=
  fun i => -Geod.bil (difZ g q (Pi.single i 1)) v v / 2

theorem ham_write (g : Background K) (z : Phase K) :
    ham g z = (vel g z, push g z.1 (vel g z)) := rfl

theorem model_push [ArcTheory] [ElemTheory] (s k : K) (w : KV 3) {q : KV 4} (h : HolAt (model s) q)
    (p : ∀ᶠ z in nhdsZ q, srad z ≠ 0) (m : srad q - 2 ≠ 0) :
    push (model s) q (vec k w) = ktx 0 (force s (srad q) (sdir q) k w) := by
  let v := vec k w
  let f := force s (srad q) (sdir q) k w
  funext i
  let b : KV 4 := Pi.single i 1
  have e : difZ (fun z => Geod.bil (model s z) v v) q b =
      Geod.bil (difZ (model s) q b) v v := by
    unfold Geod.bil
    zdiff [h]
    rw [zero_dotProduct, Matrix.mulVec_zero, zero_add, add_zero]
  have p0 := of_eventually_nhdsZ p
  rw [((Calc.quad s k w b p0 m).congr
    (p.mono fun z hz => (model_quad s k w hz).symm)).difZ] at e
  have bdot : f ⬝ᵥ ksp b = ktx 0 f i := by
    simpa only [ktx_zero, ksp_ktx, zero_mul, zero_add, b, dotProduct_single, mul_one] using
      (dot_space (ktx 0 f) b).symm
  change -2 * (f ⬝ᵥ ksp b) = _ at e
  change -Geod.bil (difZ (model s) q b) v v / 2 = ktx 0 f i
  rw [← e, bdot]
  kring +merge

variable [ElemTheory]
variable (s : K) (g : Background K) (z : Phase K) {t : K}

theorem flight_rates (p : ExpOK t) (q : ExpOK (-t)) :
    HasDifZ (fun r => (flight s g z r).R) t 1 (flight s g z t).b ∧
    HasDifZ (fun r => (flight s g z r).b) t 1
      ((flight s g z t).R - (flight s g z t).c) := by
  rw [flight_pitch]
  simp only [flight, trialR, breeze, cosh, sinh]
  constructor
  · zdiff
    · kring +merge
    · exact p
    · exact q
  · zdiff
    · kring +merge
    · exact p
    · exact q

theorem elapsed_dif (p : ExpOK t) (q : ExpOK (-t)) :
    HasDifZ (elapsed s g z) t 1 ((flight s g z t).k s) := by
  have b := (flight_rates s g z p q).2
  rw [flight_pitch] at b
  simp only [flight] at b
  simp only [Flight.k, flight]
  unfold elapsed
  zdiff [b]
  kring +merge

theorem flight_directions (p : ExpOK t) (q : ExpOK (-t)) :
    HasDifZ (fun r => (flight s g z r).d) t 1 ((flight s g z t).dDot s) ∧
    HasDifZ (fun r => (flight s g z r).u) t 1 ((flight s g z t).uDot s) := by
  have h := elapsed_dif s g z p q
  rw [Flight.dDot, Flight.uDot]
  generalize (flight s g z t).k s = k at *
  simp only [flight]
  constructor <;> zdiff [h]
  all_goals
    simp only [smul_zero, add_zero, turn_addv, turn_smul]
    kmodule K

theorem flight_kappa (p : ExpOK t) (q : ExpOK (-t)) :
    HasDifZ (fun r => (flight s g z r).κ) t 1 (-2 / 3 * (flight s g z t).b) := by
  have h := (flight_rates s g z p q).1
  simp only [flight] at *
  zdiff [h]
  kring +merge

/-- Derivative in the affine parameter. The explicit formula for
jetTangent means we can check the trial's residual, even through
jets, by algebra. -/
theorem plane_tangent (p : ExpOK t) (q : ExpOK (-t)) :
    HasDifZ (jetPlane s g z) t 1 (jetTangent s g z t) := by
  obtain ⟨r, b⟩ := flight_rates s g z p q
  obtain ⟨d, u⟩ := flight_directions s g z p q
  unfold jetPlane
  simp only [jetTangent, Flight.vel4, Flight.radius, Flight.v]
  refine HasDifZ.pair ?_ ?_
  · zdiff [elapsed_dif s g z p q, r, d]
    rw [zero_add, Flight.dDot]
    exact congrArg _ (by kmodule K)
  · simp only [Flight.p, flight_pitch]
    zdiff [r, b, d, u, flight_kappa s g z p q]
    refine congrArg₂ ktx ?_ ?_
    · kring +merge
    · rw [Flight.pDot]
      kmodule K

end

/-!
## Residuals relative to the trial orbit

To compare Hamilton's vector field with the trial, work mostly
in the metric, not dual metric. Use exact model formulas through
jets of bounded directions; charge separately the spike error
(and its jets) in metric and gradient.

`Trails` is an instantaneous comparison: given a pilot jet, and
the actual phase within some tolerance, the velocity fits to this
tolerance too (paying for metric error at the actual position),
while force additionally pays for the spike through the required
derivatives.
-/

section

variable [Overcast] {m s E : HK} {g : [Drop] → Background K}

variable {A : [Drop] → Type}
    [∀ [Drop], AddCommGroup A] [∀ [Drop], Module K A]
    [∀ [Drop], Prices A] [∀ [Drop], Arcs A] [∀ [Drop], Cart A]
    {w : Spot A}
    {X Y : [Drop] → A → K4}
    {r b d : HK}

/-- Payment for the metric discrepancy through given jets. -/
structure Paid (w : Spot A) (m s E : HK) (g : [Drop] → Background K)
    (X : [Drop] → A → K4) (r : HK) : Prop
    extends Port m s E g (X w.x) where
  flex : Flex w 1 X
  lo : s^2 ≲ᶜ r
  hi : r ≲ᶜ 1
  pay : Tiny w r (fun y => g (X y) - model s (X y))

/-- Payment for the gradient discrepancy. This one might be unbounded. -/
def Fee (w : Spot A) (s : HK) (g : [Drop] → Background K) (X : [Drop] → A → K4)
    (b : HK) : Prop :=
  ∀ i : Fin 4, Tiny w b (fun y => difZ (g - model s) (X y) (Pi.single i 1))

omit [∀ [Drop], Cart A] in
theorem Paid.mono (p : Paid w m s E g X r) (h : r ≲ᶜ b) (k : b ≲ᶜ 1) :
    Paid w m s E g X b :=
  ⟨p.toPort, p.flex, p.lo.trans h, k, p.pay.mono h⟩

omit [∀ [Drop], Cart A] in
theorem Fee.mono (h : Fee w s g X r) (k : r ≲ᶜ b) : Fee w s g X b :=
  fun i => (h i).mono k

variable [GenericTheory] [ArcTheory] [ElemTheory]

namespace Paid

variable (p : Paid w m s E g X r)
include p

omit [ElemTheory] in
theorem view : View w r X X :=
  (p.flex.sp p.band).view p.band r

theorem modelLike : Like w r (fun y => g (X y)) (fun y => model s (X y)) :=
  .of_right p.hi (p.view.lin p.sm.bound).fstT p.pay

theorem inv_like : Like w r (fun y => (g (X y))⁻¹) (fun y => (g (X y))⁻¹) :=
  (p.modelLike.fstT.like r).mi p.invertible p.invertible

theorem unit : Local w.x (fun y => IsUnit (g (X y)).det) := by
  hereof [p.modelLike.det.fstT.nz p.invertible]
  exact fun _ => isUnit_iff_ne_zero.mpr

theorem sees : Local w.x (fun y => srad (X y) ≠ 0) :=
  p.view.rad.fstT.nz p.shifted

end Paid

variable {v : [Drop] → A → K4} {x : [Drop] → K4}

omit [ElemTheory] in
theorem Port.view0 (p : Port m s E g x) (r : HK) :
    View (.atPt x) r (fun y => y) (fun y => y) :=
  let f : Flex (.atPt x) 1 (fun y => y) := .of_pt (.of_forall HolAt.id)
  (f.sp p.band).view p.band r

theorem Port.radHol (p : Port m s E g x) : Fell (HolAt srad x) :=
  (p.view0 s).rad.fstT.hol

omit [GenericTheory] [ElemTheory] in
theorem Local.pull {P : [Drop] → K4 → Prop}
    (h : Local (X w.x) P) (f : Flex w d X) :
    Local w.x (fun y => P (X y)) :=
  (Fell.and h f.hol).mono fun t => t.2.contAtZ.tendsto.eventually t.1

theorem Paid.modelPush (p : Paid w m s E g X r) (v : [Drop] → A → K4) :
    Local w.x (fun y => push (model s) (X y) (v y) = ktx 0
      (force s (srad (X y)) (sdir (X y)) (T (v y)) (ksp (v y)))) := by
  have m : Local (X w.x) (HolAt (model s)) := (p.lin 0).hol.mono fun t => t.eventually
  have nz := (p.view0 r).rad.fstT.nz p.shifted
  have b := (p.view.rad.sub .two).fstT.nz (band_shift p.band)
  hereof [m.pull p.flex, nz.again.pull p.flex, b]
  intro _ y m n b
  rw [← model_push s _ _ m n b, vec_eq]

omit [ElemTheory] in
theorem Tiny.bil {i : ℕ} {a : [Drop] → A → KMat i i} {u v : [Drop] → A → KV i}
    (h : Tiny w b a) (j : Tame w u) (k : Tame w v) :
    Tiny w b (fun y => u y ⬝ᵥ (a y *ᵥ v y)) := by
  simp only [Matrix.mulVec, dotProduct]
  apply Tiny.sums
  intro m
  refine Tiny.smulL (j.apply m) (Tiny.sums ?_)
  intro n
  exact ((Tiny.apply (b := fun y => (a y : Fin _ → _)) h m).apply n).smulR (k.apply n)

theorem Paid.forcePay (p : Paid w m s E g X r) (k : Fee w s g X b) (h : Tame w v) :
    Tiny w b (fun y => push g (X y) (v y) - push (model s) (X y) (v y)) := by
  apply Tiny.pi
  intro i
  refine ((Tiny.constK (-1 / 2) (by cost [])).smulL ((k i).bil h h)).congr ?_
  have hg : Local (X w.x) (HolAt g) := p.hol.mono fun t => t.eventually
  have hm : Local (X w.x) (HolAt (model s)) := (p.lin 0).hol.mono fun t => t.eventually
  hereof [hg.pull p.flex, hm.pull p.flex]
  intro _ y G H
  simp only [Pi.sub_apply, push, Geod.bil]
  rw [show g - model s = fun z => g z - model s z from rfl, G.difZ_sub H,
    Matrix.sub_mulVec, dotProduct_sub]
  kring +merge

theorem View.forceLike {v' : [Drop] → A → K4} (p : View w r X Y)
    (k : Like w r v v') (hs : s ≲ᶜ 1) :
    Like w r (fun y => force s (srad (X y)) (sdir (X y)) (T (v y)) (ksp (v y)))
      (fun y => force s (srad (Y y)) (sdir (Y y)) (T (v' y)) (ksp (v' y))) := by
  have a := band_rad p.here
  have b := band_rad p.there
  have c := band_shift p.here
  have d := band_shift p.there
  have R := p.rad
  have D := p.dir
  have e := D.dot k.sp
  have B := R.sub .two
  have A := (Like.constK 27 (by cost [])).div (R.pow 2) (by cost [a]) (by cost [b])
  have C := (e.pow 2).div (B.pow 2) (by cost [c]) (by cost [d])
  have M := ((Like.two.div B c d).mul e).div R a b
  have J := (Like.constK 9 (by cost [])).div (R.pow 3) (by cost [a]) (by cost [b])
  have first := ((A.mul (k.time.pow 2)).add C).smul D
  have second := M.smul (k.sp.sub (e.smul D))
  have last := k.sp.axial3.neg.sub ((Like.three.mul (D.axial3.dot k.sp)).smul D)
  exact (first.sub second).add ((((Like.constK s hs).mul J).mul k.time).smul last)

variable {z a : [Drop] → A → Phase K} {t : [Drop] → A → K} {c : HK}

local notation "B[" y "]" => jetPlane s g (z y) (t y)
local notation "D[" y "]" => jetTangent s g (z y) (t y)

namespace Pilot

variable (p : Pilot w c s g z) (h : Tame w t)
include p h

theorem velocity : Tame w (fun y => D[y].1) :=
  (p.flyer h).vel₁.fstT

theorem tangent : Tame w (fun y => D[y]) :=
  (p.velocity h).pair (Like.zero.tx (p.flyer h).bend).fstT

/-- Momentum-velocity identity on the trial, to second order. -/
theorem dual :
    Like w (s^2) (fun y => -(model s B[y].1 *ᵥ D[y].1)) (fun y => B[y].2) := by
  refine (p.flyer h).moment_like.congr ?_ (.of_forall fun _ => rfl)
  hereof [p.atPlane h]
  intro _ y H
  have n := H.rad.symm ▸ H.pos
  symm
  change -(model s _ *ᵥ vec _ _) = _
  rw [model_moment _ _ _ n.ne', H.rad, H.dir]

theorem bend :
    Like w (s^2) (fun y => D[y].2)
      (fun y => ktx 0 (force s (srad B[y].1) (sdir B[y].1) (T D[y].1) (ksp D[y].1))) := by
  refine (Like.zero.tx (p.flyer h).bend).congr (.of_forall fun _ => rfl) ?_
  hereof [p.atPlane h]
  intro _ y H
  simp only [H.rad, H.dir, jetTangent, Flight.vel4, vec_time]
  rw [vec, ksp_ktx]

end Pilot

/-- An actual phase close to the pilot's trial phase at given jets;
actual metric f need not be the metric g of the launch. -/
structure Trails (w : Spot A) (c m s E : HK) (g f : [Drop] → Background K)
    (z : [Drop] → A → Phase K) (t : [Drop] → A → K) (a : [Drop] → A → Phase K)
    (r : HK) : Prop where
  pilot : Pilot w c s g z
  clock : Tame w t
  paid : Paid w m s E f (fun y => (a y).1) r
  diff : Tiny w r (fun y => a y - jetPlane s g (z y) (t y))

namespace Trails

variable {f : [Drop] → Background K}
    (p : Trails w c m s E g f z t a r)
include p

theorem matchJet :
    Like w r (fun y => a y - timePhase c) (fun y => B[y] - timePhase c) :=
  .of_right p.paid.hi (p.pilot.tame p.clock)
    (by simp only [sub_sub_sub_cancel_right]; exact p.diff)

theorem view :
    View w r (fun y => (a y).1) (fun y => B[y].1) :=
  ⟨p.matchJet.fst.spatial, p.paid.band, p.pilot.shell p.clock⟩

theorem momentum : Like w r (fun y => (a y).2) (fun y => B[y].2) := by
  simpa only [timePhase, Prod.snd_sub, sub_zero] using p.matchJet.snd

theorem velocity : Like w r (fun y => vel f (a y)) (fun y => D[y].1) := by
  have metric := p.paid.modelLike.trans (p.view.lin p.paid.sm.bound)
  have comp := (metric.mv ((p.pilot.velocity p.clock).like r)).neg
  have mom := comp.trans ((p.pilot.dual p.clock).mono p.paid.lo)
  refine (p.paid.inv_like.mv (p.momentum.trans mom.symm)).neg.congr
    (.of_forall fun _ => rfl) ?_
  hereof [p.paid.unit]
  intro _ y u
  rw [Matrix.mulVec_neg, neg_neg, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ u, Matrix.one_mulVec]

theorem residual (fee : Fee w s f (fun y => (a y).1) b) (le : r ≲ᶜ b) :
    Tiny w b (fun y => ham f (a y) - D[y]) := by
  let v := p.velocity
  refine (v.diff.mono le).pair ?_
  have pushLike : Like w r
      (fun y => push (model s) (a y).1 (vel f (a y))) (fun y => D[y].2) := by
    refine Like.trans ?_ ((p.pilot.bend p.clock).symm.mono p.paid.lo)
    refine (Like.zero.tx (p.view.forceLike v p.paid.sm.bound)).congr ?_ (.of_forall fun _ => rfl)
    hereof [p.paid.modelPush (fun y => vel f (a y))]
    exact fun _ h => h.symm
  have h := (p.paid.forcePay fee v.fstT).add (pushLike.diff.mono le)
  simpa only [sub_add_sub_cancel] using! h

end Trails

namespace Flex

variable (h : Flex w 1 X) (p : Port m s E g (X w.x))
include h p

theorem paid0 (n : w.dirs.length = 0) : Paid w m s E g X (m^1998) := by
  refine ⟨p, h, by cost [p.s0], by cost [p.small], ?_⟩
  exact h.post (.of_forall one_ne_zero) (q := g - model s) (by
    intro j l
    obtain rfl : j = 0 := by omega
    exact p.err0)

theorem paid_polar (n : w.dirs.length ≤ 2) (hx : Fell (0.09 ≤ |X w.x 3|)) :
    Paid w m s E g X (s^2) :=
  ⟨p, h, .refl _, by cost [p.sm],
    h.post (.of_forall one_ne_zero) (q := g - model s)
      (fun _ l => p.polar hx (l.trans n))⟩

omit [ElemTheory] p in
theorem fee (k : ∀ j ≤ w.dirs.length, Grade (j + 1) (X w.x) 1 b (g - model s)) :
    Fee w s g X b :=
  fun i => h.post (.of_forall one_ne_zero)
    (q := fun y => difZ (g - model s) y (Pi.single i 1))
    (fun j l => (k j l).dir (Like.single (w := w) (s := s) i).fstT.bound)

theorem fee_polar (n : w.dirs.length ≤ 1) (hx : Fell (0.09 ≤ |X w.x 3|)) :
    Fee w s g X (s^2) :=
  h.fee fun _ l => p.polar hx (Nat.succ_le_succ (l.trans n))

theorem fee0 (n : w.dirs.length = 0) : Fee w s g X (mist m (X w.x)) :=
  h.fee (by intro j l; obtain rfl : j = 0 := (by omega); exact p.err1)

theorem fee_clear (n : w.dirs.length = 0) (hx : Fell (clear s (X w.x))) :
    Fee w s g X (s * E) :=
  h.fee (by intro j l; obtain rfl : j = 0 := (by omega); exact p.clear1 hx)

theorem paid_clear (n : w.dirs.length ≤ 1) (hx : Fell (clear s (X w.x))) :
    Paid w m s E g X (s * E) := by
  refine ⟨p, h, by cost [p.s0, p.e0], by cost [p.s0, p.e0],
    h.post (.of_forall one_ne_zero) (q := g - model s) ?_⟩
  intro j l
  rcases show j = 0 ∨ j = 1 by omega with rfl|rfl
  · exact p.err0.mono (by cost [p.s0, p.e0])
  · exact p.clear1 hx

end Flex

namespace Flex

variable (h : Flex w d X) (p : Port m s E g (X w.x))
include h p

theorem paid_d (n : w.dirs.length ≤ 1) (pd : Fell (d ≠ 0)) (bd : d ≲ᶜ 1)
    (a : m^1998 ≲ᶜ r) (c : d * mist m (X w.x) ≲ᶜ r) (u : r ≲ᶜ 1) :
    Paid w m s E g X r := by
  refine ⟨p, h.mono bd, by cost [p.s0, a], u, h.post pd (q := g - model s) ?_⟩
  intro j l
  rcases show j = 0 ∨ j = 1 by omega with rfl|rfl
  · exact (p.err0.shrink bd).mono a
  · exact (p.err1.dilate d pd (by cost [])).mono (by simpa only [pow_one])

theorem fee_d (n : w.dirs.length ≤ 1) (pd : Fell (d ≠ 0)) (bd : d ≲ᶜ 1)
    (a : mist m (X w.x) ≲ᶜ b) (c : d * hail m (X w.x) ≲ᶜ b) :
    Fee w s g X b := by
  intro i
  refine h.post pd (q := fun y => difZ (g - model s) y (Pi.single i 1)) ?_
  have v := (Like.single (w := w) (s := s) i).fstT.bound
  intro j l
  rcases show j = 0 ∨ j = 1 by omega with rfl|rfl
  · exact ((p.err1.dir v).shrink bd).mono a
  · exact ((p.err2.dir v).dilate d pd (by cost [])).mono (by simpa only [pow_one])

end Flex

theorem Flex.paid1 (h : Flex w 1 X) (p : Port m s E g (X w.x))
    (n : w.dirs.length ≤ 1) : Paid w m s E g X (mist m (X w.x)) :=
  h.paid_d p n (.of_forall one_ne_zero) (.refl _) (by cost [p.pos])
    (by cost []) (p.mist_small.trans (by cost [p.small]))

end

/-!
## Launch comparison

Apply the instantaneous model at the launch, to solve for
angular speed from the null condition. As elsewhere, do this
also through allowed variations.
-/

section
open scoped KSize

variable [Zoom]

theorem dual_vel {g : Background K} {z : Phase K} (h : IsUnit (g z.1).det) :
    -(g z.1 *ᵥ vel g z) = z.2 := by
  rw [vel, Matrix.mulVec_neg, neg_neg, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ h, Matrix.one_mulVec]

theorem bil_vel {g : Background K} {z : Phase K} (h : IsUnit (g z.1).det) :
    bil (g z.1) (vel g z) (vel g z) = -2 * energy g z := by
  rw [bil, dotProduct_comm, ← neg_neg (g z.1 *ᵥ vel g z),
    dual_vel h, neg_dotProduct, energy]
  kring +merge

theorem velocity_bound [GenericTheory] {g : Background K} {z : Phase K}
    (h : (g z.1).det ≠ 0) (hx : 2 < srad z.1) (d : size (g z.1 - schwarz z.1) ≤ 0.01)
    (e : energy g z = 0) (p : pace g z = 1) :
    size (vel g z) ≤ 10 := by
  let v := vel g z
  have small : |bil (schwarz z.1) v v| ≤ 0.16 * size v^2 := by
    have n : bil (g z.1) v v = 0 := by rw [bil_vel (isUnit_iff_ne_zero.mpr h), e, mul_zero]
    rw [← abs_neg, ← zero_sub, ← n, bil, bil, ← dotProduct_sub, ← Matrix.sub_mulVec]
    refine (BigZ.abs_dotProduct_le_of_le le_rfl (BigZ.size_mulVec_le_of_le d le_rfl)).trans
      (le_of_eq ?_)
    rw [Fintype.card_fin, Nat.cast_ofNat]
    kring +merge
  have form : bil (schwarz z.1) v v =
      (v ⬝ᵥ v) + 2 / (srad z.1 - 2) * (dr z.1 ⬝ᵥ v)^2 - (2 - 2 / srad z.1) * 27 := by
    have t : v 0 = K.sqrt 27 := by
      rw [← t_zero v, show T v = 1 from p, mul_one]
    simp only [bil, schwarz, KerrK.square, Matrix.sub_mulVec, Matrix.add_mulVec,
      Matrix.one_mulVec, Matrix.smul_mulVec, dyad_apply, dotProduct_sub, dotProduct_add,
      dotProduct_smul, dotProduct_comm v (dr z.1), dotProduct_comm v dt, dt_dot, t]
    kring +merge [sqrt27_sq]
  have l : size v ≤ K.sqrt (v ⬝ᵥ v) :=
    size_vec (K.sqrt_nonneg _) (by rw [K.sq_sqrt (dot_nonneg v)])
  rw [form] at small
  change size v ≤ 10
  ksize [small, hx, l, dot_nonneg v]

/-- Velocity expressed with corotating tangent u (not normalized). -/
def launchVec (s : K) (g : Background K) (z : Phase K) (q : K) (u : KV 3) : KV 4 :=
  vec q ((s * V s g z) • sdir z.1 + srad z.1 • (u + (s / 3 * q) • axial (sdir z.1)))

def launchU (s : K) (g : Background K) (z : Phase K) : KV 3 :=
  rel s z.1 (vel g z)

theorem launch_vec {s : K} (g : Background K) (z : Phase K)
    (hs : s ≠ 0) (hx : srad z.1 ≠ 0) :
    launchVec s g z (pace g z) (launchU s g z) = vel g z := by
  rw [launchVec, launchU, rel, pace, V, φ, sub_add_cancel, smul_inv_smul₀ hx,
    mul_div_cancel₀ _ hs, add_sub_cancel, vec_eq]

/-- Dimensionless data at launch with arbitrary tangent. -/
def initial (s : K) (g : Background K) (z : Phase K) (u : KV 3) : Flight :=
  ⟨R s z.1, V s g z, 0, sdir z.1, u⟩

theorem initial_rad {s : K} (hs : s ≠ 0) (g : Background K) (z : Phase K) (u) :
    (initial s g z u).radius s = srad z.1 := by
  simp only [Flight.radius, initial, R, mul_div_cancel₀ _ hs, add_sub_cancel]

theorem initial_vec {s : K} (hs : s ≠ 0) (g : Background K) (z : Phase K) (u) :
    (initial s g z u).vel4 s = launchVec s g z 1 u := by
  simp only [Flight.vel4, Flight.v, initial_rad hs]
  simp only [launchVec, Flight.k, initial, mul_zero, mul_one, add_zero]

end

section

variable [Overcast] {m s E : HK} {g : [Drop] → Background K}

variable {A : [Drop] → Type}
    [∀ [Drop], AddCommGroup A] [∀ [Drop], Module K A]
    [∀ [Drop], Prices A] [∀ [Drop], Arcs A] [∀ [Drop], Cart A]

/-- Jet form of the launch conditions. -/
structure Launch (w : Spot A) (c m s E : HK) (g : [Drop] → Background K)
    (z : [Drop] → A → Phase K) (r : HK) : Prop where
  paid : Paid w m s E g (fun y => (z y).1) r
  small : r ≺ᶜ 1
  time : Tame w (fun y => T (z y).1 - c)
  momentum : Tame w (fun y => (z y).2)
  rad : Tame w (fun y => R s (z y).1)
  rate : Tame w (fun y => V s g (z y))
  pc : Tiny w 0 (fun y => pace g (z y) - 1)
  null : Tiny w 0 (fun y => energy g (z y))

variable [GenericTheory] [ArcTheory] [ElemTheory]
  {w : Spot A} {c r : HK} {z : [Drop] → A → Phase K}

namespace Launch

variable (l : Launch w c m s E g z r)
include l

theorem dir : Tame w (fun y => sdir (z y).1) := l.paid.view.dir.fstT

theorem velocity : Tame w (fun y => vel g (z y)) :=
  (l.paid.inv_like.mv (l.momentum.like r)).neg.fstT

theorem u : Tame w (fun y => launchU s g (z y)) :=
  (l.paid.view.rel3 (.constK s l.paid.sm.bound) (l.velocity.like r)).fstT

local notation "u[" y "]" => launchU s g (z y)
local notation "f[" y "]" => initial s g (z y) u[y]

theorem flyer : Flyer w s (fun y => f[y]) := by
  refine ⟨l.paid.sm, l.rad, l.rate, .zero, l.dir, l.u, ?_⟩
  hereof [l.paid.sees]
  exact fun _ h => ⟨dd h, (dotProduct_comm ..).trans (rel_dir s h _)⟩

theorem compare {j : [Drop] → A → KV 3} (h : Like w r (fun y => u[y]) j) :
    Like w r (fun y => vel g (z y)) (fun y => (initial s g (z y) (j y)).vel4 s) := by
  have P : Like w r (fun y => pace g (z y)) (fun _ => 1) :=
    .of_right l.paid.hi (.constK 1 (.refl _)) (l.pc.mono (by cost []))
  have S := Like.constK (w := w) (r := r) s l.paid.sm.bound
  have D := l.dir.like r
  have lv : Like w r (fun y => launchVec s g (z y) (pace g (z y)) u[y])
      (fun y => launchVec s g (z y) 1 (j y)) :=
    (Like.sqrt27.mul P).tx
      (((S.mul (l.rate.like r)).smul D).add
        (l.paid.view.rad.smul (h.add ((S.third.mul P).smul D.axial3))))
  refine lv.congr ?_ ?_
  · hereof [Local.of_fell l.paid.ne, l.paid.sees]
    exact fun _ n k => launch_vec _ _ n k
  · hereof [Local.of_fell l.paid.ne]
    exact fun _ n => (initial_vec n ..).symm

theorem unit_sq : Like w r (fun y => u[y] ⬝ᵥ u[y]) (fun _ => 1) := by
  have e : Like w r
      (fun y => bil (g (z y).1) (vel g (z y)) (vel g (z y))) (fun _ => 0) := by
    refine .of_right l.paid.hi .zero (((l.null.times (-2)).mono ?_).congr ?_)
    · cost []
    · hereof [l.paid.unit]
      intro _ y h
      rw [sub_zero, bil_vel h]; rfl
  have v := l.compare (l.u.like r)
  have model := v.dot (l.paid.modelLike.mv v)
  have a : Like w r (fun y => f[y].amp s * ((u[y] ⬝ᵥ u[y]) - 1)) (fun _ => 0) := by
    refine (l.flyer.quadratic_like.symm.mono l.paid.lo).trans (Like.trans ?_ e)
    refine model.symm.congr ?_ (.of_forall fun _ => rfl)
    hereof [Local.of_fell l.paid.ne, l.paid.sees]
    intro _ y n k
    rw [initial_rad n]
    exact model_quad _ _ _ k
  have t := l.flyer.amp₁.fstT
  have b := l.flyer.amp_low
  refine ((((t.like r).inv b b).mul a).add .one).congr ?_ (.of_forall ?_)
  · hereof [t.nz b]
    intro _ y k
    rw [inv_mul_cancel_left₀ k, sub_add_cancel]
  · intro _ y
    rw [mul_zero, zero_add]

theorem speed_one : Like w r (fun y => speed s g (z y)) (fun _ => 1) :=
  let d := l.unit_sq.diff.val
  (l.unit_sq.sqrt (by cost [d, l.small]) (.of_forall zero_lt_one)
    (by cost [d, l.small]) (.refl _)).congrRight fun _ => K.sqrt_one

theorem speed_low : 1 ≲ᶜ speed s g (z w.x) := by cost [l.speed_one.diff.val, l.small]

theorem normalize : Like w r (fun y => u[y]) (fun y => star s g (z y)) :=
  ((l.speed_one.inv l.speed_low (.refl _)).smul
    (l.u.like r)).symm.congrLeft (by simp)

theorem pilot : Pilot w c s g z := by
  refine ⟨l.paid.sm, l.time, l.rad, l.rate, l.dir, l.normalize.sndT, ?_⟩
  hereof [l.paid.sees, l.speed_one.fstT.nz l.speed_low]
  exact fun _ => duo_star

theorem heading :
    Like w s (fun y => star s g (z y)) (fun y => star 0 g (z y)) := by
  have P := l.paid
  have n := P.sm.bound
  have h := ((P.flex.sp P.band).view P.band s).rel3
    ((Split.self n).constant n) (l.velocity.like s)
  refine h.normalize l.speed_low ?_
  have low : 1 ≲ᶜ len (rel s (z w.x).1 (vel g (z w.x))) := l.speed_low
  have sq (t : HK) : Fell (len (rel t (z w.x).1 (vel g (z w.x)))^2 =
      rel t (z w.x).1 (vel g (z w.x)) ⬝ᵥ rel t (z w.x).1 (vel g (z w.x))) :=
    .of_forall (len_sq _)
  cost [low, (h.dot h).diff.val, P.sm, sq s, sq 0]

/-- Sharp phase discrepancy at the origin. -/
theorem origin : Tiny w r (fun y => z y - jetPlane s g (z y) 0) := by
  have start : Local w.x (fun y => (jetPlane s g (z y) 0).1 = (z y).1) := by
    hereof [l.paid.sees, Local.of_fell l.paid.ne]
    exact fun _ h n => plane_start s g _ n h
  refine Tiny.pair ((Tiny.zero).congr ?_) ?_
  · hereof [start]
    exact fun _ h => (sub_eq_zero.mpr h.symm).symm
  have a := (l.paid.modelLike.mv (l.compare l.normalize)).neg
  have m : Like w r (fun y => (z y).2) (fun y => (jetPlane s g (z y) 0).2) := by
    refine Like.trans ?_ ((l.pilot.dual .zero).mono l.paid.lo)
    refine a.congr ?_ ?_
    · hereof [l.paid.unit]
      exact fun _ => dual_vel
    · hereof [start]
      intro _ y h
      rw [h, jetTangent, flight_zero]
      rfl
  exact m.diff

end Launch

end

section

variable [Zoom] [ArcTheory]
    {g : Background K} {z : Phase K}

/-- Regularity at a phase point. -/
structure Regular (g : Background K) (z : Phase K) : Prop where
  metric : HolAt g z.1
  det : (g z.1).det ≠ 0
  radial : HolAt srad z.1
  drHol : HolAt dr z.1

namespace Regular

variable (p : Regular g z)
include p

theorem velHol : HolAt (vel g) z := by
  unfold vel
  zdiff [p.metric]
  exact p.det

theorem paceHol : HolAt (pace g) z := by
  unfold pace T
  zdiff [p.velHol]

theorem energyHol : HolAt (energy g) z := by
  unfold energy
  zdiff [p.velHol]

theorem rateHol (s : K) : HolAt (V s g) z := by
  unfold V
  zdiff [p.drHol, p.velHol]

theorem radHol (s : K) : HolAt (fun y : Phase K => R s y.1) z := by
  unfold R
  zdiff [p.radial]

end Regular

open scoped Calc

omit [ArcTheory]

theorem timeHol (c : K) (z : Phase K) : HolAt (fun y : Phase K => T y.1 - c) z := by
  unfold T
  zdiff

theorem timeDer (c : K) (z u : Phase K) :
    difZ (fun y : Phase K => T y.1 - c) z u = T u.1 := by
  zdiff
  simp

theorem radDer [ElemTheory] (s : K) (z u : Phase K) (hz : srad z.1 ≠ 0) :
    difZ (fun y : Phase K => R s y.1) z u = (dr z.1 ⬝ᵥ u.1) / s := by
  unfold R
  zdiff
  · rw [sub_zero]
  · exact hz

end

variable [Overcast] {m s E : HK} {g : [Drop] → Background K}
    {z u : [Drop] → Phase K}

section

structure Spring (m s E : HK) (g : [Drop] → Background K) (z : [Drop] → Phase K) : Prop
    extends Climate m s E g where
  seed : Fell (Seed s g z)

namespace Spring

variable (p : Spring m s E g z)
include p

theorem rad : R s z.1 ≲ᶜ 1 := by cost [p.seed.mono Seed.rad]

theorem rate : V s g z ≲ᶜ 1 := by cost [p.seed.mono Seed.vel]

theorem here : Port m s E g z.1 := by
  apply p.port
  change Fell (|srad z.1 - 3| ≤ 0.01)
  have h := p.rad
  unfold R at h
  cost [h, p.sm, p.ne]

end Spring

variable [GenericTheory] [ArcTheory] [ElemTheory]

theorem Port.reg (p : Port m s E g z.1) : Fell (Regular g z) := by
  rainof [p.hol, p.regular, p.radHol, (p.view0 s).dr4.fstT.hol]
  exact fun a b c d => ⟨a, b, c, d⟩

namespace Spring

variable (p : Spring m s E g z)
include p

theorem reg : Fell (Regular g z) := p.here.reg

theorem vel_size : size (vel g z) ≲ᶜ 1 := by
  have k : Fell (size (g z.1 - schwarz z.1) ≤ 0.01) := by cost [p.here.close, p.sm]
  have v : Fell (0 ≤ size (vel g z) ∧ size (vel g z) ≤ 10) := by
    rainof [p.here.regular, band_pos p.here.band, k, p.seed]
    exact fun d b c a => ⟨Cart.size_nonneg _, velocity_bound d b c a.null a.pace⟩
  cost [v]

theorem momentum : size z.2 ≲ᶜ 1 :=
  cost_eq (u := -(g z.1 *ᵥ vel g z)) (by cost +size [p.vel_size, p.here.norm])
    (p.here.regular.mono fun k => dual_vel (isUnit_iff_ne_zero.mpr k))

theorem launch_at {r}
    (k : Paid (.atPt z) m s E g (fun y => y.1) r) (sm : r ≺ᶜ 1) :
    Launch (.atPt z) (T z.1) m s E g (fun y => y) r where
  paid := k
  small := sm
  time := tiny_k.mpr ⟨.of_forall (timeHol ..), by simp only [sub_self]; cost []⟩
  momentum := tiny_pt.mpr ⟨.of_forall HolAt.id.snd, p.momentum⟩
  rad := tiny_k.mpr ⟨p.reg.mono (fun a => a.radHol s), p.rad⟩
  rate := tiny_k.mpr ⟨p.reg.mono (fun a => a.rateHol s), p.rate⟩
  pc := tiny_k.mpr ⟨p.reg.mono (fun a => a.paceHol.sub (.const _)),
    by cost [p.seed.mono Seed.pace]⟩
  null := tiny_k.mpr ⟨p.reg.mono Regular.energyHol, by cost [p.seed.mono Seed.null]⟩

theorem launch :
    Launch (.atPt z) (T z.1) m s E g (fun y => y) (m^1998) :=
  p.launch_at ((Flex.of_pt (.of_forall HolAt.id.fst)).paid0 p.here rfl)
    (by cost [p.small])

theorem polar_launch (k : Fell (0.09 ≤ |z.1 3|)) :
    Launch (.atPt z) (T z.1) m s E g (fun y => y) (s^2) :=
  p.launch_at ((Flex.of_pt (.of_forall HolAt.id.fst)).paid_polar p.here
    (Nat.zero_le _) k) (by cost [p.sm])

end Spring

/-- A bounded launch variation. -/
structure Wiggle (m s E : HK) (g : [Drop] → Background K)
    (z u : [Drop] → Phase K) : Prop extends Spring m s E g z where
  varies : Fell (Varies s g z u 1)
  size1 : size u ≲ᶜ 1

section

variable {A B : [Drop] → Type}
    [∀ [Drop], AddCommGroup A] [∀ [Drop], Module K A]
    [∀ [Drop], Prices A] [∀ [Drop], Arcs A] [∀ [Drop], Cart A]
    [∀ [Drop], AddCommGroup B] [∀ [Drop], Module K B]
    [∀ [Drop], Prices B] [∀ [Drop], Arcs B] [∀ [Drop], Cart B]
    {x v : [Drop] → A} {r : HK}

def once (x v : [Drop] → A) : Spot A := (Spot.atPt x).plus v

omit [GenericTheory] [ElemTheory] in
theorem Tiny.once {f : [Drop] → A → B} (h : Tiny (.atPt x) r f)
    (k : size (difZ f x v) ≲ᶜ r) : Tiny (once x v) r f :=
  tiny_plus.mpr ⟨h, tiny_pt.mpr ⟨h.hol.mono (fun a => a.holAt_difZ_const _), k⟩⟩

omit [ElemTheory] in
theorem Tiny.onceK {f : [Drop] → A → K} (h : Tiny (.atPt x) r f)
    (k : difZ f x v ≲ᶜ r) : Tiny (Proof.once x v) r f :=
  h.once (by simp only [Cart.size_k]; cost [k])

omit [ElemTheory] in
theorem Flex.once_pt {f : [Drop] → A → B} (h : Fell (HolAt f x))
    (k : size (difZ f x v) ≲ᶜ r) : Flex (once x v) r f :=
  (Flex.of_pt h).plus (tiny_pt.mpr ⟨h.mono (fun a => a.holAt_difZ_const _), k⟩)

end

namespace Wiggle

variable (p : Wiggle m s E g z u) {r : HK}
include p

theorem launch_once
    (k : Paid (once z u) m s E g (fun y => y.1) r) (sm : r ≺ᶜ 1) :
    Launch (once z u) (T z.1) m s E g (fun y => y) r where
  paid := k
  small := sm
  time := p.launch.time.onceK (by
    simp only [timeDer]
    unfold T
    cost +size [p.size1])
  momentum := p.launch.momentum.once (by
    refine cost_eq (u := u.2) (by cost +size [p.size1]) (.of_forall ?_)
    intro _
    symm
    zdiff)
  rad := p.launch.rad.onceK (by
    have h : Fell (|difZ (fun y : Phase K => R s y.1) z u| ≤ 1) := by
      rainof [p.here.rad_ne, p.varies]
      intro _ b v
      rw [radDer s z u b]
      exact v.rad
    cost [h])
  rate := p.launch.rate.onceK (by cost! [p.varies.mono Varies.vel])
  pc := p.launch.pc.onceK (by
    have h : Fell (difZ (fun y => pace g y - 1) z u = 0) := by
      rainof [p.reg, p.varies]
      intro _ b v
      rw [b.paceHol.difZ_sub (.const _), difZ_const, v.pace, sub_zero]
    cost [h])
  null := p.launch.null.onceK (by cost! [p.varies.mono Varies.null])

omit p [ElemTheory] in
theorem fst_flex (k : size u ≲ᶜ r) : Flex (once z u) r (fun y => y.1) := by
  apply Flex.once_pt (.of_forall HolAt.id.fst)
  refine cost_eq (u := u.1) (by cost +size [k]) (.of_forall ?_)
  intro _
  symm
  zdiff

theorem launch_polar (k : Fell (0.09 ≤ |z.1 3|)) :
    Launch (once z u) (T z.1) m s E g (fun y => y) (s^2) :=
  p.launch_once ((fst_flex p.size1).paid_polar p.here (Nat.le_succ _) k)
    (by cost [p.sm])

theorem launch_small (k : size u ≲ᶜ m^9) :
    Launch (once z u) (T z.1) m s E g (fun y => y) (m^1007) := by
  refine p.launch_once ((fst_flex k).paid_d p.here le_rfl ?_ ?_ ?_ ?_ ?_) ?_
  all_goals cost [p.m0]

end Wiggle

end

/-! ## Adding time derivatives -/

/-- Append time datum in an endpoint jet: retain the launch directions
and take some number of time derivatives (outer list head = first
derivative taken). -/
def watch (w : Spot (Phase K)) (t : HK) (n : ℕ) : Spot Data :=
  ⟨(w.x, t), List.replicate n (fun [Drop] => (0, 1)) ++
    w.dirs.map (fun (v : [Drop] → Phase K) [Drop] => ((v, 0) : Data))⟩

variable {r t : HK} {w : Spot (Phase K)}

theorem watch_step (w : Spot (Phase K)) (t : HK) (n : ℕ) :
    watch w t (n + 1) = (watch w t n).plus (0, 1) := by rfl

variable [GenericTheory] [ArcTheory]

section

variable {B : [Drop] → Type}
    [∀ [Drop], AddCommGroup B] [∀ [Drop], Module K B]
    [∀ [Drop], Prices B] [∀ [Drop], Arcs B] [∀ [Drop], Cart B]

theorem Tiny.watch_fst {f : [Drop] → Phase K → B} (h : Tiny w r f) (t : HK) (n : ℕ) :
    Tiny (watch w t n) r (fun a => f a.1) := by
  apply Tiny.pull (φ := fun a : Data => a.1) (φ' := fun a => a.1) (f := f)
    (fun _ => HolAt.id.fst) (fun _ _ => HasDifZ.id.fst)
  induction n with
  | zero => simpa [watch, Spot.map, Function.comp_def] using h
  | succ n ih =>
    rw [watch_step]
    refine tiny_plus.mpr ⟨ih, Tiny.zero.congr ?_⟩
    hereof [ih.germ]
    intro _ y hy
    exact (map_zero hy.difZLinear).symm

theorem Like.watch_fst {f g : [Drop] → Phase K → B}
    (h : Like w r f g) (t : HK) (n : ℕ) :
    Like (watch w t n) r (fun a => f a.1) (fun a => g a.1) :=
  ⟨h.fstT.watch_fst t n, h.sndT.watch_fst t n, h.diff.watch_fst t n⟩

end

omit [ArcTheory] in
theorem clock_tame (ht : t ≲ᶜ 1) (n : ℕ) : Tame (watch w t n) (fun a => a.2) := by
  have step {i : Spot Data} {u : [Drop] → Data}
      (h : Tame i (fun a => a.2)) (k : u.2 ≲ᶜ 1) :
      Tame (i.plus u) (fun a => a.2) :=
    tiny_plus.mpr ⟨h, (Tiny.constK _ k).congr (.of_forall fun _ => HasDifZ.id.snd.difZ.symm)⟩
  induction n with
  | zero =>
    induction w using Spot.induction with
    | zero => exact tiny_k.mpr ⟨.of_forall HolAt.id.snd, ht⟩
    | step w u ih => exact step ih (by change 0 ≲ᶜ 1; cost [])
  | succ n ih => exact step ih (.refl _)

/-- Launch jets fit to pilot a trial course. -/
structure License (w : Spot (Phase K)) (s : HK) (g : [Drop] → Background K) : Prop where
  pilot : Pilot w (T w.x.1) s g (fun a => a)
  heading : Like w s (fun a => star s g a) (fun a => star 0 g a)

theorem License.watchPilot (p : License w s g) (t : HK) (n : ℕ) :
    Pilot (watch w t n) (T w.x.1) s g (fun a => a.1) where
  small := p.pilot.small
  time := p.pilot.time.watch_fst t n
  rad := p.pilot.rad.watch_fst t n
  rate := p.pilot.rate.watch_fst t n
  dir := p.pilot.dir.watch_fst t n
  heading := p.pilot.heading.watch_fst t n
  basis := Fell.mono p.pilot.basis fun h =>
    (HolAt.id (x := (watch w t n).x)).fst.contAtZ.tendsto.eventually h

variable [ElemTheory]

theorem Launch.license (l : Launch w (T w.x.1) m s E g (fun a => a) r) :
    License w s g :=
  ⟨l.pilot, l.heading⟩

theorem Spring.license (p : Spring m s E g z) : License (.atPt z) s g :=
  p.launch.license

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Round.Proof
