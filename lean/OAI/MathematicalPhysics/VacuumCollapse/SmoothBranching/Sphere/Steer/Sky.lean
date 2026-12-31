module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Steer.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Steer.Solve
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.HorizonParameter
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.PoleAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.HorizonBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DecArith

/-!
# Variation of the stationary I horizon

We use the canonical persistence of the base horizon. Compute variations
of its wind and surface gravity readout near a radial stage. This is a
triangular calculation. If the value reading of a metric variation is
constant on the sphere, then

* the displacement variation is constant as well,
* so its angular derivative has zero variation,
* so at first order the angular null equation reads off wind from drift.

The surface gravity reading also varies in a triangular fashion. These
observations let us set the pole marks exactly by the IFT.

* `Sky.smooth`: the chamber persistence theorem gives a smoothly
  varying, stationary sheet near the sphere.
* `Variation.dB`, `Variation.dK`: the two variation formulas, for
  paths linear in a perturbation parameter `z`. In particular the use
  of `Meter.slope` absorbs the normalization and tilt correction.
* `Prepared.tune`: given a metric family on the full set of knobs,
  of the form base plus amplitude squared times perturbation as
  a smooth **field**, extract coefficients by secant along such linear
  paths. Apply the finite-dimensional pole IFT (`exists_tune`).
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Steer.Sky

set_option autoImplicit false
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Secondary
variable {Ω : Type} [NormedAddCommGroup Ω] [NormedSpace ℝ Ω] [Secondary Ω]

open Set Filter
open scoped Matrix
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open Geometry Geometry.Sheet Cyl Bichar

open SmoothBranching.Extensions

def sky (g : Met) := roundI.persist g

def K (g : Met) := (sky g).grav g

def B (g : Met) := (sky g).wind g

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {n k : ℕ}

/-- Smooth horizon and marks along a chamber metric family. -/
structure Smooth (k : ℕ) (g : P → Met) (p : P) : Prop where
  horizon : ∀ᶠ z in 𝓝 p, (sky (g z)).CSS (g z) ∧ ∀ s x, rad x = 1 →
    ContDiffAt ℝ k (fun v => (sky (g v.1)).state v.2) (z, s, x)
  grav : ∀ x, rad x = 1 → ContDiffAt ℝ k (fun v => K (g v.1) v.2) (p, x)
  wind : ∀ x, rad x = 1 → ContDiffAt ℝ k (fun v => B (g v.1) v.2) (p, x)

theorem Smooth.of_le {g : P → Met} {p : P} (h : Smooth n g p)
    (l : k ≤ n) : Smooth k g p :=
  let le := Nat.cast_le (α := ℕ∞ω) |>.mpr l
  ⟨h.horizon.mono fun _ e => ⟨e.1, fun _ _ hx => (e.2 _ _ hx).of_le le⟩,
    fun _ hx => (h.grav _ hx).of_le le, fun _ hx => (h.wind _ hx).of_le le⟩

theorem Smooth.comp {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {f : Q → P} {q : Q} {g : P → Met} (h : Smooth k g (f q)) (hf : ContDiffAt ℝ k f q) :
    Smooth k (fun z => g (f z)) q := by
  refine ⟨?_, fun _ hx => cdFamily hf (h.grav _ hx), fun _ hx => cdFamily hf (h.wind _ hx)⟩
  filter_upwards [hf.continuousAt.eventually h.horizon, hf.eventually (by simp)] with z e h
  exact ⟨e.1, fun _ _ hx => cdFamily h (e.2 _ _ hx)⟩

theorem sky_round {g : Met} (h : roundI.CSS g) : sky g = roundI := h.valid.persist

theorem steady {g : Fabric} (h : Homogeneous g) : SteadyMetric (gi g) := by
  intro t
  funext x
  rw [Bichar.shift]
  exact (back_shift ..).trans (by rw [show (fun y => g (Real.exp _ • y)) = g from
    funext (h (Real.exp_pos _))])

variable {S : Stage}

private def T : V 4 := tx 1 0

/-- Graph height in meter coordinates. -/
def X (S : Stage) (h : Sheet) (x : V 3) := S.c + (h.r 0 x - 0.1)

private theorem toR_X (S : Stage) (h : Sheet) (x : V 3) :
    (meterI S).toR (X S h x) = h.r 0 x := by
  simp [Meter.toR, X, meterI, add_sub_cancel]

private theorem X_round (S : Stage) (x : V 3) : X S roundI x = S.c :=
  show S.c + (0.1 - 0.1) = _ by rw [sub_self, add_zero]

private theorem pt_angle {x : V 3} (hx : rad x = 1) (h : Sheet) :
    h.pt 0 x = tx 0 (h.r 0 x • x) := by
  rw [pt, phase, toPhase, angle_eq hx]
  rfl

private theorem G_pt {x : V 3} (hx : rad x = 1) (S : Stage) (g : Met) (h : Sheet) :
    (meterI S).G g x (X S h x) =
      (S.bI (X S h x))⁻¹ • g (h.pt 0 x) := by
  rw [Meter.G, pt_angle hx, toR_X]
  rfl

private theorem bil_T (A : Mat 4 4) (s : ℝ) (u : V 3) :
    bil A T (tx s u) = A 0 0 * s + sp (A 0) ⬝ᵥ u := by
  simpa only [one_mul,T] using Meter.bil_time A 1 s u

private theorem bil_radial (S : Stage) (g : Met) (x : V 3) (y : ℝ) :
    bil ((meterI S).G g x y) T (tx 0 x) = (meterI S).radial g x y := by
  rw [bil_T, mul_zero, zero_add, Meter.radial]
  simp [meterI]

private theorem at_mark (H : S.Valid n) :
    (meterI S).Round (gi S.g) S.c 0 := by
  rw [← H.double.qI_c]
  exact (round_nearI H).self_of_nhds

private theorem radial_mark (H : S.Valid n) {x : V 3} (hx : rad x = 1) :
    (meterI S).radial (gi S.g) x S.c = -1 := by
  rw [(at_mark H).radial hx, mul_zero, sub_zero]

private theorem denominator (H : S.Valid n) {x : V 3} (hx : rad x = 1) :
    2 * bil (gi S.g (roundI.pt 0 x)) T (tx 0 (angle x)) ≠ 0 := by
  refine mul_ne_zero (by norm_num) ?_
  rw [angle_eq hx]
  have e := bil_radial S (gi S.g) x (X S roundI x)
  rw [G_pt hx, smul_bil, X_round, radial_mark H hx] at e
  intro he
  rw [he, mul_zero] at e
  norm_num at e

private theorem smooth_marks {g : P → Met} {h : P → Sheet} {p : P}
    {x : V 3} (hx : rad x = 1) (hg : ChamberAt (k+1) g p)
    (hh : ContDiffAt ℝ k (fun z => (h z.1).state z.2) (p, 0, x))
    (hv : (h p).Valid (g p))
    (hd : 2 * bil (g p ((h p).pt 0 x)) T (tx 0 (angle x)) ≠ 0) :
    ContDiffAt ℝ k (fun z => (h z.1).grav (g z.1) z.2) (p, x) ∧
    ContDiffAt ℝ k (fun z => (h z.1).wind (g z.1) z.2) (p, x) := by
  have ah : ContDiffAt ℝ k (fun z => angle z.2) (p, x) :=
    (contDiffAt_angle (rad_pos_iff.mp (by rw [hx]; norm_num))).comp (f := Prod.snd) _ contDiffAt_snd
  have ph : ContDiffAt ℝ k (fun z => (h z.1).phase 0 z.2) (p, x) := by
    have hh' := hh.comp (f := fun z => (z.1, (0:ℝ), z.2)) (p, x)
      (contDiffAt_fst.prodMk (contDiffAt_const.prodMk contDiffAt_snd))
    exact (hh'.fst.smul ah).prodMk hh'.snd
  have gm : ContDiffAt ℝ k (fun z => g z.1 ((h z.1).pt 0 z.2)) (p, x) :=
    (hg.of_le (Nat.le_succ k) _).comp (p, x)
      (f := fun z => (z.1, (h z.1).pt 0 z.2)) (contDiffAt_fst.prodMk (contDiffAt_const.tx ph.fst))
  constructor
  · have sq : ContDiffAt ℝ (k+1 : ℕ) (fun z : (P × V 3) × V 3 => timeSq (g z.1.1) z.2)
        ((p, x), ((h p).phase 0 x).1) :=
      contDiffAt_pi.mp (contDiffAt_pi.mp ((hg _).comp ((p, x), ((h p).phase 0 x).1)
        (contDiffAt_fst.fst.prodMk (contDiffAt_const.tx contDiffAt_snd))) 0) 0
    have up := (ContDiffAt.fderiv (f := fun z => timeSq (g z.1)) sq ph.fst
      (by exact_mod_cast le_refl (k+1))).clm_apply ah
    exact up.neg.div (contDiffAt_const.mul (gm.bil contDiffAt_const (contDiffAt_const.tx ah))) hd
  · have a2 : ContDiffAt ℝ k (fderiv ℝ angle) ((h p).phase 0 x).1 :=
      (contDiffAt_angle (hv.phase_ne 0 x)).fderiv_right le_rfl
    exact (a2.comp (p, x) ph.fst).clm_apply
      ((cd_vel (hv.lives 0 x 0).start.1.sliced (hv.p_ne 0 x)).comp (p, x)
        (f := fun z => (g z.1 ((h z.1).pt 0 z.2), (h z.1).p 0 z.2)) (gm.prodMk ph.snd))

theorem smooth_round [FiniteDimensional ℝ P] [ParameterAPI] [RayAPI]
    {f : P → Fabric} {p : P} (hk : 2 ≤ k)
    (hr : roundI.CSS (gi (f p))) (hs : roundI.Strict (gi (f p)) (-1) (k+3))
    (den : ∀ x, rad x = 1 →
      2 * bil (gi (f p) (roundI.pt 0 x)) (tx 1 0) (tx 0 (angle x)) ≠ 0)
    (hf : ChamberAt (k+3) (fun z => gi (f z)) p)
    (hc : ∀ᶠ z in 𝓝 p, Homogeneous (f z)) :
    Smooth k (fun z => gi (f z)) p := by
  obtain ⟨δ, -, hi⟩ := persist_family (a := p) (G := fun z => gi (f z))
    hk (σ := -1) (by norm_num) hr.valid (hr.periodic zero_lt_one) hs
    (hc.mono fun _ h => steady h _)
    (fun s x _ => ⟨hf _, (hf _).continuousAt.eventually_sliced
      (hr.valid.lives s x s).start.1.sliced (.of_forall fun _ => back_symm ..)⟩)
  have hd (x) (hx : rad x = 1) :
      2 * bil (gi (f p) ((sky (gi (f p))).pt 0 x)) T (tx 0 (angle x)) ≠ 0 := by
    rw [sky_round hr]
    exact den _ hx
  have h0 := hi.self_of_nhds
  have hm := fun x hx => smooth_marks (k := k) (h := fun z => sky (gi (f z))) hx
    (hf.of_le (by omega)) (h0.2 0 x hx) h0.1.valid (hd x hx)
  refine ⟨?_, fun x hx => (hm x hx).1, fun x hx => (hm x hx).2⟩
  filter_upwards [hi, hc] with z e hc
  refine ⟨⟨e.1.valid, steady hc, fun t => e.1.unique ?_ ?_⟩, e.2⟩
  · simpa only [steady hc t, sky] using e.1.valid.shift t
  · exact fun s x => e.1.close (s+t) x

theorem smooth [FiniteDimensional ℝ P] [ParameterAPI] [RayAPI]
    (H : S.Valid n) {f : P → Fabric} {p : P} (hk : 2 ≤ k)
    (hr : roundI.CSS (gi S.g)) (hs : roundI.Strict (gi S.g) (-1) (k+3))
    (he : f p = S.g) (hf : ChamberAt (k+3) (fun z => gi (f z)) p)
    (hc : ∀ᶠ z in 𝓝 p, Homogeneous (f z)) :
    Smooth k (fun z => gi (f z)) p := by
  rw [← he] at hr hs
  refine smooth_round hk hr hs ?_ hf hc
  rw [he]
  exact fun _ hx => denominator H hx

theorem Smooth.facing_north {g : P → Met} {p : P}
    (h : Smooth k g p) (hr : sky (g p) = roundI) :
    ∀ᶠ q in 𝓝 p, 0 < (sky (g q)).facing 0 N := by
  have hc : ContinuousAt (fun q => (sky (g q)).facing 0 N) p :=
    (((h.horizon.self_of_nhds.2 0 N rad_N).comp p
      (contDiffAt_id.prodMk contDiffAt_const)).continuousAt.snd).dotProduct continuousAt_const
  have hp : 0 < (sky (g p)).facing 0 N := by rw [hr, roundI, sphere_facing]; norm_num
  exact hc.eventually (lt_mem_nhds hp)

/-! ## Surface gravity reading -/

private theorem time_dx (S : Stage) {g : Met} (x : V 3) {y : ℝ}
    (hg : DifferentiableAt ℝ g (tx 0 ((meterI S).toR y • x)))
    (hd : DifferentiableAt ℝ S.bI y) (hn : 0 < S.bI y) :
    DifferentiableAt ℝ ((meterI S).value g x) y ∧
    fderiv ℝ (timeSq g) ((meterI S).toR y • x) x / (2*S.bI y) =
      deriv ((meterI S).value g x) y +
      deriv S.bI y / S.bI y * (meterI S).value g x y := by
  have hm : DifferentiableAt ℝ (fun z => g (tx 0 z)) ((meterI S).toR y • x) :=
    hg.comp _ (differentiableAt_const _ |>.tx differentiableAt_id)
  have ht : DifferentiableAt ℝ (timeSq g) ((meterI S).toR y • x) :=
    differentiableAt_pi.mp (differentiableAt_pi.mp hm 0) 0
  have hu : HasDerivAt (fun z => (meterI S).toR z • x) x y := by
    have h := ((meterI S).hasDerivAt_toR y).smul_const x
    rwa [show (meterI S).gain = 1 by rfl, inv_one, one_smul] at h
  have e : (meterI S).value g x =
      (fun z => (S.bI z)⁻¹ * timeSq g ((meterI S).toR z • x) / 2) := by rfl
  have h := ((hd.hasDerivAt.inv hn.ne').mul
    (ht.hasFDerivAt.comp_hasDerivAt y hu)).div_const 2
  refine ⟨?_, ?_⟩
  · rw [e]; exact h.differentiableAt
  · simp only [Pi.inv_apply, Pi.mul_apply, Function.comp_apply] at h
    rw [e, h.deriv]
    field_simp
    ring

private theorem grav_formula (S : Stage) {g : Met} (h : Sheet) {x : V 3}
    (hx : rad x = 1) (hg : DifferentiableAt ℝ g (h.pt 0 x))
    (hd : DifferentiableAt ℝ S.bI (X S h x)) (hn : 0 < S.bI (X S h x)) :
    let y := X S h x
    h.grav g x = - (deriv ((meterI S).value g x) y
      + deriv S.bI y / S.bI y * (meterI S).value g x y) /
      (meterI S).radial g x y := by
  dsimp only
  rw [pt_angle hx, ← toR_X S] at hg
  have ph : (h.phase 0 x).1 = (meterI S).toR (X S h x) • x := by
    rw [phase, toPhase, angle_eq hx, toR_X]
    rfl
  rw [← (time_dx S x hg hd hn).2, ← bil_radial, G_pt hx, smul_bil,
    Sheet.grav, ph, angle_eq hx]
  rw [← neg_div, div_div, mul_assoc, mul_inv_cancel_left₀ hn.ne']
  rfl

private theorem value_near (H : S.Valid n) {x : V 3} (hx : rad x = 1) :
    (meterI S).value (gi S.g) x =ᶠ[𝓝 S.c] S.qI :=
  (round_nearI H).mono fun _ h => h.value hx

private theorem dq (H : S.Valid n) : HasDerivAt S.qI S.shot.κ S.c :=
  (H.double.frozenI S.c H.double.c_lt).dq

theorem K_round (H : S.Valid n) (hr : roundI.CSS (gi S.g))
    {x : V 3} (hx : rad x = 1) :
    K (gi S.g) x = S.shot.κ := by
  rw [K, sky_round hr]
  have hg := (hr.valid.lives 0 x 0).start.1.cd.differentiableAt (by decide)
  rw [grav_formula S _ hx hg, X_round, (value_near H hx).deriv_eq, (dq H).deriv,
    (at_mark H).value hx, radial_mark H hx, mul_zero]
  · ring
  · rw [X_round]
    exact (H.bI_cd H.double.c_lt).differentiableAt (by simp)
  · rw [X_round]
    exact H.bI_pos H.double.c_lt

/-! ## Triangular null identities -/

private def Vect (h : Sheet) (x v : V 3) : V 4 :=
  tx 0 (h.r 0 x • v + (fderiv ℝ (h.r 0) x v) • x)

private theorem Vect_smul (h : Sheet) (x v : V 3) (r : ℝ) :
    Vect h x (r • v) = r • Vect h x v := by
  rw [Vect, Vect, map_smul, smul_comm _ r, smul_eq_mul r, mul_smul,
    ← smul_add, ← tx_smul]
  simp

private theorem unit_ne {x : V 3} (hx : rad x = 1) : x ≠ 0 :=
  rad_pos_iff.mp (by rw [hx]; norm_num)

private theorem angle_tan {x v : V 3} (hx : rad x = 1) (hv : x ⬝ᵥ v = 0) :
    fderiv ℝ angle x v = v := by
  rw [fderiv_angle (unit_ne hx), angle_eq hx, hv, hx, zero_smul, sub_zero, inv_one, one_smul]

private theorem Vect_eq {h : Sheet} {g : Met} (hg : h.Valid g)
    {x v : V 3} (hx : rad x = 1) (hv : x ⬝ᵥ v = 0) :
    Vect h x v = tx 0 (fderiv ℝ (h.phase 0) x v).1 := by
  have hr := ((hg.reg 0 hx).comp (f := fun v => (0, v)) x
    (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by decide)
  have hf : DifferentiableAt ℝ (h.r 0) x := hr.fst
  have hp : DifferentiableAt ℝ (h.p 0) x := hr.snd
  have ha : DifferentiableAt ℝ angle x :=
    (contDiffAt_angle (k := 1) (unit_ne hx)).differentiableAt (by decide)
  have hd := (hf.hasFDerivAt.smul ha.hasFDerivAt).prodMk hp.hasFDerivAt
  change HasFDerivAt (h.phase 0) _ x at hd
  rw [Vect, hd.fderiv]
  simp only [ContinuousLinearMap.prod_apply, add_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply,
    angle_tan hx hv, angle_eq hx]

private def Gram (S : Stage) (g : Met) (h : Sheet) (x : V 3) :=
  (meterI S).G g x (X S h x)

private theorem cost_eq (S : Stage) (g : Met) (h : Sheet)
    {x v : V 3} (hv : x ⬝ᵥ v = 0) :
    bil (Gram S g h x) T (Vect h x v) =
      (meterI S).drift g x (X S h x) ⬝ᵥ v +
      (fderiv ℝ (h.r 0) x v) * (meterI S).radial g x (X S h x) := by
  have e : Vect h x v = tx 0 ((meterI S).toR (X S h x) • v) +
      (fderiv ℝ (h.r 0) x v) • tx 0 x := by
    rw [toR_X, ← tx_smul, mul_zero, ← tx_add, add_zero]
    rfl
  rw [e, Gram, bil_add_right, bil_smul_right, bil_radial]
  exact congrArg (· + _) ((meterI S).tangential g hv _)

section
variable [CSSAPI] {h : Sheet} {g : Met}

private theorem generator (hc : h.CSS g) {x : V 3} (hx : rad x = 1) :
    T + Vect h x (h.wind g x) = h.generator g x := by
  rw [Vect_eq hc.valid hx (hc.laws.tang hx), T, ← tx_add, add_zero, zero_add]
  rfl

private theorem orth (S : Stage) (hc : h.CSS g)
    {x v : V 3} (hx : rad x = 1) (hv : x ⬝ᵥ v = 0) :
    bil (Gram S g h x) (T + Vect h x (h.wind g x)) (Vect h x v) = 0 := by
  rw [generator hc hx, Vect_eq hc.valid hx hv, Gram, G_pt hx,
    smul_bil, hc.laws.orth hx, mul_zero]

private theorem null (S : Stage) (hc : h.CSS g) {x : V 3} (hx : rad x = 1) :
    2 * (meterI S).value g x (X S h x) +
      bil (Gram S g h x) (Vect h x (h.wind g x)) T = 0 := by
  have e : bil (Gram S g h x) T T = 2 * (meterI S).value g x (X S h x) := by
    change bil _ T (tx 1 0) = _
    rw [Gram, Meter.value, bil_T, dotProduct_zero]
    ring
  have nn : bil (Gram S g h x) (T + Vect h x (h.wind g x))
      (T + Vect h x (h.wind g x)) = 0 := by
    rw [generator hc hx,
      Gram, G_pt hx, smul_bil, hc.laws.null hx, mul_zero]
  rwa [bil_add_right, orth S hc hx (hc.laws.tang hx), add_zero, bil_add_left, e] at nn

end

private theorem Vect_round (S : Stage) (x v : V 3) :
    Vect roundI x v = (meterI S).vector x S.c 0 0 v := by
  have e : roundI.r 0 = (fun _ => 0.1) := rfl
  simp [Vect, e, Meter.vector, Meter.toR, meterI]

private theorem round_cross (H : S.Valid n) {x v : V 3} (hx : rad x = 1)
    (hv : x ⬝ᵥ v = 0) :
    bil (Gram S (gi S.g) roundI x) (Vect roundI x v) T = 0 := by
  have e : T = (meterI S).vector x S.c 1 0 0 := by simp [T, Meter.vector, meterI]
  rw [Gram, X_round, Vect_round S, e, (at_mark H).formula hx hv (dotProduct_zero x),
    dotProduct_zero]
  ring

private theorem round_dot (H : S.Valid n) {x v w : V 3} (hx : rad x = 1)
    (hv : x ⬝ᵥ v = 0) (hw : x ⬝ᵥ w = 0) :
    bil (Gram S (gi S.g) roundI x) (Vect roundI x v) (Vect roundI x w) = v ⬝ᵥ w := by
  rw [Gram, X_round, Vect_round S, Vect_round S, (at_mark H).formula hx hv hw]
  ring

/-! ## Variation -/

/-- Vary the chamber metric linearly. -/
def path (S : Stage) (h : Met) (z : ℝ) : Met := gi S.g + z • h

structure Variation (n : ℕ) (S : Stage) (h : Met) (c : ℝ) : Prop where
  H : S.Valid n
  base : roundI.CSS (gi S.g)
  calm : roundI.wind (gi S.g) = 0
  cd : ContDiff ℝ 1 h
  value : ∀ x, rad x = 1 → ((meterI S).read h x).1 = c
  smooth : Smooth 2 (path S h) 0

namespace Variation
open scoped RealArith

variable {h : Met} {c : ℝ} (Vn : Variation n S h c) {x : V 3}

local notation "Mtr" => meterI S
local notation "Gz" => path S h
local notation "R" z:arg => sky (Gz z)
local notation "Y" z:arg => X S (R z) x
local notation "W" z:arg => B (Gz z) x

private theorem path_zero : Gz 0 = gi S.g := by
  rw [path, zero_smul, add_zero]

include Vn

private theorem sky0 : R 0 = roundI := by rw [path_zero, sky_round Vn.base]

private theorem Y0 : Y 0 = S.c := by rw [Vn.sky0, X_round]

private theorem W0 : W 0 = 0 := by
  rw [B, Vn.sky0, path_zero, Vn.calm]
  rfl

private theorem css : ∀ᶠ z in 𝓝 0, (R z).CSS (Gz z) :=
  Vn.smooth.horizon.mono fun _ e => e.1

variable (hx : rad x = 1)
include hx

private theorem cd_r : ContDiffAt ℝ ((1+1 : ℕ) : ℕ∞ω)
    (fun z => (R z.1).r 0 z.2) (0, x) :=
  ((Vn.smooth.horizon.self_of_nhds.2 0 _ hx).comp (f := fun z : ℝ × SmoothBranching.V 3 => (z.1, 0, z.2))
    (0, x) (contDiffAt_fst.prodMk (contDiffAt_const.prodMk contDiffAt_snd))).fst

private theorem dY : DifferentiableAt ℝ (fun z => Y z) 0 :=
  (differentiableAt_const _).add
    ((((Vn.cd_r hx).comp (f := fun z => (z, x)) 0
      (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by decide)).sub_const _)

private theorem Y_near : Tendsto (fun z => Y z) (𝓝 0) (𝓝 S.c) := by
  simpa only [Vn.Y0] using (Vn.dY hx).continuousAt.tendsto

private theorem dW : DifferentiableAt ℝ (fun z => W z) 0 :=
  ((Vn.smooth.wind _ hx).comp (f := fun z => (z, x)) 0
    (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by decide)

private theorem Vect_cont {v : ℝ → V 3} (hv : ContinuousAt v 0) :
    ContinuousAt (fun z => Vect (R z) x (v z)) 0 :=
  have e := Vn.cd_r hx
  continuousAt_const.tx
    ((e.continuousAt.comp (f := fun z => (z, x)) (continuousAt_id.prodMk continuousAt_const)
      |>.smul hv).add
      ((((ContDiffAt.fderiv (f := fun z => (R z).r 0) (g := fun _ => x) e
        (m := 1) contDiffAt_const (by decide)).continuousAt.clm_apply hv).smul continuousAt_const)))

omit hx in
private theorem f_cd : ChamberAt 1 (path S h) 0 := by
  have hb : ChamberAt n (fun _ : ℝ => gi S.g) 0 :=
    chamberAt_back (fun _ hx => (Vn.H.g_cd hx).comp (f := Prod.snd) _ contDiffAt_snd) .i
  exact fun _ => (hb.of_le (le_trans (by decide) Vn.H.order) _).add
    (contDiffAt_fst.smul (Vn.cd.comp_contDiffAt _ contDiffAt_snd))

omit hx in
private theorem meter (p : ℝ) : Meter.ReadyAt 1 (fun _ : ℝ => Mtr) p S.c :=
  let hd := Vn.H.toDry
  ⟨contDiffAt_const, contDiffAt_const, contDiffAt_const, contDiffAt_const,
    ((Vn.H.bI_cd hd.double.c_lt).of_le (Stage.one_le n)).comp
      (f := Prod.snd) _ contDiffAt_snd,
    contDiffAt_const, one_ne_zero, hd.bI_pos hd.double.c_lt⟩

private theorem gram_cont : ContinuousAt (fun z => Gram S (Gz z) (R z) x) 0 := by
  have hr : Meter.ReadyAt 1 (fun _ : ℝ => Mtr) 0 (Y 0) := by
    rw [Vn.Y0]
    exact Vn.meter 0
  have e : ContDiffAt ℝ (1 : ℕ) (fun z => Y z) 0 :=
    contDiffAt_const.add ((((Vn.cd_r hx).comp (f := fun z => (z, x)) 0
      (contDiffAt_id.prodMk contDiffAt_const)).of_le (by decide)).sub contDiffAt_const)
  exact (hr.G Vn.f_cd contDiffAt_const e).continuousAt

omit hx in
private theorem h_static : ChamberAt 1 (fun _ : ℝ => h) S.c :=
  fun _ => Vn.cd.comp_contDiffAt _ contDiffAt_snd

omit hx in
private theorem h_value : ContDiffAt ℝ 1 ((Mtr).value h x) S.c :=
  (Vn.meter S.c).value Vn.h_static contDiffAt_const contDiffAt_id

omit Vn hx in
private theorem times {u : ℝ → ℝ} (hu : ContinuousAt u 0) :
    HasDerivAt (fun z => z * u z) (u 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  apply (hu.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  change z ≠ 0 at hz
  rw [slope_def_field]
  simp [mul_div_cancel_left₀, hz]

local notation "WD" => deriv (fun z => W z) 0

private theorem d_cross {A : ℝ → V 4} (ha : ContinuousAt A 0) :
    HasDerivAt (fun z => bil (Gram S (Gz z) (R z) x) (Vect (R z) x (W z)) (A z))
      (bil (Gram S (gi S.g) roundI x) (Vect roundI x WD) (A 0)) 0 := by
  let v := dslope (fun z => W z) 0
  have hv : ContinuousAt v 0 := continuousAt_dslope_same.mpr (Vn.dW hx)
  have e := times ((Vn.gram_cont hx).bil (Vn.Vect_cont hx hv) ha)
  have he : v 0 = WD := dslope_same ..
  rw [he, Vn.sky0, path_zero] at e
  refine e.congr_of_eventuallyEq (.of_forall fun z => ?_)
  have h : z • v z = W z := by
    dsimp only [v]
    rw [smul_dslope, Vn.W0, sub_zero]
  dsimp only
  rw [← bil_smul_left, ← Vect_smul, h]

variable [CSSAPI]

private theorem tangent : x ⬝ᵥ WD = 0 := by
  have e := (hasDerivAt_const (0 : ℝ) x).dotProduct (Vn.dW hx).hasDerivAt
  rw [zero_dotProduct, zero_add] at e
  exact e.unique ((hasDerivAt_const (0 : ℝ) 0).congr_of_eventuallyEq
    (Vn.css.mono fun z h => h.laws.tang hx))

/-- Value along the graph has zero derivative: its double plus the
wind cross term vanishes; even the variation of wind contributing
there pairs against zero at the sphere. -/
private theorem null_value :
    HasDerivAt (fun z => (Mtr).value (Gz z) x (Y z)) 0 0 := by
  have e := Vn.d_cross hx (A := fun _ => T) continuousAt_const
  rw [round_cross Vn.H hx (Vn.tangent hx)] at e
  have d := e.neg.div_const 2
  rw [neg_zero, zero_div] at d
  refine d.congr_of_eventuallyEq ?_
  filter_upwards [Vn.css] with z hz
  have nh := null S hz hx
  unfold B
  simp only [Pi.neg_apply]
  rarith [nh]

omit Vn hx [CSSAPI] in
private theorem jet {F G H Z : ℝ → ℝ} {a b : ℝ}
    (hF : HasDerivAt F a S.c) (hG : ContinuousAt G S.c)
    (hZ : HasDerivAt Z b 0) (e : Z 0 = S.c)
    (h : H =ᶠ[𝓝 0] fun z => F (Z z) + z * G (Z z)) :
    HasDerivAt H (a * b + G S.c) 0 := by
  have d := (hF.comp_of_eq 0 hZ e.symm).add (times (hG.comp_of_eq hZ.continuousAt e))
  simp only [Function.comp_apply, e] at d
  exact d.congr_of_eventuallyEq h

private theorem displacement :
    HasDerivAt (fun z => Y z) (-c / S.shot.κ) 0 := by
  have e := Vn.null_value hx
  have d := jet (H := fun z => (Mtr).value (Gz z) x (Y z)) (dq Vn.H)
    (Vn.h_value (x := x)).continuousAt (Vn.dY hx).hasDerivAt Vn.Y0 (by
      filter_upwards [(Vn.Y_near hx).eventually (value_near Vn.H hx)] with z hz
      rw [← hz, path, Meter.value_add, Meter.value_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul])
  have hj := d.unique e
  have hc : (Mtr).value h x S.c = c := Vn.value _ hx
  suffices -c / S.shot.κ = deriv (fun z => Y z) 0 by
    rw [this]
    exact (Vn.dY hx).hasDerivAt
  rw [div_eq_iff Vn.H.double.κ_pos.ne']
  rarith [hc, hj]

omit Vn [CSSAPI] in
private theorem deriv_const_angle {v : V 3} (hv : x ⬝ᵥ v = 0) {F : V 3 → ℝ} {a : ℝ}
    (hd : DifferentiableAt ℝ F x) (h : ∀ y, rad y = 1 → F y = a) :
    fderiv ℝ F x v = 0 := by
  have ha := (contDiffAt_angle (k := 1) (unit_ne hx)).differentiableAt (by decide)
  have e : fderiv ℝ (F ∘ angle) x v = 0 := by
    rw [show F ∘ angle = (fun _ => a) from funext fun _ => h _ (rad_angle _)]
    simp
  rwa [fderiv_comp _ (g := F) (by rw [angle_eq hx]; exact hd) ha, angle_eq hx,
    ContinuousLinearMap.comp_apply, angle_tan hx hv] at e

/-- Differentiate graph slope. The secant `Q` in the argument has
constant value on the unit sphere at `z=0` by `displacement`.
Thus its angular derivative there vanishes. -/
private theorem mixed {v : V 3} (hv : x ⬝ᵥ v = 0) :
    HasDerivAt (fun z => fderiv ℝ ((R z).r 0) x v) 0 0 := by
  let U (y : V 3) (z : ℝ) := X S (R z) y
  let Q (z : ℝ) (y : V 3) := dslope (U y) 0 z
  have hU : ContDiffAt ℝ ((1:ℕ)+1) (Function.uncurry U) (x, 0) :=
    contDiffAt_const.add ((((Vn.cd_r hx).of_le (by decide)).comp (x, 0)
      (contDiffAt_snd.prodMk contDiffAt_fst)).sub contDiffAt_const)
  have hQ : ContDiffAt ℝ (1 : ℕ) (Function.uncurry Q) (0, x) :=
    (dslope_smooth hU).comp (0, x) (contDiffAt_snd.prodMk contDiffAt_fst)
  have hq : fderiv ℝ (Q 0) x v = 0 := by
    refine deriv_const_angle hx hv (a := -c / S.shot.κ) ?_ ?_
    · exact (hQ.comp x (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by decide)
    · intro y hy
      exact (dslope_same ..).trans (Vn.displacement hy).deriv
  have hcont : ContinuousAt (fun z => fderiv ℝ (Q z) x v) 0 :=
    (ContDiffAt.fderiv (f := Q) (g := fun _ => x) hQ (m := 0)
      contDiffAt_const (by decide)).continuousAt.clm_apply continuousAt_const
  have e := times hcont
  rw [hq] at e
  refine e.congr_of_eventuallyEq (.of_forall fun z => ?_)
  have hr : (R z).r 0 = fun y => (z • Q z) y + 0.1 := by
    funext y
    rw [Pi.smul_apply]
    dsimp only [Q]
    rw [smul_dslope]
    dsimp only [U]
    rw [Vn.Y0, X]
    ring
  dsimp only
  rw [hr, fderiv_add_const, fderiv_const_smul_field]
  rfl

private theorem d_radial :
    HasDerivAt (fun z => (Mtr).radial (Gz z) x (Y z))
      (-0.02 * S.shot.κ * (-c / S.shot.κ) + (Mtr).radial h x S.c) 0 := by
  refine jet (F := fun y => -1 - 0.02 * S.qI y) (G := (Mtr).radial h x) ?_ ?_
    (Vn.displacement hx) Vn.Y0 ?_
  · simpa only [neg_mul] using ((dq Vn.H).const_mul 0.02).const_sub (-1)
  · exact ((Vn.meter _).radial Vn.h_static contDiffAt_const contDiffAt_id).continuousAt
  · filter_upwards [(Vn.Y_near hx).eventually (round_nearI Vn.H)] with z hz
    rw [← hz.radial hx, path, Meter.radial_add, Meter.radial_smul]

private theorem d_cost {v : V 3} (hv : x ⬝ᵥ v = 0) :
    HasDerivAt (fun z => bil (Gram S (Gz z) (R z) x) T (Vect (R z) x v))
      ((Mtr).drift h x S.c ⬝ᵥ v) 0 := by
  have hg : ContinuousAt ((Mtr).drift h x) S.c :=
    ((Vn.meter _).drift Vn.h_static contDiffAt_const contDiffAt_id).continuousAt
  have hd : HasDerivAt (fun z => (Mtr).drift (Gz z) x (Y z) ⬝ᵥ v)
      ((Mtr).drift h x S.c ⬝ᵥ v) 0 := by
    have e := times ((hg.comp_of_eq (Vn.dY hx).continuousAt Vn.Y0).dotProduct
      (continuousAt_const (y := v)))
    simp only [Function.comp_apply, Vn.Y0] at e
    refine e.congr_of_eventuallyEq ?_
    filter_upwards [(Vn.Y_near hx).eventually (round_nearI Vn.H)] with z hz
    have zero := hz.drift hx
    rw [path] at zero ⊢
    rw [Meter.drift_add, Meter.drift_smul, zero, zero_add, smul_dotProduct, smul_eq_mul]
  have e := hd.add ((Vn.mixed hx hv).mul (Vn.d_radial hx))
  have z : fderiv ℝ ((R 0).r 0) x v = 0 := by
    rw [Vn.sky0, show roundI.r 0 = (fun _ => 0.1) by rfl]; simp
  rw [z, zero_mul, zero_mul, add_zero, add_zero] at e
  exact e.congr_of_eventuallyEq (.of_forall fun _ => cost_eq _ _ _ hv)

/-- The wind variation. -/
theorem dB : HasDerivAt (fun z => W z) (-((Mtr).read h x).2.2) 0 := by
  have ho {v : V 3} (hv : x ⬝ᵥ v = 0) :
      ((Mtr).drift h x S.c + WD) ⬝ᵥ v = 0 := by
    have e := (Vn.d_cost hx hv).add
      (Vn.d_cross hx (Vn.Vect_cont hx (v := fun _ => v) continuousAt_const))
    rw [Vn.sky0, round_dot Vn.H hx (Vn.tangent hx) hv] at e
    rw [add_dotProduct]
    exact e.unique ((hasDerivAt_const (0 : ℝ) 0).congr_of_eventuallyEq (Vn.css.mono fun z hc =>
      (bil_add_left ..).symm.trans (orth S hc hx hv)))
  have hd := (Mtr).dot_drift h hx S.c
  have o := ho (v := (Mtr).drift h x S.c + WD)
    (by rw [dotProduct_add, hd, Vn.tangent hx, add_zero])
  have d := (Vn.dW hx).hasDerivAt
  rw [dotProduct_self_eq_zero, add_eq_zero_iff_neg_eq] at o
  rw [← o] at d
  exact d

omit Vn hx [CSSAPI] in
private theorem cd_deriv {j l : ℕ∞ω} {u : ℝ → ℝ} {p : ℝ} (hu : ContDiffAt ℝ j u p)
    (le : l+1 ≤ j) : ContDiffAt ℝ l (deriv u) p :=
  (hu.fderiv_right le).clm_apply contDiffAt_const

private theorem d_dx :
    HasDerivAt (fun z => deriv ((Mtr).value (Gz z) x) (Y z))
      (deriv (deriv S.qI) S.c * (-c/S.shot.κ) + deriv ((Mtr).value h x) S.c) 0 := by
  have hq : ContDiffAt ℝ 2 S.qI S.c :=
    (Vn.H.qI_cd Vn.H.double.c_lt).of_le (by exact_mod_cast Nat.le_add_left 2 n)
  refine jet (F := deriv S.qI) (G := deriv ((Mtr).value h x)) ?_ ?_
    (Vn.displacement hx) Vn.Y0 ?_
  · exact ((cd_deriv hq (l := 1) (by decide)).differentiableAt (by decide)).hasDerivAt
  · exact (cd_deriv (Vn.h_value (x := x)) (l := 0) (by decide)).continuousAt
  · have ha : ∀ᶠ y in 𝓝 S.c, ∀ t,
        deriv ((Mtr).value (Gz t) x) y =
        deriv S.qI y + t * deriv ((Mtr).value h x) y := by
      filter_upwards [(value_near Vn.H hx).eventually_nhds,
        hq.eventually (by decide),
        (Vn.h_value (x := x)).eventually (by decide)] with y hy q v t
      have e : (Mtr).value (Gz t) x =ᶠ[𝓝 y]
          S.qI + t • (Mtr).value h x := by
        rw [path, Meter.value_add, Meter.value_smul]
        exact EventuallyEq.add hy .rfl
      rw [e.deriv_eq, deriv_add (q.differentiableAt (by decide))
        ((v.differentiableAt (by decide)).const_smul t), deriv_const_smul_field, smul_eq_mul]
    exact ((Vn.Y_near hx).eventually ha).mono fun _ e => e _

/-- Surface gravity varies by the slope reading plus a
correction from the (isotropic) motion of the sheet. -/
theorem dK :
    HasDerivAt (fun z => K (Gz z) x)
      (((Mtr).read h x).2.1 + deriv (deriv S.qI) S.c * (-c/S.shot.κ)) 0 := by
  have hb : ContDiffAt ℝ 2 S.bI S.c :=
    (Vn.H.bI_cd Vn.H.double.c_lt).of_le (by exact_mod_cast Nat.le_add_left 2 n)
  have hp := Vn.H.bI_pos Vn.H.double.c_lt
  have ht : DifferentiableAt ℝ (fun z => deriv S.bI (Y z) / S.bI (Y z)) 0 := by
    have e := ((cd_deriv hb (l := 1) (by decide)).differentiableAt (by decide)).div
      (hb.differentiableAt (by decide)) hp.ne'
    rw [← Vn.Y0 (x := x)] at e
    exact e.comp (f := fun z => Y z) 0 (Vn.dY hx)
  have hlow : (Mtr).radial (Gz 0) x (Y 0) = -1 := by rw [Vn.Y0, path_zero, radial_mark Vn.H hx]
  have hv : (Mtr).value (Gz 0) x (Y 0) = 0 := by
    rw [Vn.Y0, path_zero, (at_mark Vn.H).value hx]
  have hdx : deriv ((Mtr).value (Gz 0) x) (Y 0) = S.shot.κ := by
    rw [Vn.Y0, path_zero, (value_near Vn.H hx).deriv_eq, (dq Vn.H).deriv]
  have e := ((Vn.d_dx hx).add (ht.hasDerivAt.mul (Vn.null_value hx))).neg.div
    (Vn.d_radial hx) (by rw [hlow]; norm_num)
  simp only [Pi.add_apply, Pi.neg_apply, Pi.mul_apply, hlow, hv, hdx,
    mul_zero, add_zero] at e
  refine HasDerivAt.congr_of_eventuallyEq (HasDerivAt.congr_deriv e ?_) ?_
  · simp only [Meter.read, Meter.slope, show (Mtr).x0 = S.c from rfl,
      show (Mtr).k = S.shot.κ from rfl, show (Mtr).value h x S.c = c from Vn.value _ hx]
    rw [mul_assoc (-0.02), mul_div_cancel₀ _ Vn.H.double.κ_pos.ne']
    ring
  · filter_upwards [Vn.css,
      (Vn.Y_near hx).eventually (hb.eventually (by decide)),
      (Vn.Y_near hx).eventually (hb.continuousAt.eventually (lt_mem_nhds hp))] with z hz hd hp
    exact grav_formula S _ hx
      ((hz.valid.lives 0 x 0).start.1.cd.differentiableAt (by decide))
      (hd.differentiableAt (by decide)) hp

end Variation

/-! ## I horizon marks in the steering problem -/

variable {δ ε : ℝ} (W : Stage.Show δ ε n)

/-- Shift from displacement and the isotropic control. -/
def drift (σ : ℝ → ℝ × ℝ) (a : ℝ) :=
  let S := W.stage a 0
  (σ a).2 + deriv (deriv S.qI) S.c * (-(σ a).1 / S.shot.κ)

/-- Evaluated at a variable perturbation factor to extract coefficients. -/
def vary (h : Raw Ω → Fabric) (z : Raw Ω × ℝ) :=
  path (W.stage z.1.1.1 0) (gi (h z.1)) z.2

def chamber (h : Raw Ω → Fabric) (p : Raw Ω) := vary W h (p, p.2^2)

/-- Input to pole tuning: expansion coefficient of metric family. -/
structure Prepared (k : ℕ) (σ : ℝ → ℝ × ℝ) (h : Raw Ω → Fabric) : Prop where
  order : k+5 ≤ n
  excellent : Excellent W
  iso : ContDiff ℝ k σ
  coeff : ∀ a, ∀ w ∈ rack Ω, RegAt (k+5) h ((a, w, 0), 0)
  reads : ∀ a, ∀ w ∈ rack Ω, ∀ᶠ q in 𝓝 (a, w, 0),
    Secondary.blend q.2.1 = 1 → ∀ x, rad x = 1 →
      (meterI (W.stage q.1 0)).read (gi (h (q, 0))) x =
        ((σ q.1).1, (σ q.1).2, 0) + Pole.reading (Pole.request q) x

structure Tuned (k : ℕ) (σ : ℝ → ℝ × ℝ) (h : Raw Ω → Fabric) (v : GPar Ω → Pole.Mark) : Prop where
  smooth : ∀ a, ∀ w ∈ rack Ω, ContDiffAt ℝ k v (a, w, 0)
  zero : ∀ a, ∀ w ∈ rack Ω, ∀ᶠ p in 𝓝 (a, w, 0), p.2.2 = 0 → v p = 0
  horizon : ∀ a, ∀ w ∈ rack Ω, Smooth k (chamber W h ∘ take v) (a, w, 0)
  star : ∀ a, ∀ w ∈ rack Ω, ∀ᶠ p in 𝓝 (a, w, 0),
    let g := chamber W h (take v p)
    let k₀ := (W.stage p.1 0).shot.κ + p.2.2 ^ 2 * drift W σ p.1
    Secondary.blend p.2.1 = 1 → p.2.2 ≠ 0 →
      (sky g).Star g k₀ (rates p) (k₀ + p.2.2 ^ 2 * shiftE p.2.1) (p.2.2 ^ 2)

private def hot (σ : ℝ → ℝ × ℝ) (h : Raw Ω → Fabric) (p : Raw Ω) (x : V 3) :=
  dslope (fun t => K (vary W h (p, t)) x) 0 (p.2^2) - drift W σ p.1.1

private def breeze (h : Raw Ω → Fabric) (p : Raw Ω) (x : V 3) :=
  dslope (fun t => B (vary W h (p, t)) x) 0 (p.2^2)

omit [NormedAddCommGroup Ω] [NormedSpace ℝ Ω] [Secondary Ω] in
theorem vary0 (h : Raw Ω → Fabric) (p : Raw Ω) :
    vary W h (p, 0) = gi (W.stage p.1.1 0).g :=
  Variation.path_zero

omit [NormedAddCommGroup Ω] [NormedSpace ℝ Ω] [Secondary Ω] in
theorem chamber_back (h : Raw Ω → Fabric) (p : Raw Ω) :
    chamber W h p = gi ((W.stage p.1.1 0).g + p.2^2 • h p) := by
  rw [gi, back_add, back_smul]
  rfl

private theorem pole_north : Pole.pt true = N := by
  funext i; fin_cases i <;> rfl

private theorem pole_south : Pole.pt false = -N := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;>
    simp [Pole.pt, Pole.sign, N]

private theorem axis (i : Fin 2) : Pole.axis i = hor i := by
  funext j; fin_cases i <;> fin_cases j <;> rfl

theorem star_pole {g : Met} {κ μ d e : ℝ} {H : V 3 → ℝ} {w : V 3 → V 3}
    (hr : Pole.Ready d e H w)
    (hc : (sky g).CSS g) (hf : 0 < (sky g).facing 0 N)
    (hμ : 0 < μ)
    (hh : ∀ x, rad x = 1 → K g x = κ + μ * H x)
    (hw : (sky g).wind g = μ • w) :
    (sky g).Star g κ (fun i => μ * Pole.rate d true i) (κ + μ * e) μ := by
  refine ⟨hc, hf, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx hn hs
    rw [hw, Pi.smul_apply, Pi.smul_apply, smul_eq_mul]
    exact mul_neg_of_pos_of_neg hμ (hr.lyap x hx (by
      intro b
      cases b
      · rwa [pole_south]
      · rwa [pole_north]))
  · rw [hw, Pi.smul_apply, ← pole_north, hr.pole, smul_zero]
  · rw [hw, Pi.smul_apply, ← pole_south, hr.pole, smul_zero]
  · intro i
    rw [hw, fderiv_const_smul_field, Pi.smul_apply, smul_apply, ← pole_north,
      ← axis, hr.jac, smul_smul]
  · intro i
    rw [hw, fderiv_const_smul_field, Pi.smul_apply, smul_apply, ← pole_south,
      ← axis, hr.jac, smul_smul]
    simp [Pole.rate]
  · rw [← K, ← pole_north, hh _ (Pole.rad_pt _), hr.shift, ite_eq_left rfl,
      mul_zero, add_zero]
  · rw [← K, ← pole_south, hh _ (Pole.rad_pt _), hr.shift, ite_eq_right (by decide)]

theorem smooth_slope_sq [FiniteDimensional ℝ P]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : (P × ℝ) × ℝ → V 3 → E} {q : P} {x : V 3}
    (hf : ContDiffAt ℝ (k+2 : ℕ) (Function.uncurry F) (((q, 0), 0), x)) :
    ContDiffAt ℝ (k+1 : ℕ)
      (fun z => dslope (fun t => F (z.1, t) z.2) 0 (z.1.2^2)) ((q, 0), x) := by
  let G (z : ((P × ℝ) × V 3) × ℝ) := F (z.1.1, z.2) z.1.2
  have hg : ContDiffAt ℝ (↑(k+1 : ℕ)+1) G (((q, 0), x), 0) :=
    (hf.of_le (by push_cast; exact le_rfl)).comp (((q, 0), x), 0)
      ((contDiffAt_fst.fst.prodMk contDiffAt_snd).prodMk contDiffAt_fst.snd)
  let f (z : (P × ℝ) × V 3) := (z, z.1.2^2)
  have e : f ((q, 0), x) = (((q, 0), x), 0) := by simp [f]
  have d := dslope_smooth hg
  rw [← e] at d
  exact d.comp (f := f) ((q, 0), x) (contDiffAt_id.prodMk (contDiffAt_fst.snd.pow 2))

namespace Prepared

variable {W} {σ : ℝ → ℝ × ℝ} {h : Raw Ω → Fabric}
   (hp : Prepared W k σ h)
include hp

theorem smooth_drift : ContDiff ℝ k (drift W σ) := by
  refine contDiff_iff_contDiffAt.mpr fun a => ?_
  have H := W.valid_zero a
  have hS := (W.smooth_zero a).toSoftAt
  have hc := hS.c
  have m := hp.order
  have le : ((k+1+1 : ℕ) : ℕ∞ω) ≤ ((n+2 : ℕ) : ℕ∞ω) :=
    Nat.cast_le.mpr (by omega)
  have d₁ : ContDiffAt ℝ (k+1 : ℕ) (fun z => deriv (W.stage z.1 0).qI z.2)
      (a, (W.stage a 0).c) := by
    have q := hS.qI H.double.c_lt
    refine (ContDiffAt.fderiv (f := fun z => (W.stage z.1 0).qI) (g := Prod.snd)
      (cdFamily (a := (a, (W.stage a 0).c)) contDiffAt_fst q)
      contDiffAt_snd ?_).clm_apply contDiffAt_const
    exact_mod_cast le
  have l : (k : ℕ∞ω) ≤ ((n+2 : ℕ) : ℕ∞ω) := Nat.cast_le.mpr (by omega)
  have d₂ : ContDiffAt ℝ k (fun a => deriv (deriv (W.stage a 0).qI) (W.stage a 0).c) a :=
    (ContDiffAt.fderiv (f := fun a => deriv (W.stage a 0).qI)
      (g := fun a => (W.stage a 0).c) d₁ (hc.of_le l) (by push_cast; exact le_rfl)).clm_apply
        contDiffAt_const
  have di := hp.iso.contDiffAt (x := a)
  exact di.snd.add (d₂.mul (di.fst.neg.div ((hS.κ H.toDry).of_le l) H.double.κ_pos.ne'))

private theorem beginB (p : Raw Ω) : B (vary W h (p, 0)) = 0 := by
  rw [vary0, B, sky_round (hp.excellent.css _), hp.excellent.wind]

private theorem hot_eq (p : Raw Ω) {x : V 3} (hx : rad x = 1) :
    K (chamber W h p) x = ((W.stage p.1.1 0).shot.κ + p.2^2 * drift W σ p.1.1) +
      p.2^2 * hot W σ h p x := by
  rw [hot, mul_sub, ← smul_eq_mul _ (dslope _ _ _), smul_dslope, vary0,
    K_round (W.valid_zero _) (hp.excellent.css _) hx, chamber]
  ring

private theorem wind_eq (p : Raw Ω) :
    (sky (chamber W h p)).wind (chamber W h p) = p.2^2 • breeze W h p := by
  funext x
  rw [Pi.smul_apply, breeze, smul_dslope, hp.beginB, Pi.zero_apply, sub_zero]
  rfl

variable [ParameterAPI] [RayAPI] [FiniteDimensional ℝ Ω]

private theorem vary_smooth {p : Raw Ω} (hc : RegAt (k+5) h p) :
    Smooth (k+2) (vary W h) (p, 0) := by
  let F : Raw Ω × ℝ → Fabric :=
    fun z => (W.stage z.1.1.1 0).g + z.2 • h z.1
  have he : vary W h = (fun z => gi (F z)) := by
    funext z
    simp only [F, vary, path, gi, back_add, back_smul]
  have hF : RegAt (k+5) F (p, 0) := by
    refine RegAt.add ?_ ((hc.comp contDiffAt_fst).smul contDiffAt_snd)
    exact ((W.seedAt (W.allowed p.1.1)).fst.of_le hp.order).comp
      (q := (p, 0)) (m := fun z => (z.1.1.1, 0)) (contDiffAt_fst.fst.fst.prodMk contDiffAt_const)
  have H := W.valid_zero p.1.1
  rw [he]
  refine smooth H (by omega) (hp.excellent.css _) (hp.excellent.strict _ _)
    (by simp [F]) (chamberAt_back (fun _ hx => hF.smooth hx) .i) ?_
  filter_upwards [hF.prop] with z hz
  exact fun {a} ha x => congrFun (hz.2 a ha) x

variable {a : ℝ} {w : Ω}

private theorem chamber_smooth (hw : w ∈ rack Ω) :
    Smooth (k+2) (chamber W h) ((a, w, 0), 0) := by
  have h0 := hp.vary_smooth (hp.coeff a w hw)
  refine Smooth.comp (g := vary W h) (f := fun z : Raw Ω => (z, z.2^2)) ?_
    (contDiffAt_id.prodMk (contDiffAt_snd.pow _))
  simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using h0

variable [CSSAPI]

private theorem base {q : Knob Ω} (hc : RegAt (k+5) h (q, 0))
    (hr : ∀ x, rad x = 1 → (meterI (W.stage q.1 0)).read (gi (h (q, 0))) x =
        ((σ q.1).1, (σ q.1).2, 0) + Pole.reading (Pole.request q) x) :
    ∀ x, rad x = 1 →
      hot W σ h (q, 0) x = Pole.heat (Pole.request q) x ∧
      breeze W h (q, 0) x = Pole.wind (Pole.request q) x := by
  have hv : Variation n (W.stage q.1 0) (gi (h (q, 0))) (σ q.1).1 := by
    refine ⟨W.valid_zero _, hp.excellent.css _, hp.excellent.wind _, ?_, ?_, ?_⟩
    · have d := (chamberAt_back (p := (q, (0:ℝ))) (fun _ hx => hc.smooth hx) .i).of_le
        (j := 1) (by omega)
      exact contDiff_iff_contDiffAt.mpr fun x =>
        (d x).comp x (contDiffAt_const.prodMk contDiffAt_id)
    · intro x hx; simp [hr x hx, Pole.reading]
    · exact ((hp.vary_smooth hc).of_le (k := 2) (by omega)).comp
        (f := fun z => ((q, 0), z)) (contDiffAt_const.prodMk contDiffAt_id)
  intro x hx
  simp only [hot, breeze, zero_pow (by decide : (2 : ℕ) ≠ 0), vary, dslope_same]
  rw [(hv.dK hx).deriv, (hv.dB hx).deriv, hr x hx]
  simp only [drift, Pole.reading, Prod.snd_add, Prod.fst_add, zero_add, neg_neg]
  exact ⟨by ring, trivial⟩

private theorem model (hw : w ∈ rack Ω) :
    ∀ᶠ p in 𝓝 ((a, w, 0), 0), Secondary.blend p.1.2.1 = 1 → Pole.Model k (hot W σ h) (breeze W h) p := by
  let p₀ : Raw Ω := ((a, w, 0), 0)
  have hc := hp.coeff a w hw
  have hv := hp.vary_smooth hc
  have hs : ∀ᶠ p in 𝓝 p₀, ∀ x ∈ {x : V 3 | rad x = 1},
      ContDiffAt ℝ k (Function.uncurry (hot W σ h)) (p, x) ∧
      ContDiffAt ℝ (k+1 : ℕ) (Function.uncurry (breeze W h)) (p, x) := by
    refine (isCompact_rad_eq _).eventually_forall_of_forall_eventually fun x hx => ?_
    have hA : ContDiffAt ℝ k (Function.uncurry (hot W σ h)) (p₀, x) :=
      ((smooth_slope_sq (F := fun z => K (vary W h z)) (hv.grav x hx)).of_le
        (by exact_mod_cast Nat.le_succ k)).sub
        (hp.smooth_drift.comp_contDiffAt _ contDiffAt_fst.fst.fst)
    have hB := smooth_slope_sq (F := fun z => B (vary W h z)) (hv.wind x hx)
    exact (hA.eventually (by simp)).and (hB.eventually (by simp))
  filter_upwards [hs, hc.eventually,
    (hp.chamber_smooth (a := a) hw).horizon,
    (continuous_fst.tendsto p₀).eventually (hp.reads a w hw)] with p hs hc ch hr hd
  have sm (x) (hx : rad x = 1) :
      ContDiffAt ℝ (k+1) (Function.uncurry (breeze W h)) (p, x) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (hs x hx).2
  rcases p with ⟨q, l⟩
  by_cases hl : l = 0
  · subst l
    have hb := hp.base hc (hr hd)
    refine ⟨fun x hx => (hs x hx).1, sm, fun x hx => ?_, fun _ => hb⟩
    rw [(hb x hx).2, Pole.dot_wind]
  · refine ⟨fun x hx => (hs x hx).1, sm, fun x hx => ?_, fun hn => (hl hn).elim⟩
    have e := ch.1.laws.tang hx
    rw [hp.wind_eq, Pi.smul_apply, dotProduct_smul, smul_eq_mul] at e
    exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero _ hl)

theorem tune (hk : 1 ≤ k) : ∃ v, Tuned W k σ h v := by
  obtain ⟨v, t⟩ := exists_tune hk (fun _ _ hw => hp.model hw)
  have hz (a) (w) (hw : w ∈ rack Ω) : take v (a, w, 0) = ((a, w, 0), 0) := by
    rw [take, (t a w hw).zero]
  have hor (a) (w) (hw : w ∈ rack Ω) : Smooth k (chamber W h ∘ take v) (a, w, 0) := by
    refine Smooth.comp (g := chamber W h) (f := take v) ?_ (take_cd (t a w hw).cd)
    rw [hz a w hw]
    exact (hp.chamber_smooth hw).of_le (by omega)
  refine ⟨v, fun _ _ hw => (t _ _ hw).cd,
    fun a w hw => (t a w hw).models.mono fun _ e => e.1, hor, fun a w hw => ?_⟩
  let f (p : GPar Ω) := sky (chamber W h (take v p))
  have hf : f (a, w, 0) = roundI := by
    simp only [f, hz a w hw, chamber, zero_pow (by decide : (2:ℕ) ≠ 0),
      vary0, sky_round (hp.excellent.css _)]
  filter_upwards [(hor a w hw).horizon, (t a w hw).models,
    (hor a w hw).facing_north hf] with p e tune face
  exact fun he hl => star_pole (tune.2 he) e.1 face (sq_pos_of_ne_zero hl)
    (fun _ hx => hp.hot_eq _ hx) (hp.wind_eq _)

end Prepared

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Steer.Sky
