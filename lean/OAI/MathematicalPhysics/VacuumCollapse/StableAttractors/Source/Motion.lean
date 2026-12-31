module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.FrameTapes
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.FrameTapes -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.FM

-- internal

/-!
# Frame dynamics and the infinitesimal moving-frame identity

`Frame.variation`: differentiate the alignment error along a frame change.
This is the recentering identity before closure to matching derivatives.
`Frame.fderiv_error` for aligned velocity, then `Frame.lin_eq` and
`hasDerivAt_action_iff`: the linearized frame ODE becomes, in action
coordinates, the triangular system given by the contact adjoint
on matching derivatives (plus metric forcing minus rate target).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source

set_option autoImplicit false
open scoped Accelerate FastAdditive

public section
noncomputable section

open scoped EO Est

open Filter Topology Cyl

variable {c : Config} {k : ℕ∞} {t : ℝ}

/-! ### Smooth dependence. The velocity only reads a finite metric tape. -/

open FJ -- internal

theorem poseVel_eq {z : Pose c} (hz : z.Valid) {g : X 3 → Mat 4}
    (hg : CAt ((c.N : ℕ∞)+1) g z.center) (ht : Temporal (g z.center)) (v : Rates) :
    poseVel g v z = poseVelTape (tape (c.N+1) g z.center) v z := /-impl-/ by
  have h := Twin.eval (n := c.N+1) (f := g) (x := z.center) (by simpa using hg) z.center
  simp only [Nat.cast_add, Nat.cast_one] at h
  exact jeq_vel hz ⟨h.left, h.right, h.jets⟩ ht v

theorem smooth_poseVelTape {z : Pose c} (hz : z.Valid)
    {b : Tape (Fin 3) (Mat 4) (c.N+1)} (ht : Temporal b.value) (v : Rates) :
    CAt ⊤ (fun p => poseVelTape p.1 p.2.1 p.2.2) (b, v, z) := /-impl-/ by
  have he := Space.model (k := ⊤) (p := (b, v, z)) contDiffAt_snd.snd hz contDiffAt_fst ht
  exact Space.vel (k := ⊤) (by simpa using he) contDiffAt_snd.fst

theorem frameVel_eq {z : Frame c} (hz : z.Valid) {g : GField}
    (hg : TemporalAt ((c.N : ℕ∞)+1) g (z.1.event t)) (v : Rates) :
    frameVel g v t z = frameVelTape (tape (c.N+1) g (z.1.event t)) v z := /-impl-/ by
  have h := Twin.eval (n := c.N+1) (f := g) (x := z.1.event t)
    (by simpa using hg.smooth) (z.1.event 0)
  simp only [Nat.cast_add, Nat.cast_one] at h
  exact h.vel hz hg.temporal v

theorem smooth_frameVelTape {z : Frame c} (hz : z.Valid)
    {b : Tape (Fin 4) (Mat 4) (c.N+1)} (ht : Temporal b.value) (v : Rates) :
    CAt ⊤ (fun p => frameVelTape p.1 p.2.1 p.2.2) (b, v, z) := /-impl-/ by
  have he := Plot.model (k := ⊤) (p := (b, v, z)) contDiffAt_snd.snd hz contDiffAt_fst ht
  exact Plot.vel (k := ⊤) (he.lower le_top) contDiffAt_snd.fst

variable {z : Frame c} {g : GField}

-- begin internal

private theorem herePlot (hz : z.Valid) (hg : TemporalAt k g (z.1.event t)) :
    Plot k (fun _ => z) (fun _ => g) (fun _ => t) (0 : ℝ) :=
  Plot.static (t := fun _ => t) (z := fun _ => z)
    hg.smooth hg.temporal hz contDiffAt_const contDiffAt_const

-- end internal

theorem Frame.h_reg (hz : z.Valid) (w : Frame c) (hg : TemporalAt k g (z.1.event t)) :
    CAt k (z.h w g t) pole := /-impl-/
  ((herePlot hz hg).h (contDiffAt_const (c := w))).right

theorem Frame.spin_reg (hz : z.Valid) (w : Frame c)
    (hg : TemporalAt (k+1) g (z.1.event t)) :
    CAt k (z.spin w g t) pole := /-impl-/
  ((herePlot hz hg).spin (contDiffAt_const (c := w))).right

theorem frameVel_reg (hz : z.Valid) (v : Rates)
    (hg : TemporalAt (k + c.N + 1) g (z.1.event t)) :
    CAt k (fun q => frameVel g q.1 q.2.1 q.2.2) (v, t, z) := /-impl-/ by
  have hp : Plot (k+c.N+1) (fun q => q.2.2) (fun _ => g) (fun q => q.2.1) (v, t, z) :=
    Plot.static hg.smooth hg.temporal hz contDiffAt_snd.snd contDiffAt_snd.fst
  exact hp.vel contDiffAt_fst

/-! ### Velocity, alignment, Hamiltonian -/

-- begin internal

private theorem error_eq_aux (hz : z.Valid) (v : Rates) (w : Frame c)
    (hr : CAt ((c.N : ℕ∞)+1) (z.h 0 g t) pole) :
    z.error w g v t = z.action (frameVel g v t z - w) := by
  have he : z.h w g t = z.h 0 g t - fiber (z.1.field w.1) := by
    funext u
    have hz : fiber (z.1.field 0) u = 0 := by
      simp [fiber, Pose.field, Pose.dt]
    simp [Frame.h, Pose.h, hz]
  apply Prod.ext
  · change read c _ - (target c v).1 = z.1.action _
    rw [he, read_sub _ hr
      (fiber_reg ((hz.field_reg _ _).lower le_top))]
    rw [← hz.iso_apply, Prod.fst_sub, map_sub, hz.iso_apply, hz.iso_apply]
    unfold frameVel poseVel; dsimp only
    rw [hz.action_unaction]
    exact sub_right_comm ..
  · exact sub_right_comm ..

-- end internal

theorem Frame.error_eq (hz : z.Valid) (v : Rates) (w : Frame c)
    (hg : TemporalAt ((c.N : ℕ∞)+1) g (z.1.event t)) :
    z.error w g v t = z.action (frameVel g v t z - w) := /-impl-/
  error_eq_aux hz v w (Frame.h_reg hz _ hg)

theorem Frame.error_zero (hz : z.Valid) (v : Rates) (w : Frame c)
    (hg : TemporalAt ((c.N : ℕ∞)+1) g (z.1.event t)) :
    z.error w g v t = 0 ↔ w = frameVel g v t z := /-impl-/ by
  rw [Frame.error_eq hz v w hg, ← hz.frameIso_apply, map_eq_zero_iff _ hz.frameIso.injective,
      sub_eq_zero, eq_comm]

theorem Frame.pp_neg (hz : z.Valid) (w : Frame c) (hg : TemporalAt 2 g (z.1.event t))
    (i : Fin 2) : pp (z.h w g t) pole i i < 0 := /-impl-/
  FM.pp_neg hz w.1 hg.temporal (Frame.h_reg hz w hg) i

theorem Frame.aligned (hz : z.Valid) (v : Rates)
    (hg : TemporalAt ((c.N : ℕ∞)+2) g (z.1.event t)) :
    let w := frameVel g v t z
    Aligned c v (z.h w g t) (z.spin w g t) := /-impl-/ by
  intro w
  refine ⟨sub_eq_zero.mp ?_, Frame.h_reg hz _ hg,
    Frame.spin_reg hz _ (hg.of_le (by enat_omega))⟩
  exact (Frame.error_zero hz v w (hg.of_le (by enat_omega))).mpr rfl

/-- Moving Hamiltonian formula at points of the ratio section. -/
theorem pose_h_eq {p : ℝ → Pose c} (hp : CAt 1 p t)
    (hz : (p t).Valid) (u : Stage)
    (hg : Temporal (g (chart p (X.cons t u.1)))) :
    (p t).h (deriv p t) (fun x => g (X.cons t x)) u =
      -Ray.ham (pullMetric (chart p) g (X.cons t u.1)) 0 (-X.cons 1 u.2) := /-impl-/
  (FM.pull hp hz hg).2

-- begin internal

private theorem tend_event {p : Pose c} (hz : p.Valid) (t : ℝ) :
    Tendsto (fun u : Stage => X.cons t (p.fwd u.1)) (𝓝 pole) (𝓝 (p.event t)) := by
  have he : CAt ⊤ (fun u : Stage => X.cons t (p.fwd u.1)) pole := by
    have hh := hz.fwd_reg pole.1
    est
  exact he.continuousAt

-- end internal

/-- In chart, Hamiltonian readout equals target plus action applied
to the pose velocity mismatch. -/
theorem pose_skew {p : ℝ → Pose c} (hp : CAt 1 p t) (hz : (p t).Valid)
    (hg : TemporalAt ((c.N : ℕ∞)+1) g ((p t).event t)) (v : Rates) :
    read c (fun u => -Ray.ham (pullMetric (chart p) g (X.cons t u.1)) 0 (-X.cons 1 u.2)) -
      (target c v).1 =
    (p t).action (poseVel (fun x => g (X.cons t x)) v (p t) - deriv p t) := /-impl-/ by
  refine Eq.trans ?_ (congrArg Prod.fst
    (Frame.error_eq (z := (p t, 0)) hz v (deriv p t, 0) hg))
  apply congrArg (fun x : Pose c => x - (target c v).1)
  apply read_congr
  filter_upwards [(tend_event hz t).eventually hg.eventually_temporal] with u hu
  exact (pose_h_eq hp hz u (by simpa [chart])).symm

/-- The drive field in contact and radial variables. -/
theorem Frame.drive_cot (hz : z.Valid) (w : Frame c) (κ : ℝ) (u : Stage)
    (hg : TemporalAt 1 g (X.cons t (z.1.fwd u.1))) :
    let a := z.1.cot (lift u)
    let h := z.h w g t
    Cyl.drive g κ t a =
      fderiv ℝ (fun q : Frame c × Stage => q.1.1.cot (lift q.2)) (z, u) (w, drift h u) +
        (0, (κ - pd (.inl 0) h u) • a.2) := /-impl-/
  FM.drive hz w κ hg

theorem ray_sol {z : ℝ → Frame c} (hz : (z t).Valid) {v : Rates}
    (hg : TemporalAt ((c.N : ℕ∞)+2) g ((z t).1.event t))
    (hd : HasDerivAt z (frameVel g v t (z t)) t) :
    HasDerivAt (fun s => (z s).1.ray) (Cyl.drive g v.κ t (z t).1.ray) t := /-impl-/ by
  have ha := Frame.aligned hz v hg
  change HasDerivAt _ (Cyl.drive _ _ _ (FM.Θ (z t, pole))) _
  rw [FM.drive (u := pole) hz (frameVel g v t (z t)) _ (hg.of_le (by enat_omega)), ha.vert,
    ha.drift_zero, sub_self, zero_smul, Prod.mk_zero_zero, add_zero]
  exact (((Run.here hd).pair (Run.const pole)).map (FM.theta_reg hz _)).der

theorem smooth_coeffTape (hz : z.Valid)
    {b : Tape (Fin 4) (Mat 4) (c.N+2)} (ht : Temporal b.value) (v : Rates) :
    CAt ⊤ (fun p => coeffTape p.1 p.2.1 p.2.2) (b, v, z) := /-impl-/ by
  have he := Plot.model (k := ⊤) (p := (b, v, z)) contDiffAt_snd.snd hz contDiffAt_fst ht
  exact he.coeff contDiffAt_snd.fst

theorem Frame.coeff_eq (hz : z.Valid) (v : Rates) (hg : TemporalAt ((c.N : ℕ∞)+2) g (z.1.event t)) :
    z.coeff g v t = coeffTape (tape (c.N+2) g (z.1.event t)) v z := /-impl-/ by
  have h := Twin.eval (n := c.N+2) (f := g) (x := z.1.event t)
    (by simpa using hg.smooth) (z.1.event 0)
  simp only [Nat.cast_add, Nat.cast_ofNat] at h
  exact h.coeff hz hg.temporal v

/-! ### First variation -/

-- begin internal

open FM

private theorem readPair {h R : ℝ → Stage → ℝ} {B : Stage → ℝ}
    (hh : CAt ((c.N : ℕ∞)+2) (Function.uncurry h) (0, pole))
    (hr : CAt ((c.N : ℕ∞)+2) (Function.uncurry R) (0, pole))
    (he : ∀ᶠ u in 𝓝 pole, deriv (fun r => h r u) 0 = B u - deriv (fun r => R r u) 0) :
    HasDerivAt (fun r => read c (h r) + read c (R r)) (read c B) 0 := by
  refine ((hasDerivAt_read c hh).add (hasDerivAt_read c hr)).congr_deriv ?_
  rw [← read_add]
  · exact read_congr c (he.mono fun _ h => eq_sub_iff_add_eq.mp h)
  · exact (hh.pd_fst () (by enat_omega)).right
  · exact (hr.pd_fst () (by enat_omega)).right

-- To differentiate in the direction (dz,dw) based at (z,w), add the
-- *swap* term: derivative of the action at (z,dz) along (w,dw).
-- This gives a pure bracket. Work along lines; see FM.h_der / spin_der.

private theorem variation_line (hz : z.Valid) (hg : TemporalAt ((c.N : ℕ∞)+2) g (z.1.event t))
    (w dz dw : Frame c) :
    HasDerivAt (fun r => extract c ((line z dz r).h (line w dw r) g t)
      ((line z dz r).spin (line w dw r) g t) + (line z w r).action (line dz dw r))
      (extract c (bracket (z.h w g t) (R z.1 dz.1))
        (bracketSpin (z.h w g t) (z.spin w g t) (R z.1 dz.1) (fun _ => dz.2))) 0 := by
  have hf : Plot ((c.N : ℕ∞)+2) (line z dz) (fun _ => g) (fun _ => t) 0 :=
    Plot.static (by simpa using hg.smooth) (by simpa using hg.temporal) (by simpa)
      ((line_reg _ _ _).lower le_top) contDiffAt_const
  have hw := (line_reg w dw 0).lower (l := (c.N : ℕ∞)+2) le_top
  have hh := hf.h hw
  have hr : CAt ((c.N : ℕ∞)+2)
      (Function.uncurry (fun r => R (line z.1 w.1 r) (line dz.1 dw.1 r))) (0, pole) :=
    generator ((line_reg _ _ _).lower le_top) (by simpa) ((line_reg _ _ _).lower le_top)
  have hs := (hf.lower (l := 1+1) (by enat_omega)).spin (hw.lower (by enat_omega))
  have hd := (left hs).diff1.hasDerivAt.add (line_run dz dw).der.snd
  rw [FM.spin_der hz w dz dw (hg.of_le (by enat_omega)), sub_add_cancel] at hd
  unfold extract bracketSpin; simp only [fderiv_fun_const, Pi.zero_apply, zero_apply, sub_zero]
  refine (readPair hh hr ?_).prodMk hd
  filter_upwards [(tend_event hz t).eventually (hg.eventually (by simp))] with u hu
  exact h_der hz w.1 dz.1 dw.1 (hu.of_le (by enat_omega))

-- end internal

/-- Core variation identity at arbitrary velocity; before triangular closure. -/
theorem Frame.variation (hz : z.Valid) (v : Rates) (hg : TemporalAt ((c.N : ℕ∞)+2) g (z.1.event t))
    (w dz dw : Frame c) :
    let R := fiber (z.1.field dz.1)
    let h := z.h w g t
    let σ := z.spin w g t
    fderiv ℝ (fun p : Frame c × Frame c => p.1.error p.2 g v t) (z, w) (dz, dw) =
      extract c (bracket h R) (bracketSpin h σ R (fun _ => dz.2)) -
        fderiv ℝ (Function.uncurry Frame.action) (z, dz) (w, dw) := /-impl-/ by
  have hf : Plot (1+(c.N : ℕ∞)+1) Prod.fst (fun _ => g) (fun _ => t) (z, w) :=
    Plot.static (hg.smooth.lower (by enat_omega)) hg.temporal hz contDiffAt_fst contDiffAt_const
  have he := (hf.error contDiffAt_snd (contDiffAt_const (c := v))).diff1
  have ha := (hz.smooth_frameAction dz).diff (by simp)
  have d := (((line_run z dz).pair (line_run w dw)).map he).der
  have d' := (((line_run z w).pair (line_run dz dw)).map ha).der
  dsimp only
  apply eq_sub_iff_add_eq.mpr
  apply (d.add d').unique
  apply ((variation_line hz hg w dz dw).sub_const (target c v)).congr_of_eventuallyEq
  exact Eventually.of_forall (fun r => sub_add_eq_add_sub ..)

theorem Frame.fderiv_error (hz : z.Valid) (v : Rates)
    (hg : TemporalAt ((c.N : ℕ∞)+2) g (z.1.event t)) (hn : 2 ≤ c.N)
    (dz dw : Frame c) :
    let w := frameVel g v t z
    fderiv ℝ (fun p : Frame c × Frame c => p.1.error p.2 g v t) (z, w) (dz, dw) =
      z.coeff g v t (z.action dz) -
        fderiv ℝ (Function.uncurry Frame.action) (z, dz) (w, dw) := /-impl-/ by
  intro w
  rw [Frame.variation hz v hg]
  have hr := fiber_reg (u := pole) (hz.field_reg dz.1 _)
  have he := (Frame.aligned hz v hg).ad_extract hn (hr.lower le_top)
      (contDiffAt_const (c := dz.2))
  exact congrArg (fun x => x - _) he.symm

theorem linFrameVel_zero (hz : z.Valid) (v : Rates)
    (hg : TemporalAt ((c.N : ℕ∞)+2) g (z.1.event t)) (dz : Frame c) :
    linFrameVel g 0 v 0 t z dz = fderiv ℝ (frameVel g v t) z dz := /-impl-/ by
  have hf : Plot (1+(c.N : ℕ∞)+1) id (fun _ => g) (fun _ => t) z :=
    Plot.static (hg.smooth.lower (by enat_omega)) hg.temporal hz contDiffAt_id contDiffAt_const
  have he := (hf.vel (contDiffAt_const (c := v))).diff1
  unfold linFrameVel; simp only [smul_zero, add_zero]
  exact ((line_run z dz).map he).der.deriv

variable {dg : GField}

-- begin internal

private theorem linePlot {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {x : P → Frame c} {a : P → ℝ} {p : P}
    (hz : z.Valid) (hg : TemporalAt k g (z.1.event t)) (hd : CAt k dg (z.1.event t))
    (ex : x p = z) (ea : a p = 0)
    (hx : CAt k x p) (ha : CAt k a p) :
    Plot k x (fun q => g + a q • dg) (fun _ => t) p := by
  subst z
  refine ⟨hx, hz, contDiffAt_const, ?_, by simpa [ea] using hg.temporal⟩
  have hf := hg.smooth
  unfold Function.uncurry; simp only [Pi.add_apply, Pi.smul_apply]; est

-- end internal

-- The drive identities here specialize to symmetric variations throughout for uniformity.

set_option linter.unusedVariables false in
theorem Frame.hasDerivAt_drive (hz : z.Valid) (w : Frame c) (v : Rates)
    (hg : TemporalAt ((c.N : ℕ∞)+2) g (z.1.event t))
    (hd : CAt ((c.N : ℕ∞)+2) dg (z.1.event t)) (hs : ∀ᶠ x in 𝓝 (z.1.event t), (dg x).Symm) :
    HasDerivAt (fun a : ℝ => z.error w (g + a • dg) v t) (z.drive g dg t) 0 := /-impl-/ by
  clear hs
  have hf := linePlot (x := fun _ => z) (a := id) (p := (0 : ℝ))
    hz hg hd rfl rfl contDiffAt_const contDiffAt_id
  have hh := hasDerivAt_read c (hf.h (contDiffAt_const (c := w)))
  have hσ := left ((hf.lower (l := 1+1) (by enat_omega)).spin (contDiffAt_const (c := w)))
  unfold Frame.drive Frame.error
  have de := (hh.prodMk hσ.diff1.hasDerivAt).sub_const (target c v)
  dsimp only [Frame.h, Pose.h, Frame.spin, id_eq] at de ⊢
  simp only [deriv_sub_const] at de ⊢
  exact de

theorem Frame.lin_eq (hz : z.Valid) (v dv : Rates)
    (hg : TemporalAt ((c.N : ℕ∞)+2) g (z.1.event t))
    (hd : CAt ((c.N : ℕ∞)+2) dg (z.1.event t)) (hs : ∀ᶠ x in 𝓝 (z.1.event t), (dg x).Symm)
    (hn : 2 ≤ c.N) (dz : Frame c) :
    fderiv ℝ (Function.uncurry Frame.action) (z, dz)
        (frameVel g v t z, linFrameVel g dg v dv t z dz) =
      z.coeff g v t (z.action dz) + z.drive g dg t - target c dv := /-impl-/ by
  let w := frameVel g v t z
  let dw := linFrameVel g dg v dv t z dz
  let Z := line z dz
  let W r := frameVel (g+r • dg) (line v dv r) t (Z r)
  let E (p : (Frame c × Frame c) × ℝ) := p.1.1.error p.1.2 (g+p.2 • dg) v t
  have rz := line_run z dz
  have hf := linePlot (a := id) hz hg hd rz.eq rfl ((line_reg _ _ _).lower le_top) contDiffAt_id
  have hw : CAt 1 W 0 :=
    Plot.vel (k := 1) (hf.lower (by enat_omega)) ((line_reg _ _ _).lower le_top)
  have rw : Run 0 W w dw := ⟨by simp [W, w, Z], hw.diff1.hasDerivAt⟩
  have he : DifferentiableAt ℝ E ((z, w), 0) := by
    have hp := linePlot (p := ((z, w), (0 : ℝ))) (x := fun p => p.1.1) (a := Prod.snd)
      hz hg hd rfl rfl contDiffAt_fst.fst contDiffAt_snd
    exact (Plot.error (k := 1) (hp.lower (by enat_omega)) contDiffAt_fst.snd
      (contDiffAt_const (c := v))).diff1
  -- E varies frame, velocity, and metric; thus along the rate line
  -- it equals exactly the target change.
  have all : HasDerivAt (fun r => E ((Z r, W r), r)) (target c dv) 0 := by
    apply (Run.line 0 (target c dv)).der.congr_of_eventuallyEq
    have hv := (continuousAt_fst.tendsto.comp rz.tend).eventually hz.eventually
    filter_upwards [hv, right_ev (hf.h (contDiffAt_const (c := 0))) (by simp)] with r hzr hr
    have hv : (Z r).Valid := hzr
    have h0 := error_eq_aux hv (line v dv r) (W r) (hr.lower (by enat_omega))
    rw [id_eq, sub_self, ← hv.frameIso_apply, map_zero] at h0
    unfold E; dsimp only; unfold Frame.error at h0 ⊢
    rw [sub_eq_zero.mp h0]
    simp only [line, ← targetL_apply, map_add, map_smul]
    abel
  -- Split this identity into frame/velocity changes and metric change alone.
  have h1 := (((rz.pair rw).pair (Run.here (hasDerivAt_id' (0 : ℝ)))).map he).der.unique all
  rw [fderiv_split he, fderiv_apply_one_eq_deriv] at h1
  unfold E at h1; simp only [zero_smul, add_zero] at h1
  rw [(Frame.hasDerivAt_drive hz w v hg hd hs).deriv,
    Frame.fderiv_error hz v hg hn dz dw] at h1
  rw [← h1]; abel

theorem hasDerivAt_action_iff {z dz : ℝ → Frame c} {v dv : Rates}
    (hv : (z t).Valid) (hn : 2 ≤ c.N)
    (hg : TemporalAt ((c.N : ℕ∞)+2) g ((z t).1.event t))
    (hd : CAt ((c.N : ℕ∞)+2) dg ((z t).1.event t))
    (hs : ∀ᶠ x in 𝓝 ((z t).1.event t), (dg x).Symm)
    (hz : HasDerivAt z (frameVel g v t (z t)) t) (e : Frame c) :
    HasDerivAt (fun s => (z s).action (dz s))
      ((z t).coeff g v t ((z t).action (dz t)) + (z t).drive g dg t - target c dv +
        (z t).action e) t ↔
      HasDerivAt dz (linFrameVel g dg v dv t (z t) (dz t) + e) t := /-impl-/ by
  have ha := (hv.smooth_frameAction (dz t)).diff (by simp)
  have split (a : Frame c) :
      fderiv ℝ (Function.uncurry Frame.action) (z t, dz t) (frameVel g v t (z t), a)
        = fderiv ℝ (fun x => x.action (dz t)) (z t) (frameVel g v t (z t)) + hv.frameIso a := by
    rw [fderiv_uncurry ha, ← funext hv.frameIso_apply, hv.frameIso.fderiv]; rfl
  rw [← Frame.lin_eq hv v dv hg hd hs hn, ← hv.frameIso_apply, split, add_assoc, ← map_add]
  constructor
  · intro h
    -- Recover differentiability, then solve by the chain rule.
    have hu := (hv.smooth_frameUnaction ((z t).action (dz t))).diff (by simp)
    have hy := (((Run.here hz).pair (Run.here h)).map hu).der.differentiableAt
    have dy : DifferentiableAt ℝ dz t := by
      apply hy.congr_of_eventuallyEq
      filter_upwards [(continuousAt_fst.tendsto.comp hz.continuousAt).eventually hv.eventually]
        with s hs
      exact (Frame.Valid.frameUnaction_action (z := z s) hs _).symm
    have e := h.unique (((Run.here hz).pair (Run.here dy.hasDerivAt)).map ha).der
    rw [split] at e
    rw [hv.frameIso.injective (add_left_cancel e)]
    exact dy.hasDerivAt
  · intro h
    rw [← split]
    exact (((Run.here hz).pair (Run.here h)).map ha).der

theorem Frame.drive_zero (z : Frame c) (g : GField) (t : ℝ) :
    z.drive g 0 t = 0 := /-impl-/ by
  simpa [Frame.drive, extract] using! read_smul c (contDiffAt_const (c := 0)) 0

/-- In particular, transfer tangent evolution to action coordinates. -/
theorem hasDerivAt_action {z dz : ℝ → Frame c} {v dv : Rates}
    (hv : (z t).Valid) (hn : 2 ≤ c.N)
    (hg : TemporalAt ((c.N : ℕ∞)+2) g ((z t).1.event t))
    (hz : HasDerivAt z (frameVel g v t (z t)) t)
    (hy : HasDerivAt dz (linFrameVel g 0 v dv t (z t) (dz t)) t) :
    HasDerivAt (fun s => (z s).action (dz s))
      ((z t).coeff g v t ((z t).action (dz t)) - target c dv) t := /-impl-/ by
  have h := hasDerivAt_action_iff (dg := 0) (dz := dz) (dv := dv) hv hn hg contDiffAt_const
    (Eventually.of_forall fun _ _ _ => rfl) hz 0
  rw [Frame.drive_zero, ← hv.frameIso_apply 0, map_zero] at h
  simp only [add_zero] at h
  exact h.mpr hy

/-- Explicit Hamiltonian part of the drive. -/
theorem Frame.drive_pose (hz : z.Valid) (hg : TemporalAt 0 g (z.1.event t))
    (hs : ∀ᶠ x in 𝓝 (z.1.event t), (dg x).Symm) :
    (z.drive g dg t).1 = read c (fun u =>
      let a := z.1.cot (lift u)
      let x := X.cons t a.1
      let V := Ray.vel (g x) 0 a.2
      Ray.clock (g x) 0 a.2 / 2 * (dg x).bil V V) := /-impl-/ by
  apply read_congr
  filter_upwards [(tend_event hz t).eventually hs,
    (tend_event hz t).eventually hg.eventually_temporal] with u hu htu
  let a := z.1.cot (lift u)
  let x := X.cons t a.1
  change (dg x).Symm at hu
  change Temporal (g x) at htu
  have hr := (Ray.radicand_zero_pos htu).mpr (cot_ne hz u)
  have d := (((Run.line (g x) (dg x)).pair ((Run.const 0).pair (Run.const a.2))).map
    ((Ray.ham_reg htu hr).diff (by simp))).der
  have e := (d.neg.sub_const (fiber (z.1.field 0) u)).deriv
  rw [Ray.fderiv_ham htu hr hu] at e
  refine e.trans ?_
  change -(Ray.delta (g x) 0 a.2 (dg x) 0 + _) =
    Ray.clock (g x) 0 a.2 / 2 * (dg x).bil _ _
  simp [Ray.delta, x, a]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source
