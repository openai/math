module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineDegreeSensor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineMainAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveMachineLoadAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.SolverMotion
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.SolverAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Replay
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KS3.WaveMachineMainAzimuth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# The lens

Here we prove the mapping properties of the sensor of a regular
filling in station variables, as needed in the reflecting device
proof (ADS; imech and radial echo).

A key consideration is gauge ambiguity, e.g. a change in width of
the coordinate collar. We show that the sensor does not actually
see it. The argument also yields rotational covariance.

## Infinitesimal formula
Take an analytic arc of regular fillings. If its momentum variation
is given by a rotation, so is the induced variation of the sensor.

Indeed, their metric variation minus the rotational variation is
in the kernel of the Jacobi boundary-value problem, hence a pure
gauge; the result follows by gauge invariance of the sensor. The
infinitesimal gauge satisfies the necessary conditions even at the
center, since we preserve spatial inversion symmetry.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lens

set_option autoImplicit false

noncomputable section

open ZoomCalc Screen Echo Lab WGeo WGeo.Sensor

section

variable [Zoom]

/-- Constancy from vanishing rate of change stepwise. -/
private theorem eq_of_step [IntegrationTheory]
    {f : K → K} {a : K} (hl : Lifts f) (ha : a ≠ 0)
    (h : ∀ x, HasDifZ (fun t => f (x + t * a)) 0 1 0) (x y : K) :
    f x = f y := by
  have lift : Lifts (fun t => f (t * a)) :=
    hl.comp (.mul .id (.const a)) (fun _ _ => Set.mem_univ _)
  have dif (x : K) : HasDifZ (fun t => f (t * a)) x 1 0 := by
    simpa only [HasDifZ, zero_add, zero_mul, add_zero, add_mul] using h (x * a)
  simpa only [div_mul_cancel₀ _ ha] using
    eq_of_hasDifZ_zero (a := y / a) (b := x / a)
      (lift.mono (Set.subset_univ _)) (fun t _ => dif t)

/-- Differentiate two simultaneous variations. -/
private theorem hasDifZ_diag [ArcTheory] {A : Type} [AddCommGroup A]
    [Module K A] [Prices A] [Arcs A] [Cart A]
    (f : K → K → A) {a b : A}
    (h₁ : ∀ t ∈ delta, Arc (fun s => f s t))
    (h₂ : ∀ s ∈ delta, Arc (fun t => f s t))
    (ha : HasDifZ (fun s => f s 0) 0 1 a)
    (hb : HasDifZ (fun t => f 0 t) 0 1 b) :
    HasDifZ (fun s => f s s) 0 1 (a + b) := by
  have h : HolAt (Function.uncurry f) (0,0) := by
    refine ⟨0, ?_⟩
    simp only [disc_prod, ← delta_eq_disc]
    exact hol_prod (fun s hs => (h₂ s hs).hol) (fun t ht => (h₁ t ht).hol)
  have i : HasDifZ (fun s : K => s) 0 1 1 := .id
  have c : HasDifZ (fun _ : K => (0 : K)) 0 1 0 := .const _
  rw [ha.uniq ((i.pair c).comp h), hb.uniq ((c.pair i).comp h),
    ← h.difZ_dir_add, Prod.mk_add_mk, add_zero, zero_add]
  exact (i.pair i).comp h

end

section

variable [Request] [Design] [Block] [Loom]
open scoped Matrix

private abbrev cost : ℝ := c 114

private theorem axis_zero {P : Plan} {k w : ℝ} {Y : TField (KV 4)}
    (h : P.Gauge k w Y) (θ t) :
    space (Y θ (ktx t 0)) = 0 := by
  have he := h.invt θ t 0 (by
    change space (ktx t 0) ⬝ᵥ space (ktx t 0) ≤ 1
    rw [show space = ksp by rfl, ksp_ktx]
    simp)
  rw [neg_zero] at he
  funext i
  have hi := congrFun he i.succ
  simp only [mirDisk, Matrix.mulVec_diagonal, Fin.cons_succ, Pi.neg_apply,
    Pi.one_apply, neg_one_mul] at hi
  exact eq_zero_of_neg_eq hi.symm

private theorem sensor_arc [WGeo.SensorTheory]
    {σ : K → Speed} {g : K → LabTen} {f : K → K → K}
    (h : Sensor.Move σ g f) (n) :
    Arc (fun t => sensor (σ t).ν (g t) n) := by
  simp only [sensor, div_eq_mul_inv]
  exact ((SensorTheory.arc_cut h _ _).sub (SensorTheory.arc_cut h _ _)).mul (.const _)

private theorem sensor_joint [WGeo.SensorTheory]
    {X R : Type} [Reps X R] {σ : X → Speed} {g : X → LabTen} {U : Set X}
    (h : ∀ x ∈ U, Sensor.Good (σ x) (g x)) (hs : LiftsOn σ U) (hg : JointT g U kTube) :
    LiftsOn (fun t : X × KS2 => sensor (σ t.1).ν (g t.1) t.2) (U ×ˢ Set.univ) := by
  have hj := SensorTheory.joint h hs hg
  simp only [sensor, div_eq_mul_inv]
  exact ((hj.cut _).sub (hj.cut _)).mul (.const _)

private theorem jacobi_sub [LinearTheory] {σ g h j}
    (a : Jacobi σ g h) (b : Jacobi σ g j) (hg : FitG σ 0 g)
    (hh : FitH σ 0 h) (hj : FitH σ 0 j) :
    Jacobi σ g (h-j) where
  clean := a.clean.sub b.clean hh hj
  linRes θ _ hx :=
    ((linRes_linear hg θ (Trim.shell_full.symm ▸ hx)).sub hh.toSmoothT hj.toSmoothT).trans
      (sub_eq_zero.mpr ((a.linRes _ _ hx).trans (b.linRes _ _ hx).symm))

section

variable [SecNorm] [SolverOps] [PaletteTheory] [PhasePaletteTheory]
         [LinearTheory] [DetuneTheory] [SolverTheory] [SensorTheory]
         [ArcTheory] [KmanTheory]

private theorem infinitesimal {σ : Speed} {P : Plan} {g : K → LabTen}
    (h : ∀ z ∈ delta, Chord P cost σ (g z))
    (ha : ∀ θ x, x ∈ kTube → Arc (fun z => g z θ x))
    (hv : ∀ z ∈ delta, Vac σ (g z)) {b}
    (hb : Price 0 b) (hc : cross3 b σ.Ω = 0)
    (hd : ∀ θ x, HasDifZ (fun z => mom σ (g z) θ x) 0 1
      (wAxle b (mom σ (g 0)) θ x)) (n) :
    difZ (fun z => sensor σ.ν (g z) n) 0 1 =
      KS2.grad (sensor σ.ν (g 0)) n ⬝ᵥ cross3 b n.val := by
  have hz := h 0 zero_mem_delta
  have run : P.Run cost σ := ⟨hz.valid, hz.speed.mono (by zprice [])⟩
  have met := hz.metric
  have vac := hv 0 zero_mem_delta
  -- Path variation minus rotational variation.
  have pen : P.Pencil cost σ Sensor.size g :=
    ⟨fun hz => (h _ hz).metric, fun hz => (hv _ hz).clean, ha⟩
  have dh := pen.variation run
  obtain ⟨dj, jac, momj⟩ := met.axial run (by zprice []) vac hb hc
  obtain ⟨_, Y, gauge, eq⟩ := run.solver.kernel
    (met.mono (by zprice [])) vac ((dh.mono (by zprice [])).sub dj)
    (jacobi_sub (pen.jacobi run hv) jac met.ready.toFitG dh.ready.toFitH dj.ready.toFitH)
    (by
      rw [(dmom_linear _ _).sub dh.ready.wall_smooth dj.ready.wall_smooth, momj, sub_eq_zero]
      funext θ x
      exact ((pen.track run).mom θ x).uniq (hd θ x))
  refine SensorTheory.gauge Y b (fun z hz => (h z hz).good) ha
    (gauge.bulk.regularZ.weaken (by zprice [])) ?_ (axis_zero gauge) ?_ _
  · intro θ x hx he
    apply gauge.collar θ x hx
    rw [Strip.Collar, he, zero_div]
    exact High.zero
  · exact fun θ x hx => sub_eq_iff_eq_add.mp (eq θ x hx).symm

end

end

/-! ## Azimuthal test

The angular path test for rotation can use arbitrarily small steps,
at **every** azimuth. This will allow integrating out to a full
action by zoom FTC.
-/

section

variable [Zoom]

private abbrev a : K := mon 200
private abbrev b : KV 3 := a • arr3 0 0 1

private theorem b_price : Price 0 b := by
  have : Price 0 (arr3 0 0 1 : KV 3) := by
    intro i; fin_cases i
    · exact Price.zero
    · exact Price.zero
    · exact Price.one
  exact ((Price.mon 200).smul this).mono (by norm_num)

private theorem small {t} (ht : t ∈ delta) : Price 200 (t * a) := by
  have hp : Price 0 t := (show High 0 t from ht).price
  exact (hp.mul (Price.mon _)).mono (by rw [zero_add])

private theorem small_az {t} (ht : t ∈ delta) :
    Price 200 ((KS3.az (t * a)).1 - (1 : KS3).1) :=
  KS3.price_az (small ht)

private theorem arc_az [ElemTheory] : Arc (fun t => KS3.az (t * a)) :=
  KS3.arc_az (Arc.id.mul (.const _))
    (fun _ ht => by rw [zero_mul, sub_zero]; exact (small ht).mono (by norm_num))

private def turn (θ : K) (n : KS2) : KS2 := KS2.rotate (KS3.az θ) n

private theorem turn_add (s t : K) (n) : turn (s+t) n = turn s (turn t n) := by
  rw [turn, KS3.az_add]
  have g := Reads.rep (KS3.az s)
  have h := Reads.rep (KS3.az t)
  have m := Reads.rep n
  exact ((g.mul h).ks2_rotate m).eq (g.ks2_rotate (h.ks2_rotate m))
    (.of_forall (S2.rotate_mul ..))

private theorem turn_zero (n) : turn 0 n = n := by
  rw [turn, KS3.az_zero]
  have m := Reads.rep n
  exact (.ks2_rotate (.one) m : Reads _ _).eq m (.of_forall (S2.rotate_one ..))

variable [ElemTheory]

private theorem dif_turn (n) :
    HasDifZ (fun t => (turn (t * a) n).1) 0 1 (cross3 b n.1) := by
  change HasDifZ (fun t => Matrix.mulVec (KS3.rotate (KS3.az _)) _) _ _ _
  simp only [KS3.az_mulVec]
  have h : HasDifZ (fun t => t * a) 0 1 a := by
    simpa using (HasDifZ.id (x := 0) (v := 1)).mul (.const a)
  refine hasDifZ_pi_iff.mpr (fun i => ?_)
  fin_cases i
  · simpa [cross3,b] using
      (h.cos.mul (.const (n.1 0))).sub (h.sin.mul (.const (n.1 1)))
  · simpa [cross3,b] using
      (h.sin.mul (.const (n.1 0))).add (h.cos.mul (.const (n.1 1)))
  · simpa [cross3,b] using HasDifZ.const (x := (0:K)) (v := 1) (n.1 2)

variable [ArcTheory] [KmanTheory]

omit [ArcTheory] in
private theorem turn_arc (n) :
    Arc (fun t => turn (t * a) n) :=
  tightZ_ks2_rotate.hol (g := fun t => (KS3.az (t*a), n))
    (arc_az.pair (.const n)) (fun _ _ => subset_kThick (Set.mem_univ _))

private theorem zero_shear {f : K → KS2 → K} {p} (n : KS2)
    (hp : 0 ≤ p) (hp' : p < 200)
    (hh : ∀ t ∈ delta, Hol (f t) (kBall p n))
    (ha : Arc f)
    (hd : difZ (fun s => f s n) 0 1 = KS2.grad (f 0) n ⬝ᵥ cross3 (-b) n.1) :
    HasDifZ (fun s => f s (turn (s * a) n)) 0 1 0 := by
  rw [neg_kcross3, dotProduct_neg] at hd
  nth_rw 2 [← neg_add_cancel (KS2.grad (f 0) n ⬝ᵥ cross3 b n.1)]
  -- The field variation and the argument variation cancel.
  refine hasDifZ_diag (fun s t => f s (turn (t * a) n))
    (fun _ _ => ha _) ?_ ?_ ?_
  · intro s hs
    refine hh s hs (turn_arc n) (fun t ht => ?_)
    have m := tightZ_ks2_rotate.mapsTo hp (KS3.az 0,n) (Set.mem_univ _)
    change _ ∈ kBall p n
    have hd : (KS3.az (t*a), n) ∈ kBall p (KS3.az 0,n) := by
      rw [KS3.az_zero]
      exact mem_kBall_prod.mpr ⟨KSph.mem_kBall_iff.mpr ((small_az ht).high hp'), mem_kBall⟩
    have ht' : turn (t*a) n ∈ kBall p (turn 0 n) := @m (KS3.az (t*a), n) hd
    rwa [turn_zero] at ht'
  · rw [zero_mul, turn_zero, ← hd]
    exact (ha n).hasDifZ zero_mem_delta _
  · rw [KS2.grad, kcross3_dot, dotProduct_comm]
    have h₀ : turn (0 * a) n = n := by rw [zero_mul, turn_zero]
    have h : Hol (f 0) (kBall p (turn (0 * a) n)) := h₀.symm ▸ hh 0 zero_mem_delta
    have l := Hol.hasDifZ_comp_ks2 (g := fun s => turn (s*a) n) h (dif_turn n)
    rw [h₀] at l
    exact l

end

variable [Request] [Design] [Block] [Loom]
variable {v w : Boat} {C C' : Tray} {p : ℝ}

private theorem cross_axial (ha : v.Axial) :
    cross3 (-b) v.actual.Ω = 0 := by
  change cross3 (-b) ((_ / K.pi) • v.speed.Ω) = _
  rw [neg_kcross3, kcross3_smul, smul_kcross3,
    show arr3 0 0 1 = (Pi.single 2 1 : KV 3) by funext i; fin_cases i <;> rfl, ha]
  rw [smul_zero, smul_zero, neg_zero]

private abbrev walk (v : Boat) (t : K) := v.rotate (t * a)

section
variable [FitTheory] (h : v.Port C false p)

private theorem rotate_add (s t : K) :
    v.rotate (s+t) = (v.rotate t).rotate s := by
  simp only [Boat.rotate, Bank.rotate, KS3.az_add, Bank.act_act, add_zero]

private theorem rotate_zero : v.rotate 0 = v := by
  simp only [Boat.rotate, Bank.rotate, KS3.az_zero, Bank.act_id]

private theorem walk_zero : walk v 0 = v := by rw [walk, zero_mul, rotate_zero]

include h

private theorem orbit {r : KS3} {φ}
    (hm : Bank.MatchGrid v.grid C' false p (v.x.act r φ)) :
    ({v with x := v.x.act r φ} : Boat).Port C' false p :=
  ⟨⟨hm, h.lower, h.reg, Bank.price_act h.x_price _ _, h.speed_price⟩, h.primary, h.start⟩

private theorem rotate_port (θ : K) :
    (v.rotate θ).Port (C.rotate (KS3.az θ)) false p :=
  orbit h (h.toMatchGrid.act ..)

private theorem walk_port (t) (ht : t ∈ delta) : (walk v t).Port C false p :=
  orbit h (h.toMatchGrid.retain.near ((small_az ht).mono (by norm_num)) _)

private theorem phase_port (φ) : (v.phase φ).Port C false p := by
  rw [Boat.phase, ← Bank.act_one]
  exact orbit h (Bank.act_one φ v.x ▸ h.toMatchGrid.retain.phase φ)

private theorem walk_dif :
    HasDifZ (fun t => (walk v t).x) 0 1 (v.x.rTurn b) := by
  have hzero : v.x.rPhase 0 = 0 := by
    funext i w
    change (KC.I * ((0 : Word) ⬝ᵥ w : K)) • _ = 0
    simp
  have e (t : K) : KS3.exp ((t/2) • b) = KS3.az (t*a) := by
    rw [b, smul_smul, div_mul_eq_mul_div, KS3.exp_az]
  simpa only [walk, Boat.rotate, Bank.rotate, e, smul_zero, hzero, add_zero] using
    h.plain.rotation.hasDifZ_exp b 0

variable [ElemTheory]

private theorem walk_arc : Arc (fun t => (walk v t).x) :=
  (Bank.arc_actions (.const v.x) (fun _ _ => h.plain)).motion
    (r := fun t => KS3.az (t*a)) arc_az (.const 0)
    (fun _ ht => by
      rw [zero_mul, KS3.az_zero]
      exact (small_az ht).high (by norm_num))
    (fun _ _ => by rw [sub_self]; exact High.zero)

private theorem target_dif
    [ArcTheory] [LinearTheory] [Box.MotionTheory] [LoadTheory] [OptNorm] (θ x) :
    HasDifZ (fun t => (walk v t).target θ x) 0 1 (wAxle (-b) (walk v 0).target θ x) := by
  let P := v.grid.plan C false p (.base v.grid)
  have load := h.base.valid.load
  have hx (t) (ht : t ∈ delta) : P.Cargo (walk v t).x := (walk_port h t ht).toMatchGrid
  have dif : difZ (fun t => (walk v t).mom θ x) 0 1 =
      -(wAxle b v.mom θ x) := by
    have e := load.dif_send hx (walk_arc h)
    rw [(walk_dif h).difZ, load.send_rTurn h.toMatchGrid] at e
    exact congrFun (congrFun e θ) x
  have ha : Arc (fun t => (walk v t).mom θ x) := load.arc_send hx (walk_arc h) θ x
  have hs : SmoothW v.mom := (load.send h.toMatchGrid).signal.toSmoothW
  have e : wAxle (-b) v.mom = -wAxle b v.mom := by
    simpa only [neg_one_smul] using wAxle_smul_left hs (-1) b
  rw [walk_zero, Boat.target, wAxle_smul hs, e]
  have d := ha.hasDifZ zero_mem_delta 1
  rw [dif] at d
  exact d.const_smul amp

end

section
variable [SensorTheory] {P : Plan} {k : ℝ} {g : LabTen} {σ : Speed}

private theorem sensor_width (h : Chord P k σ g) :
    EvenZ P.p (sensor σ.ν g) := by
  have m := SensorTheory.nice h
  refine ⟨fun x => by rw [sensor, sensor, m.cut_even, m.cut_even], ?_⟩
  unfold sensor
  simp only [div_eq_mul_inv]
  exact ((m.cut _).sub (m.cut _)).mul (.const _)

private theorem sensor_price (h : Chord P k σ g) :
    Price (-lumen) (sensor σ.ν g) := by
  have m := SensorTheory.nice h
  intro n
  let z := glass σ.ν g
  have h₀ (d) : Price 0 (z.face d 0 (K.pi/2) n) :=
    Price.via (by cases d <;> simp only [Rays.Dir.val] <;> zprice [])
      ((m.price d 0 (K.pi/2) n ⟨(half_pos K.pi_pos).le, le_rfl⟩).mono (by zprice []))
  have hp : Price 0 (z.cut .plus n) := m.plus 0 n ▸ h₀ _
  have hm : Price 0 (z.cut .minus n) :=
    Price.via (a := K.pi) (by zprice []) ((m.minus 0 n) ▸ h₀ _)
  change Price _ ((z.cut .plus n - z.cut .minus n) / _)
  zprice [hp,hm]

end

section
variable [FitTheory]

private theorem joint_rotate (h : v.Port C false p) :
    Boat.Joint (fun θ => v.rotate θ) Set.univ := by
  have hj : Bank.Joint (fun _ : K => v.x) Set.univ :=
    h.tight.lifts.comp (.snd .id) (fun _ ht => ht.2)
  exact ⟨⟨h.reg.lifts_q.comp (.snd .id) (fun _ _ => Set.mem_univ _),
          h.reg.lifts_u.comp (.snd .id) (fun _ _ => Set.mem_univ _)⟩,
    .const v.speed, hj.act KS3.lifts_az (.const 0)⟩

end

/-! ## The sensor of an ordinary filling -/

private abbrev ask : ℝ := lumen/2 - c 113

variable [OptNorm]

private theorem chord_fill {P : Plan} {g : LabTen} (h : v.Port C false p)
    (hP : P.g = v.grid) (he : P.ext = false)
    (hd : OpenDoor cost ask P v.actual v.target)
    (hf : RegularFill cost ask P v.actual v.target g) :
    Chord P cost v.actual g where
  valid := hd.valid
  upper := by zprice []
  cold := hd.cold
  ordinary := he
  center := hP.symm ▸ h.start
  present := hP.symm ▸ h.primary
  speed := hd.speed.mono (by zprice [])
  metric := hf.metric.mono (by zprice [])

variable [SecNorm] [Tidy] [Portal] [HubTheory] [TidyTheory] {l : Strip}

private theorem chord (h : v.Port C false p) (hb : v.Berth C false p cost false l) :
    Chord (v.grid.plan C false p l) cost v.actual (regular l v.actual v.target) :=
  chord_fill h rfl rfl (h.open hb) (TidyTheory.fill (h.open hb))

variable [Box.MotionTheory] [PhasePaletteTheory] [PaletteTheory] [KmanTheory]

omit [Box.MotionTheory] in
private theorem bulk {X R : Type} [Reps X R] {V : X → Boat} {F : Family X}
    (h : Boat.Stage F V) :
    F.Bulk (min (ask - tidyLoss F.k) 0)
      (fun t => regular (F.strip t) (V t).actual (V t).target) :=
  (TidyTheory.family_metric h.useOpen).whole h.valid (h.actual.mono (by zprice []))

variable [SensorTheory]

private theorem joint {X R : Type} [Reps X R] {V : X → Boat} {U}
    (h : Boat.Joint V U)
    (hp : ∀ t ∈ U, ∃ C p, (V t).Port C false p) :
    LiftsOn (fun t : X × KS2 => (V t.1).sensor t.2) (U ×ˢ Set.univ) := by
  choose! C p hp using hp
  have s := h.stage_base hp
  exact sensor_joint (fun t ht => (chord (hp t ht) (hp t ht).base).good)
    s.actual.lifts (bulk s).joint

/-! ## Width independence

Transfer the sensor between collars using the zero angular velocity
case of the infinitesimal formula along a filling arc. There is no need
to produce a change of gauge for finite differences.
-/

variable [ReplayTheory] [SolverOps] [SolverTheory] [LinearTheory]
         [DetuneTheory] [ArcTheory] [Box.StepTheory]

private theorem independent (h : v.Port C false p) (hb : v.Berth C false p cost false l) :
    v.sensor = sensor v.actual.ν (regular l v.actual v.target) := by
  funext n
  let P := v.grid.plan C false p (.base v.grid)
  let Q := v.grid.plan C false p l
  have ord {e} : e = P.ext ∨ e = Q.ext → e = false := fun he => he.elim id id
  have path : Across cost P Q (fun R => OpenDoor cost ask R v.actual v.target) := by
    refine ⟨h.base.valid, hb.valid, ⟨rfl,rfl,rfl,rfl⟩, ?_⟩
    intro R hv hr _ he
    have e : v.grid.plan C false p R.s = R := by
      change ({ s := R.s, g := P.g, c := P.c, p := P.p, ext := false, heat := P.heat } : Plan) = _
      rw [← hr.grid, ← hr.tray, ← hr.tier, ← hr.heat, ← ord he]
    have br : v.Berth C false p cost false R.s :=
      ⟨⟨le_rfl, show (v.grid.plan C false p R.s).Valid cost by rw [e]; exact hv⟩,le_rfl,hb.max⟩
    exact e ▸ h.open br
  refine ReplayTheory.tidy_pass path (fun g => sensor v.actual.ν g n) ?_ ?_
  · intro B hB joint
    exact (sensor_joint
      (fun t _ => (chord_fill h (hB t).1.grid (ord (hB t).2.1) (hB t).2.2
        (TidyTheory.fill (hB t).2.2)).good)
      (.const _) joint).comp (.pair .id (.const n)) (fun _ h => ⟨h,Set.mem_univ _⟩)
  · intro R g hr he hd hf ha
    have hc (t) (ht : t ∈ delta) := chord_fill h hr.grid (ord he) hd (hf t ht)
    constructor
    · exact sensor_arc
        ⟨fun t ht => (hc t ht).good, .identity, fun _ _ => rfl, .const _,
          by simpa only [Box.turnT_id]⟩ n
    rw [infinitesimal hc ha (fun t ht => (hf t ht).vac)
      Price.zero (zero_kcross3 _) ?_ n, zero_kcross3, dotProduct_zero]
    intro θ x
    rw [(hf _ zero_mem_delta).mom, show wAxle 0 v.target = 0 by
      simpa only [zero_smul] using wAxle_smul_left hd.signal.toSmoothW 0 0]
    exact (HasDifZ.const (v.target θ x)).congr
      (Set.EqOn.eventuallyEq_of_mem (s := delta)
        (fun t ht => by rw [(hf t ht).mom]) (by rw [delta_eq_disc]; exact disc_mem_nhdsZ _))

private theorem related {r} (hv : v.Port C false p) (hw : w.Port C' false p)
    (hr : v.Related w r) : w.sensor = v.sensor := by
  have hb := hw.base_of hr.layout hv.reg
  obtain ⟨h,_⟩ := TidyTheory.orbit (hv.open hv.base) (hw.open hb) rfl hr.relation hr.target
  obtain ⟨θ,φ,h₀⟩ := hr.relation.nonempty
  obtain ⟨_,he,_⟩ := SensorTheory.orb (θ := θ) (θ' := φ)
    (chord hv hv.base).good (chord hw hb).good
    (fun x hx => h (hr.relation.flow h₀ (x 0)) hx)
  rw [independent hw hb, independent hv hv.base]
  unfold sensor
  rw [he]

/-- Analytic motion even with moving cells. We recenter the filling by
a following shift; this requires different collars than usual. -/
private theorem arc {V : K → Boat}
    (h : Boat.Move V) (hp : ∀ t ∈ delta, (V t).Port C false p) :
    Arc (fun t => (V t).sensor) := by
  obtain ⟨f,hf⟩ := Box.exists_follow (fun t ht => (hp t ht).reg) h.grid
  let l := fun t => (Strip.base (V t).grid).recenter (f t)
  have hb (t) (ht : t ∈ delta) : (V t).Berth C false p cost false (l t) :=
    (hp t ht).base.recenter (hf.step.ok ht).inv
  have stage := h.stage_base hp hf
  have move : Sensor.Move (fun t => (V t).actual)
      (fun t => regular (l t) (V t).actual (V t).target) f := by
    refine ⟨fun t ht => (chord (hp t ht) (hb t ht)).good, hf.step, ?_,
      stage.actual.arc ⟨rfl,rfl⟩, (bulk stage).arc ⟨rfl,rfl⟩⟩
    intro t ht
    have h₀ := hp 0 zero_mem_delta
    rw [hf.shift ht h₀.primary, h₀.start, (hp t ht).start, sub_self, add_zero]
    rw [h₀.start, sub_self, K.sin_zero, abs_zero]
    exact mul_nonneg (by norm_num) (mon_pos _).le
  intro n
  refine (sensor_arc move n).congr (fun t ht => ?_)
  exact congrFun (independent (hp t ht) (hb t ht)).symm n

/-! ## Finite rotation -/

variable [FitTheory] [LoadTheory] [ElemTheory]

private theorem step (h : v.Port C false p) (ha : v.Axial) (n : KS2) :
    HasDifZ (fun t => (walk v t).sensor (turn (t * a) n)) 0 1 0 := by
  have hp := walk_port h
  have move : Boat.Move (walk v) := ⟨.const v.grid, .const v.speed, walk_arc h⟩
  have stage := move.stage_base_id hp (by
    intro t _
    change Price _ (v.grid.q - v.grid.q)
    rw [sub_self]
    exact Price.zero)
  let P := v.grid.plan C false p (.base v.grid)
  have hc (t) (ht : t ∈ delta) : Chord P cost v.actual (walk v t).reg := by
    have hg := chord (hp t ht) (hp t ht).base
    exact hg
  have hf (t) (ht : t ∈ delta) :
      RegularFill cost ask P v.actual (walk v t).target (walk v t).reg := by
    have hg := TidyTheory.fill ((hp t ht).open (hp t ht).base)
    exact hg
  refine zero_shear (f := fun t => (walk v t).sensor) (p := p) n (by linarith [h.tier.1])
    (by linarith [h.tier.2])
    (fun t ht => (sensor_width (hc t ht)).reg.hol _ (Set.mem_univ _)) (arc move hp)
    (infinitesimal hc ?_ (fun t ht => (hf t ht).vac)
      b_price.neg (cross_axial ha) ?_ n)
  · intro θ x hx
    have fld := (bulk stage).arc ⟨rfl,rfl⟩ θ x hx
    simp only [Box.turnT_id] at fld
    exact fld
  · intro θ x
    rw [(hf _ zero_mem_delta).mom]
    exact (target_dif h θ x).congr
      (Set.EqOn.eventuallyEq_of_mem (s := delta)
        (fun t ht => by rw [(hf t ht).mom]) (by rw [delta_eq_disc]; exact disc_mem_nhdsZ _))

variable [IntegrationTheory]

private theorem rotate (h : v.Port C false p) (ha : v.Axial) (θ) (n) :
    (v.rotate θ).sensor (turn θ n) = v.sensor n := by
  let f := fun t => (v.rotate t).sensor (turn t n)
  have l : Lifts f := by
    have lturn : Lifts (fun t => turn t n) := by
      have h := tightZ_ks2_rotate.lifts.comp (KS3.lifts_az.pair (.const n))
        (fun _ _ => subset_kThick (Set.mem_univ _))
      exact h
    have g : Lifts (fun t => (t,turn t n)) := .pair .id lturn
    have hf := (joint (joint_rotate h) (fun t _ => ⟨_,_,rotate_port h t⟩)).comp
      g (fun t ht => ⟨ht,Set.mem_univ _⟩)
    exact hf
  change f θ = _
  rw [eq_of_step l (mon_pos 200).ne' ?_ θ 0]
  · dsimp only [f]
    rw [rotate_zero, turn_zero]
  · intro t
    rw [show (fun s => f (t+s*a)) = (fun s =>
      (walk (v.rotate t) s).sensor (turn (s*a) (turn t n))) by
        funext s
        dsimp only [f]
        rw [add_comm t, rotate_add, turn_add]]
    exact step (rotate_port h t) ha _

public theorem lensTheory : LensTheory where
  chord h := chord h h.base
  sensor_width h := sensor_width (chord h h.base)
  sensor_price h := sensor_price (chord h h.base)
  arc := arc
  joint := joint
  sensor_phase h φ := related h (phase_port h φ) (h.phase φ)
  sensor_rotate := rotate
  sensor_reindex hv hw hr := related hv hw (hv.reindex hw hr)
  sensor_ghost hv hw hf := related hv hw (hv.flux hw hf)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Lens.lensTheory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lens
