module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.RadiationBox
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Turbo.Warranty
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.JointAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.HearTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.PictureTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.CanvasDeliver
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Short response theorem

The two-sided station construction (`Turbo`). In the units used internally,
`v` is the normalized price index: add the frequency exponent to get the
external index.

* `rolled`, `inlet`: reading and writing the short-region pieces in
  station coordinates.
* `Draft`, `draft_response`: construct a proposal consisting of a base packet
  plus a sweeping correction.
* `capture_parcel`: the estimate on guards propagates through the neck.
* `Workshop`: the station argument combining the model engine, those
  coordinate changes, analysis of the resulting error (`Warranty`),
  and small-scale surgery.
* Finally, supplying the ingredients of the workshop using the radio
  setup; includes the conversion to and from the cyclic dial language.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Turbo

set_option autoImplicit false

noncomputable section

section

open ZoomCalc Wave Wave.Lab AxK Tip Lens Axes DrumKit Steer
open scoped Matrix

variable [Request] [Design] [Block] [Loom]
variable {S : Stage} {T : BandSpec} {v : ℝ} {f : Roll}

omit [Loom] in
theorem mir_eq : mirDisk = parityM := by
  rw [mirDisk, parityM, keta, Matrix.diagonal_neg]
  congr 1
  ext i
  cases i using Fin.cases <;> simp

section

/-- Rotate directions. -/
def rolled (Q : KMat 3 3) (f : Roll) : Roll := fun q r n => f q r (steer Q n)

omit [Loom] in
theorem lifts_rolled {Q : KMat 3 3} (ho : Qᵀ * Q = 1) {U}
    (hf : LiftsOn f.eval (Set.univ ×ˢ U ×ˢ Set.univ)) :
    LiftsOn (rolled Q f).eval (Set.univ ×ˢ U ×ˢ Set.univ) :=
  hf.comp (.pair LiftsOn.id.fst (.pair LiftsOn.id.snd.fst
    ((Steer.lifts ho).comp LiftsOn.id.snd.snd (Set.mapsTo_univ ..))))
    (fun _ hz => ⟨hz.1, hz.2.1, trivial⟩)

variable [KmanTheory] {q r : K}

theorem rolled_clear (hs : S.OK) (hf : Close S T .center f) (hr : r ∈ range T S.w) :
    Clear S.w (shortBall S.w r) (rolled S.Q f) r where
  radius t n := by
    have ho := hs.good.ortho
    simpa only [rolled, Yaw.zero ho] using
      (hf.center rfl t r hr (steer S.Q n)).comp
        (.pair .id (.pair (.const 0) (.const (steer S.Q n))))
        (U := shortBall S.w r)
        (fun _ h => ⟨h, mem_kBall, mem_kBall⟩)
  angle t n := by
    have ho := hs.good.ortho
    unfold rolled
    simpa only [Yaw.zero ho] using
      (hf.center rfl t r hr (steer S.Q n)).comp
        (.pair (.const r) (.pair (.const 0) (Steer.hol ho)))
        (U := kBall S.w n)
        (fun _ h => ⟨self_shortBall, mem_kBall, ball ho n h⟩)

variable [ArcTheory]

/-- Upgrade a close field if price and symmetries hold on the physical part
of the polar range (it's enough to test on the support box). -/
theorem rolled_drum (hs : S.OK) (ht : T.OK) (hf : Close S T .center f)
    (hp : ∀ q, ∀ r ≥ T.floor, Price (-T.β) q → Price (-T.β) r → ∀ n,
      let w := rolled S.Q f q r
      Price v (w n) ∧ (w n).IsSymm ∧ w (-n) = parityM * w n * parityM) :
    Drum S.P.p S.w T v (rolled S.Q f) := by
  have ho := hs.good.ortho
  have hw : 0 ≤ S.w := by linarith only [hs.good.width.1]
  have hf0 := (rolled_clear hs hf (Or.inl le_rfl)).radius
  have check (q) (r) (hr : T.floor ≤ r) (n) :
      let w := rolled S.Q f q r
      Price v (w n) ∧ (w n).IsSymm ∧ w (-n) = parityM * w n * parityM := by
    by_cases hm : Price (-T.β) q ∧ Price (-T.β) r
    · exact hp q r hr hm.1 hm.2 n
    have hz (n) : rolled S.Q f q r n = 0 := by
      by_contra hn
      exact hm ⟨(hf.string r (Or.inl hr) (steer S.Q n)).support q hn,
        hf.support q r (Or.inl hr) (steer S.Q n) hn⟩
    dsimp only
    rw [hz n, hz (-n), mul_zero, zero_mul]
    exact ⟨Price.zero, rfl, rfl⟩
  exact {
    lifts := lifts_rolled ho hf.lifts
    string := fun r hr n => hf.string r hr (steer S.Q n)
    support := fun q r hr n => hf.support q r hr (steer S.Q n)
    price := fun q r hr n =>
      reach_price ht hw (hf0 q n) (fun r hr => (check q r hr n).1) hr
    symm := fun q r hr n =>
      reach_eq ht hw ((hf0 q n).linear (Matrix.transposeLinearEquiv _ _ K K).toLinearMap)
        (hf0 q n) (fun r hr => (check q r hr n).2.1) hr
    even := fun q r hr n =>
      reach_eq ht hw (hf0 q (-n))
        ((hf0 q n).linear (LinearMap.mulLeftRight K (parityM, parityM)))
        (fun r hr => (check q r hr n).2.2) hr
    neck := fun q n => hf.both rfl q (steer S.Q n)
    clear := fun _ => rolled_clear hs hf
    far := fun r hr hy => ⟨
      fun t n => (hf.far rfl t r hr hy (steer S.Q n)).comp
        (.pair .id (.const _)) (fun _ h => ⟨h, mem_kBall⟩),
      fun t n => (hf.far rfl t r hr hy (steer S.Q n)).comp
        (.pair (.const _) (Steer.hol ho)) (fun _ h => ⟨self_shortBall, ball ho n h⟩)⟩
    yaw := fun q r hr n => by
      simpa only [rolled, yaw_steer ho] using
        (hf.center rfl q r hr (steer S.Q n)).comp
          (.pair (.const r) (.pair .id (.const (steer S.Q n))))
          (U := kBall S.P.p 0)
          (fun _ h => ⟨self_shortBall, h, mem_kBall⟩)
  }

theorem rolled_close (hs : S.OK) (hf : Drum S.P.p S.w T v f) :
    Close S T .center (rolled S.Qᵀ f) := by
  have ho := hs.good.ortho
  have ht := ortho_t ho
  have hw : 0 ≤ S.w := by linarith only [hs.good.width.1]
  have hp := hs.good.nonneg
  refine {
    lifts_coord := (lifts_rolled ht hf.lifts).coord.apply
    bound := ⟨v, fun q r hr n => hf.price q r hr (steer S.Qᵀ n)⟩
    string := fun r hr n => hf.string r hr (steer S.Qᵀ n)
    support := fun q r hr n => hf.support q r hr (steer S.Qᵀ n)
    wall := by intro h; cases h
    center := ?_
    far := ?_
    both := fun _ q n => hf.neck q (steer S.Qᵀ n)
  }
  · intro _ q r hr n
    simp only [rolled, steer_yaw ho]
    refine hol_prod ?_ (fun z _ =>
      (hf.clear r hr).radius q (turn z.1 (steer S.Qᵀ z.2)))
    intro u hu
    have hr' := T.reach_rel hw hr hu.2
    refine hol_prod ?_ (fun n' _ => hf.yaw q u hr' (steer S.Qᵀ n'))
    intro z _
    have h := (hf.clear u hr').angle q (turn z (steer S.Qᵀ n))
    exact (h.comp (hol_turn_fixed z) (turn_move z _)).comp (Steer.hol ht) (ball ht n)
  · intro _ q r hr hy n
    have hr0 := T.reach_pos hw hr
    refine hol_prod ?_ (fun n' _ => (hf.far r hr hy).radius q (steer S.Qᵀ n'))
    intro u hu
    have h := hf.far u (T.reach_rel_far hp hr0 hy hu.2) (T.shortY_high hp hr0 hu.2 hy)
    exact (h.angle q _).comp (Steer.hol ht) (ball ht n)

end

variable {x : KV 4}

theorem pit_value [ParcelTheory]
    {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] {a : Slip A}
    (hs : S.OK) (ht : T.OK) (hf : Close S T .center a)
    (hx : x ∈ sea S.w T.r) (hc : |x 0 - S.G.vertex| ≤ 2) (θ) :
    pit S T .center a θ x = a (T.N * (x 0 - S.G.vertex)) (T.sx x) (dirAt x) := by
  have hw : 0 ≤ S.w := by linarith only [hs.good.width.1]
  have he := hf.pit_eq hs ht (θ - x 0 • S.ν) (x 0) (angleAt x)
    ((angleAt_mem_voyage hw ht.r_pos.le).2 hx)
    (by change |x 0 - 0| ≤ 3; rw [sub_zero]; exact time_safe hs hc) (dirAt x)
  rw [sx_short, Stage.on, pt_at, stamp, sub_add_cancel] at he
  exact he

variable [Tidy] {R : Radio} {a : Kin.Burden}

def normalized (R : Radio) (T : BandSpec) (f : Roll) : Roll :=
  fun q r n => pullF R.Q (((r / T.N) ^ 2 / 8) • f q r n)

/-- Source on station axes, with the radius squared weight but no
conformal factor. -/
def inlet (R : Radio) (T : BandSpec) (f : Roll) : Roll :=
  rolled R.Q (normalized R T f)

/-- The short input. We reindex prices: the external size index is
`v + T.r`. -/
structure Input [Solo] (R : Radio) (T : BandSpec) (v : ℝ) (a : Kin.Burden) (f : Roll) : Prop where
  setup : R.OK
  stage : R.stage.OK
  dock : Dock R T
  lower : T.lower
  box : Boxed R.stage T a
  size : Size T (v + T.r) a
  compat : R.Compat T (v + T.r + s 444) a
  close : Close R.stage T .center f
  eq (θ) : Set.EqOn (a.1 θ) (pit R.stage T .center f θ) (sea R.stage.w T.r)

namespace Input
variable [Solo] (hi : Input R T v a f)
include hi

theorem axes : Axes R.Q := hi.dock.axes

theorem ok : T.OK := hi.dock.ok

theorem neutral (θ) (hx : Hull x) : a.1 θ x = a.1 0 x := by
  rw [hi.eq θ hx.halo, hi.eq 0 hx.halo, pit_center, pit_center]

variable [ParcelTheory]

theorem normalized_close : Close R.stage T .center (normalized R T f) := by
  have h : Brush R.stage T .center (fun r _ => r) := Brush.radius hi.stage hi.ok
  have hn := ((hi.close.smul h hi.stage hi.ok).smul h hi.stage hi.ok).const_smul hi.stage hi.ok
    (T.N⁻¹ ^ 2 / 8)
  refine (hn.linear hi.stage hi.ok (pullF R.Q)).congr hi.stage hi.ok ?_
  intro q r _ n
  rw [normalized, smul_smul, smul_smul]
  ring_nf

theorem inlet_lab (θ) (hx : Hull x) (hc : |x 0 - R.G.vertex| ≤ 2) :
    inlet R T f (T.N * (x 0 - R.G.vertex)) (T.sx x) (steer R.Qᵀ (dirAt x)) =
      pullF R.Q ((rhoDisk x ^ 2 / 8) • a.1 θ x) := by
  rw [inlet, rolled, normalized, redo hi.axes.ortho, sx_div, hi.eq θ hx.halo,
    pit_value hi.stage hi.ok hi.close hx.halo hc]
  rfl

theorem inlet_here {q r} (hq : Price (-T.β) q) (hr : Mid T r) (n) :
    inlet R T f q r n =
      pullF R.Q (((r / T.N)^2 / 8) •
        a.1 0 (here T (R.G.vertex + q / T.N) r (steer R.Q n))) := by
  have h := hi.inlet_lab 0 (here_hull hi.ok hr (R.G.vertex + q / T.N) (steer R.Q n))
    (by rw [time_here]; exact (primary_fast_add hi.ok hq).bound)
  rw [← sx_div T, sx_here T hr.pos, dir_here T hr.pos, undo hi.axes.ortho,
    time_here, add_sub_cancel_left, mul_div_cancel₀ _ T.N_pos.ne'] at h
  exact h

variable [Kin.BridgeTheory]

theorem read {l : Lens} {y : KV 4} (hy : l.Guard T y) (hv : l.Lit T R.G.vertex y) :
    listen R T l (inlet R T f) y =
      pullF R.Q ((rhoDisk (l.lab T R.Q y) ^ 2 / 8) • a.1 0 (l.lab T R.Q y)) := by
  rw [← hi.inlet_lab 0 (hi.dock.hull hy) (by rw [hi.axes.time_lab]; exact hv.bound),
    hi.axes.beat_lab, hi.axes.sx_lab, hi.axes.dir_lab hy, undo hi.axes.ortho]
  rfl

theorem drum [ArcTheory] [KmanTheory] :
    Drum R.P.p R.stage.w T v (inlet R T f) := by
  refine rolled_drum hi.stage hi.ok hi.normalized_close ?_
  intro q r hs hq hr0 n
  change Price v (inlet R T f q r n) ∧ (inlet R T f q r n).IsSymm ∧
    inlet R T f q r (-n) = parityM * inlet R T f q r n * parityM
  have hr := mid_active hi.ok hs hr0
  let x := here T (R.G.vertex + q / T.N) r (steer R.Q n)
  have hsx : T.sx x = r := sx_here T hr.pos _ _
  have hx : Mid T (T.sx x) := hsx.symm ▸ hr
  have hh := hx.hull hi.ok
  rw [hi.inlet_here hq hr n, hi.inlet_here hq hr (-n)]
  refine ⟨hi.axes.pullF_iff.mpr ?_, twist_symm _ ((hi.box.neat.symm 0 x hh).smul _), ?_⟩
  · have h := (hx.weight_iff hi.ok _ _).mp (hi.size.bulk 0 x hh)
    rw [add_sub_cancel_right, ← sx_div T, hsx] at h
    rw [div_eq_inv_mul, mul_smul]
    change Price v ((8 : K)⁻¹ • ((r / T.N)^2 • a.1 0 x))
    zprice [h]
  · have hn (n : KS2) : (-n).1 = -n.1 := rfl
    rw [Steer.neg hi.axes.ortho, here, hn, smul_neg,
      hi.box.neat.invt _ _ _ hh, mir_eq, ← hi.axes.pullF_flip, mul_smul_comm,
      smul_mul_assoc]
    rfl

end Input

/-! ## The analytic width check -/

variable {b : LabTen} {l : Lens} {y : KV 4} {T' : BandSpec}

def Neutral (T : BandSpec) (b : LabTen) : Prop :=
  ∀ θ x, Mid T (T.sx x) → b θ x = b 0 x

omit [Loom] [Tidy] in
theorem Mid.thinner (hx : Mid T (T.sx x)) (hy : y ∈ shell gate (rhoDisk x)) :
    Mid T (T.sx y) := by
  have hl : T.floor ≤ T.sx y := by
    rw [sx_floor, rhoDisk]
    have hh := hy.1
    unfold gate at hh
    linarith only [hh]
  have hh : T.sx y ≤ 2 * T.sx x := by
    rw [BandSpec.sx, BandSpec.sx, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy.2 (by norm_num)) T.N_pos.le
  exact ⟨by zprice +sign [T.floor_pos, hl, hh, hx.small], hl⟩

section
variable [Kin.BridgeTheory]

theorem ink_of_neutral (ht : T.OK) (ha : Axes R.Q) (hw : Wide R T b)
    (hs : SmoothZ (Function.uncurry b) (Set.univ ×ˢ shell gate 1))
    (hb : ∀ x, Hull x → (b 0 x).IsSymm)
    (hn : Neutral T b) : Ink R T b where
  wide := hw
  neutral hy θ := hn θ _ (ha.mid_lab hy)
  calm {l y} hy := by
    set x := l.lab T R.Q y
    have hx : Mid T (T.sx x) := ha.mid_lab hy
    have hh := hx.hull ht
    have hg : 0 < gate := mul_pos (by norm_num) (mon_pos _)
    have hh' : krad (space x) < rhoDisk x := by
      unfold rhoDisk
      linarith only [hh.1, hg]
    exact Kin.calm hg.le (hh.1.trans_lt hh')
      (hs.mono (fun _ h => ⟨h.1, (hx.thinner h.2).hull ht⟩))
      (fun θ _ h => hn θ _ (hx.thinner h))
      (fun _ h => hb _ ((hx.thinner h).hull ht)) _ _ ⟨hh.1, hh'.le⟩

theorem low_width (hs : R.stage.OK) (ha : Axes R.Q) (hy : l.Guard T y) :
    Low (l.speed T + s 448 - R.stage.w) (rhoDisk (l.lab T R.Q y)) := by
  rw [ha.rho_lab]
  zprice [l.size_exact T, hy.low, hs.good.width.2]

variable [ParcelTheory]

theorem wide_parcel (hs : R.stage.OK) (ha : Axes R.Q)
    (ht : T.OK) (ht' : T'.OK) (hr : T'.r = T.r)
    (hb : Parcel R.stage T' b) : Wide R T b := by
  intro l y hy
  rw [← kBall_eq_disc]
  exact hb.hol_space hs ht' _ _ ((ha.mid_lab hy).hull ht).halo (by price [hr, l.speed_r ht])
    (low_width hs ha hy)

theorem ink_box (hs : R.stage.OK) (ha : Axes R.Q)
    (ht : T.OK) (ht' : T'.OK) (hr : T'.r = T.r)
    (hb : Boxed R.stage T' a) (hn : Neutral T a.1) :
    Ink R T a.1 :=
  ink_of_neutral ht ha (wide_parcel hs ha ht ht' hr hb.parcel)
    hb.neat.smooth.smooth (hb.neat.symm 0) hn

theorem Input.ink [Solo] (hi : Input R T v a f) :
    Ink R T a.1 :=
  ink_box hi.stage hi.axes hi.ok hi.ok rfl hi.box
    (fun θ _ hx => hi.neutral θ (hx.hull hi.ok))

end

/-! ## Packaging the answer -/

/-- Metric component of a proposed short response. Supported on the
short region and neutral there, conditions slightly stronger than boxed.
Coarse price includes room for a shift with large primitive. -/
structure Draft (R : Radio) (T : BandSpec) (v : ℝ) (b : LabTen) : Prop where
  parcel : Parcel R.stage T b
  symm (θ x) (hx : Hull x) : (b θ x).IsSymm
  invt : InvtT b (shell gate 1)
  neutral : Neutral T b
  support (θ x) (hx : Hull x) : b θ x ≠ 0 → Mid T (T.sx x)
  cost (θ x) (hx : Hull x) : Price (v - 2 * life) (b θ x)

theorem Draft.add [ParcelTheory] {b' : LabTen} (hb : Draft R T v b) (hb' : Draft R T v b')
    (hs : R.stage.OK) (ht : T.OK) : Draft R T v (b + b') where
  parcel := hb.parcel.batch.add hb'.parcel.batch hs ht
  symm θ x hx := (hb.symm θ x hx).add (hb'.symm θ x hx)
  invt θ t x hx := by
    simp only [Pi.add_apply, hb.invt θ t x hx, hb'.invt θ t x hx, add_mul, mul_add]
  neutral θ x hx := congrArg₂ (· + ·) (hb.neutral θ x hx) (hb'.neutral θ x hx)
  support θ x hx hn := by
    by_cases h : b θ x = 0
    · rw [Pi.add_apply, Pi.add_apply, h, zero_add] at hn
      exact hb'.support _ _ hx hn
    · exact hb.support _ _ hx h
  cost θ x hx := (hb.cost θ x hx).add (hb'.cost θ x hx)

variable {V : Roll}

/-- Construct the base response from a polar drum. -/
theorem draft_base [Kin.BridgeTheory] [KmanTheory] [ArcTheory] [ParcelTheory]
    (hs : R.stage.OK) (ha : Axes R.Q) (ht : T.OK)
    (hf : Drum R.P.p R.stage.w T (v - s 448) V) :
    ∃ b, Draft R T v b ∧
      ∀ θ x, Hull x → |x 0 - R.G.vertex| ≤ 2 → b θ x = baseTone R T V x := by
  let f : Roll := fun q r n => pushM R.Q (rolled R.Qᵀ V q r n)
  have hc : Close R.stage T .center f :=
    (rolled_close hs hf).linear hs ht (pushM R.Q)
  refine ⟨pit R.stage T .center f, {
    parcel := hc.parcel hs ht
    symm θ x hx := by
      rw [pit_center]
      exact twist_symm _ (hf.symm _ _ (hx.reach T) _)
    invt θ t x hx := by
      rw [pit_center, pit_center, sx_neg, dirAt_neg hx, mir_eq]
      simp only [f, rolled, Steer.neg (ortho_t ha.ortho)]
      rw [hf.even _ _ (Hull.reach hx T), ha.pushM_flip]
      rfl
    neutral θ x _ := by rw [pit_center, pit_center]
    support θ x hx hn := by
      rw [pit_center] at hn
      exact mid_active ht (hx.floor T) (hc.support _ _ (hx.reach T) _ hn)
    cost θ x hx := by
      rw [pit_center]
      apply ha.pushM_price
      exact (hf.price _ _ (hx.reach T) _).mono (by price [])
  }, ?_⟩
  intro θ x hx hp
  exact pit_value hs ht hc hx.halo hp θ

open Swash Playback

omit [Loom] [Tidy] in
theorem budget_short {k : ℝ} (hk : k ≤ c 130) : Budget k (s 447) :=
  ⟨by price [hk], by price []⟩

omit [Loom] [Tidy] in
theorem guarded_inner (hy : I.Guard T y) : y ∈ innerBand (s 447) :=
  ⟨In.station hy, hy.price⟩

variable [Solo]

/-- Available tilt mode. -/
structure Rotor (R : Radio) (U : Range) (d : Fin 2 → LabTen) : Prop where
  vane : Vane R.q U 13 R.baton R.act d
  omega : Price 0 R.baton.omega
  matrix : R.baton.Q = R.Q
  linseed (i) : Linseed R.stage (d i)
  ceiling : U.k ≤ c 130

namespace Rotor
variable [ParcelTheory] {U : Range} {d : Fin 2 → LabTen}
variable (hd : Rotor R U d) (hs : R.stage.OK) (ht : T.OK)
variable {W w : K → KV 2} (hc : Close R.stage T .center (spray T W))
include hd hs ht hc

theorem parcel : Parcel R.stage T (plume T W R.stage d) :=
  (Batch.sum hs ht fun i _ =>
    ((hc.parcel hs ht).batch.apply hs ht i).linseed (hd.linseed i) hs ht
      (LinearMap.lsmul K (KMat 4 4))).parcel hs ht

theorem draft (hw : Driven T (v - s 448) W w) :
    Draft R T v (plume T W R.stage d) where
  parcel := hd.parcel hs ht hc
  symm θ x hx := plume_symm _ _ _ hd.vane θ hx
  invt := plume_invt _ _ _ hd.vane
  neutral θ x hx := by
    rcases lt_or_ge (T.sx x) 1 with hl|hl
    · exact (hd.parcel hs ht hc).neutral hs ht θ 0 x (hx.hull ht).halo hl
    · rw [plume_zero _ _ _ hl, plume_zero _ _ _ hl]
  support θ x hx hn := by
    rcases lt_or_ge (T.sx x) 1 with hl|hl
    · exact ⟨by zprice +sign [T.floor_pos, hx.floor T, hl], hx.floor T⟩
    · exact (hn (plume_zero _ _ _ hl θ)).elim
  cost θ x hx := (plume_cost _ hd.vane ht hw hx θ).mono (by price [])

variable [Kin.BridgeTheory] (ha : Axes R.Q)
include ha

omit hd [Solo] in
theorem agree (hy : I.Guard T y) (hv : I.Lit T R.G.vertex y) :
    see R T I (plume T W R.stage d) =ᶠ[nhdsZ y]
    see R T I (sweep d (fun u => W (stampQ R T u))) := by
  filter_upwards [disc_mem_nhdsZ (s 448)] with z hz
  have hl := low_width hs ha hy
  have hh := (ha.mid_lab hy).hull ht
  have hx : I.lab T R.Q z ∈ sea R.stage.w T.r := by
    apply through_sea hs ht _ _ hh.halo hl
    · rw [kBall_eq_disc]; exact ha.lab_disc I T y hz
    · price [I.speed_r ht]
  have high : High 0 (T.sx (I.lab T R.Q z)) := by
    rw [ha.sx_lab, span]
    zprice [hy.price, srad_disc hz, ht.eps_price]
  have hp : |I.lab T R.Q z 0 - R.stage.G.vertex| ≤ 2 := by
    rw [ha.time_lab]
    exact (hv.stay ht hz).bound
  rw [see_eq, see_eq, plume_sweep _ _ _ high 0 (pit_value hs ht hc hx hp 0)]
  rfl

variable [ArcTheory] [Cal.ZoomTheory]

theorem debt (hw : Driven T (v - s 448) W w) :
    Debt R T v w (plume T W R.stage d) := by
  have hwid : Wide R T _ := wide_parcel hs ha ht ht rfl (hd.parcel hs ht hc)
  refine ⟨hwid, ?_, ?_⟩
  · intro y hy
    apply plume_base _ _ _ hd.vane (((ha.mid_lab (guard_cabin ht hy)).hull ht)) _ 0
    rw [ha.rho_lab, size, mul_comm]
    exact mul_le_mul_of_nonneg_right (le_trans hy.2 (by norm_num)) (mon_pos _).le
  · intro y hy hv
    have ht' := hw.throttle ht hd.omega R.G.vertex
    have he := hd.vane.load (by price []) (by price []) ht' (budget_short hd.ceiling)
      y (guarded_inner hy)
    dsimp only at he
    rw [hd.matrix] at he
    rw [bill, (Ext.EE.Spot.linDensity_linear ..).congr (hwid.nice ht ha hy)
      (agree hs ht hc ha hy hv)]
    exact he.mono (by price [])

omit hc
variable [IntegrationTheory] [GenericTheory] [TimeTheory] [ElemTheory]
  [Neck.ExpansionTheory] [Neck.NeckTheory]

theorem boost (hl : T.lower) (hw : Leaning T (v - s 448) w) :
    ∃ b, Draft R T v b ∧ Debt R T v w b ∧
      ∀ θ x, Out T (T.sx x) → Price (v + s 458) (b θ x) := by
  obtain ⟨W, hW⟩ := drive ht hl hw
  have hc := spray_close hW.tilt ht hs.good.nonneg
    (show 0 ≤ R.stage.w by linarith only [hs.good.width.1])
  exact ⟨_, hd.draft hs ht hc hW, hd.debt hs ht hc ha hW,
    fun θ _ hx => (plume_cheap _ hd.vane ht hW (hx.hull ht) hx.outer θ).mono (by price [])⟩

end Rotor

variable {δ : ℝ} {w : K → KV 2} {d : LabTen}
variable {H : SS.Ten} {h : K → SS.Ten}

theorem Debt.shrink (hd : Debt R T' v w d) (ht : Step T T' δ) :
    Debt R T v w d := by
  rw [ht.eq] at hd
  refine ⟨?_, fun hy => hd.cabin hy, ?_⟩
  · intro l y hy
    have hy' := hy.step ht
    rw [ht.eq] at hy'
    cases l <;> exact hd.wide hy'
  · intro y hy hv
    have hy' := hy.step ht
    rw [ht.eq] at hy'
    exact hd.paid hy' hv

variable [Kin.BridgeTheory]

omit [Solo] in
theorem base_layer (ha : Axes R.Q) (ht : T.OK)
    (hs : Script T 0 (v - s 448) V H h)
    (hb : ∀ θ x, Hull x → |x 0 - R.G.vertex| ≤ 2 → b θ x = baseTone R T V x)
    (hd : ∀ θ x, Out T (T.sx x) → Price (v + s 458) (d θ x)) :
    Layer R T v (s 455) V H h (b + d) d ∧ OuterRead R T v V (b + d) := by
  refine ⟨⟨by price [], le_rfl, hs, ?_⟩, ?_⟩
  · intro l y hy hv
    have he := hb 0 _ ((ha.mid_lab hy).hull ht) (by rw [ha.time_lab]; exact hv.bound)
    rw [net, Pi.sub_apply, Pi.sub_apply, Pi.add_apply, Pi.add_apply, he,
      ← tone_chart ha V hy, ← map_sub, sub_right_comm (_ + _) (owing l d 0 _),
      add_sub_cancel_left]
    apply ha.pullM_price
    cases l
    · rw [owing, Pi.zero_apply, Pi.zero_apply, sub_zero]
      exact (hd _ _ (by rw [ha.sx_lab]; exact hy)).mono (by price [])
    · rw [owing, sub_self]
      exact Price.zero
  · intro θ x hx hp
    rw [Pi.add_apply, Pi.add_apply, hb θ x (hx.hull ht) hp, add_sub_cancel_left]
    exact (hd _ _ hx).mono (by price [])

/-- Putting together the two parts of the response: polarization
of the model solution, plus a sweeping mode that pays for the persistent
tilt in the station equation. -/
theorem draft_response
    [ParcelTheory] [KmanTheory] [ArcTheory] [Cal.ZoomTheory]
    [IntegrationTheory] [GenericTheory] [TimeTheory] [ElemTheory]
    [Neck.ExpansionTheory] [Neck.NeckTheory]
    (hs : R.stage.OK) (ha : Axes R.Q) (ht : Step T T' δ) (hl : T'.lower)
    (hr : ∃ U d, Rotor R U d)
    (hf : Drum R.P.p R.stage.w T' (v - s 448) V)
    (hm : Script T' 0 (v - s 448) V H h)
    (hw : Leaning T' (v - s 448) w) :
    ∃ b d, Draft R T' v b ∧ Debt R T v w d ∧
      Layer R T v (s 455) V H h b d ∧ OuterRead R T v V b := by
  obtain ⟨_, _, hr⟩ := hr
  obtain ⟨b, hb, he⟩ := draft_base hs ha ht.ok' hf
  obtain ⟨d, hd, hf', hp⟩ := hr.boost hs ht.ok' ha hl hw
  refine ⟨_, _, hb.add hd hs ht.ok', hf'.shrink ht,
    base_layer ha ht.ok (hm.shrink ht) ?_ ?_⟩
  · simpa only [baseTone, ht.sx, ht.N] using he
  · intro θ x hx
    exact hp θ x (by rw [ht.sx]; exact hx.step ht)

end

/-!
## From the checked approximation to lab estimates

Accuracy of the equation has been obtained in two radial sentinel regions,
with angles arbitrary. Here that estimate is propagated through the center
of the neck using its two-ended expansion. This avoids needing cuts in the
core when splicing.

We also handle clock deck repetitions, so that the estimates made so far
on a primary cell are enough.
-/

section

open ZoomCalc Wave Wave.Lab AxK Tip

variable [Request] [Design] [Block] [Loom]
variable {S : Stage} {T T' : BandSpec} {v δ : ℝ}
variable [ParcelTheory]

theorem recenter (c t : K) : ∃ j, IntK j ∧ Primary c (t - K.pi * j) := by
  obtain ⟨hj, hd⟩ := clock_spec (t - c)
  exact ⟨_, hj, primary_half (by rw [sub_right_comm]; exact hd)⟩

theorem recenter_time {A : Type} {f : K → A} (hf : Kin.PerK Kiosk.cycle f) (c u) :
    ∃ t, Primary c (ftn * t) ∧ f u = f t := by
  obtain ⟨j, hj, hd⟩ := recenter c (ftn * u)
  refine ⟨u - Kiosk.cycle * j, ?_, ?_⟩
  · rw [mul_sub, ← mul_assoc, Kiosk.cycle, mul_div_cancel₀ _ (mon_pos _).ne']
    exact hd
  · simpa only [sub_add_cancel] using hf (u - Kiosk.cycle * j) j hj

theorem costK_of_primary {a : Kin.Dials} {c : K} (ha : Kin.PerK Kiosk.cycle a)
    (hc : ∀ u, Primary c (ftn * u) → ∀ n, Price v (Kin.readK a (u, n))) :
    Kiosk.CostK v a := by
  rintro ⟨u, n⟩
  obtain ⟨t, ht, he⟩ := recenter_time ha c u
  change Price v (Knob.point n (a u))
  rw [he]
  exact hc t ht n

variable {x : KV 4}

section
variable {b : LabTen}

theorem recenter_parcel (hs : S.OK) (ht : T.OK) (hb : Parcel S T b) (hx : Hull x) (θ) :
    ∃ y φ, Hull y ∧ rhoDisk y = rhoDisk x ∧
      Primary S.G.vertex (y 0) ∧ b θ x = b φ y := by
  have he : ktx (x 0) (space x) = x := by
    ext i; cases i using Fin.cases <;> rfl
  obtain ⟨j, hj, hd⟩ := recenter S.G.vertex (x 0)
  have hr (t) : rhoDisk (ktx t (space x)) = rhoDisk x := by
    rw [rhoDisk, space_tx]; rfl
  have hh (t) : Hull (ktx t (space x)) := by
    rw [hull_iff, hr]; exact hull_iff.mp hx
  have h := clock_deck (hb.per hs ht) (hb.deck hs ht) 0 θ (x 0) (space x)
    (fun t => (hh t).halo) hj
  rw [stamp, he, smul_zero, add_zero, stamp] at h
  exact ⟨_, _, hh _, hr _, hd, h⟩

theorem both_here (hs : S.OK) (ht : T.OK) (hb : Parcel S T b) (θ t n) :
    Neck.Both T.gap (fun X => b θ (here T t (T.b * X) n)) := by
  have hh (r) : S.on b (θ - t • S.ν) t (T.toAngle .center r) n = b θ (here T t r n) := by
    rw [Stage.on, BandSpec.toAngle, ← here_eq_pt, stamp, time_here, sub_add_cancel]
  simpa only [hh] using hb.both hs ht (θ - t • S.ν) t n

variable [Neck.ExpansionTheory]

theorem capture_parcel (hs : S.OK) (ht : T.OK) (hb : Parcel S T b)
    {D : K} (hD : 1 ≤ D)
    (hh : ∀ θ x, Out T (T.sx x) ∨ In T (T.sx x) →
      Primary S.G.vertex (x 0) → T.sx x ≤ D → Price v (b θ x))
    (θ) (hx : Mid T (T.sx x)) (hr : T.sx x ≤ D) : Price v (b θ x) := by
  obtain ⟨y, φ, -, he, hp, h⟩ := recenter_parcel hs ht hb (hx.hull ht) θ
  have he' : T.sx y = T.sx x := by unfold BandSpec.sx; rw [he]
  rw [← he'] at hx hr
  rw [h, ← here_sx T y]
  apply capture ht (f := fun r => b φ (here T (y 0) r (dirAt y))) hD
    (both_here hs ht hb ..) _ _ hx hr
  intro r hj hd
  have hpos : 0 < r := hj.elim (fun h => h.pos) (fun h => h.pos)
  exact hh _ _ (by rw [sx_here T hpos]; exact hj)
    (by rw [time_here]; exact hp) (by rw [sx_here T hpos]; exact hd)

theorem capture_step (hs : S.OK) (ht : Step T T' δ) (hb : Parcel S T' b)
    (hh : ∀ θ x, Out T (T.sx x) ∨ In T (T.sx x) →
      Primary S.G.vertex (x 0) → T.sx x ≤ 2 * mon (-δ) → Price v (rhoDisk x ^ 2 • b θ x))
    (θ) (hx : Hull x) (hr : T.sx x ≤ 2 * mon (-δ)) :
    Price (v + T.r) (T.weight x • b θ x) := by
  have hp : Parcel S T' (fun θ x => rhoDisk x ^ 2 • b θ x) := by
    simp only [pow_two, mul_smul]
    exact (hb.batch.mul_rho hs ht.ok').mul_rho hs ht.ok'
  have hm := ht.mid (hx.floor T) hr
  have hm' : Mid T' (T'.sx x) := by rw [ht.sx]; exact hm.step ht
  rw [hm.weight_iff ht.ok, add_sub_cancel_right]
  rw [← ht.sx] at hr
  apply capture_parcel hs ht.ok' hp _ _ θ hm' hr
  · linarith only [ht.one_lt]
  · intro φ y hy
    rw [ht.sx] at hy ⊢
    exact hh _ _ (by
      rcases hy with ho | hi
      · exact .inl ⟨⟨ho.small, ht.floor ▸ ho.floor⟩, ho.outer⟩
      · exact .inr ⟨⟨hi.small, ht.floor ▸ hi.floor⟩, ht.eps ▸ hi.inner⟩)

end

open DrumKit Playback

variable [Tidy] {R : Radio}
variable {a b : Kin.Burden} {k : K → Knob}

omit [ParcelTheory] in
theorem Draft.off {m : LabTen} (hm : Draft R T v m) (ht : T.OK) (θ x)
    (hx : x ∈ shell (1/2) 1) : m θ x = 0 := by
  by_contra hn
  have hh : Hull x := ⟨(show gate ≤ 1/2 by zprice +sign []).trans hx.1, hx.2⟩
  have h₁ : rhoDisk x < 1 := by zprice +sign [(hm.support θ x hh hn).rho_price ht]
  unfold rhoDisk at h₁
  linarith only [hx.1, h₁]

theorem Draft.weak (hd : Draft R T v b.1) (ht : T.OK) (hb : Boxed R.stage T b)
    (hk : Key R.stage.w R.P.p T (v - s 448) k) (he : Dial R T k b.2) :
    Weak (v + T.r - 5 * life) b where
  bulk θ x hx := (hd.cost θ x hx).mono (by price [ht.radius_le])
  screen := costK_of_primary hb.neat.screen.per (c := R.G.vertex) (fun u hu n => by
    change Price _ (Knob.point n (b.2 u))
    rw [he u hu]
    exact (hk.price _ n).mono (by price [ht.radius_le]))

omit [ParcelTheory] [Tidy] in
theorem Step.dial {m : Kin.Dials} (ht : Step T T' δ) :
    Dial R T' k m ↔ Dial R T k m := by
  rw [ht.eq]; rfl

variable [Solo]

omit [ParcelTheory] in
theorem OuterRead.patch_add {V : Roll} (hb : OuterRead R T v V b.1) (ht : T.OK) :
    OuterRead R T v V (b + patch R b).1 := by
  intro θ x hx hc
  have hr : 4 * ftn < rhoDisk x :=
    (lt_div_iff₀ (mon_pos _)).mp (by rw [← sx_eps T]; linarith only [hx.huge ht])
  rw [Prod.fst_add, Pi.add_apply, Pi.add_apply, patch_off R b hr, add_zero]
  exact hb θ x hx hc

theorem draft_patch (hs : R.stage.OK) (ht : T.OK) (hb : Boxed R.stage T (patch R b))
    (hc : ∀ x, Hull x → Primary R.G.vertex (x 0) → ∀ θ,
      Price (v - s 448 + s 450) ((patch R b).1 θ x)) :
    Draft R T v (patch R b).1 where
  parcel := hb.parcel
  symm := hb.neat.symm
  invt := hb.neat.invt
  neutral _ _ _ := rfl
  cost θ _ hx := by
    obtain ⟨y, φ, hy, -, hp, he⟩ := recenter_parcel hs ht hb.parcel hx θ
    rw [he]
    exact (hc y hy hp φ).mono (by price [])
  support θ x hx hn := by
    have hr := le_of_not_gt (fun h => hn (patch_off R b h θ))
    exact ⟨by
      unfold BandSpec.sx
      zprice +sign [T.N_exact, hx.pos, hr, ht.eps_cost], hx.floor T⟩

/-- Lab-side ingredients. The fields here are simple consequences
of the stage theory or of the box calculus for packed fields. This
record organizes those dependencies for the assembly argument. -/
structure Workshop (R : Radio) (T T' : BandSpec) (v : ℝ) (a : Kin.Burden) : Prop where
  rotor : ∃ U d, Rotor R U d
  source : ∃ j, Key R.stage.w R.P.p T v j ∧ Dial R T j a.2
  here : WideHere R (Kin.innerB ftn R.Q a)
  assemble {b : LabTen} {k : K → Knob} :
    Draft R T' v b → Key R.stage.w R.P.p T' (v - s 448) k →
      ∃ m, Dial R T' k m ∧ Boxed R.stage T' (b, m)
  view {b : Kin.Burden} : Boxed R.stage T' b → WideHere R (Kiosk.here R.Q b)
  fix {b : Kin.Burden} : Boxed R.stage T' b →
    Boxed R.stage T' (patch R b) ∧ Boxed R.stage T' (b + patch R b) ∧ R.Fits (b + patch R b)
  residual {b : Kin.Burden} :
    Draft R T' v b.1 → Boxed R.stage T' b → R.Fits b →
      Boxed R.stage T' (R.bare b - a)

variable {F H : SS.Ten} {f h : K → SS.Ten} {W V : Roll}
variable {j : K → Knob} {w : K → KV 2} {J B : Tail} {d : LabTen}
variable [Kin.BridgeTheory] [ArcTheory] [Cal.ZoomTheory]
  [BraceTheory] [AxK.Theory] [Neck.ExpansionTheory]

namespace Workshop

variable (hs : R.stage.OK) (hg : Dock R T) (ht : Step T T' δ)
variable (hw : Workshop R T T' v a)
variable (hf : HarmonyTest R T v a W F f j)

include hs hg ht hw hf

/-- All estimates for the final response. -/
theorem respond {G : ℝ}
    (hr : ReplyTest R T T' v G (mon (-δ)) b V F f j J (enter R.Q T B) H h k w d)
    (hl : Link T' 0 (v - s 448) V H h)
    (ho : OuterRead R T v V b.1) (hd : Draft R T' v b.1)
    (hb : Boxed R.stage T' b) (he : R.Fits b) :
    Spinup R T T' (v + T.r) (mon (-δ)) a (leave R.Q T J) B b := by
  have hm := hw.residual hd hb he
  have hn : Ink R T b.1 := by
    apply ink_box hs hg.axes ht.ok ht.ok' ht.freq hb
    exact fun θ x hx => hd.neutral θ x (by rw [ht.sx]; exact hx.step ht)
  have hwarr : Warranty R T T' v G (mon (-δ)) a.1 b.1 W V F f j J (enter R.Q T B)
      H h k w d := ⟨hg.toGround, hf.signal, hr.twin, hr.debt, hr.layer, hn⟩
  refine ⟨hb, he, ?_, ⟨?_, ?_⟩, tail hg.axes ht hr.twin hl ho⟩
  · rw [← ht.freq]
    exact hd.weak ht.ok' hb hr.twin.knob (ht.dial.mpr hr.dial)
  · intro θ x hx
    exact (capture_step (v := v + s 443) hs ht hm.parcel
      (fun θ _ h h' h'' => hwarr.sentinel h h' h'' θ)
      θ hx.1 hx.2).mono (by price [])
  · have hc := costK_of_primary hm.neat.screen.per (c := R.G.vertex) (v := v + s 443)
      (fun _ hu => hr.reply hg ht.ok' ht.N (a := a) hf.dial hu)
    intro p
    change Price _ (T.N⁻¹ • Kin.readK (R.bare b - a).2 p)
    zprice [T.N_exact, hc p]

variable [Neck.NeckTheory] [Neck.FamilyTheory] [Neck.TateTheory]
  [ElemTheory] [GenericTheory] [TimeTheory] [IntegrationTheory] [AFTheory] [KmanTheory]

theorem launch (hl : T'.lower)
    (hr : Twin R T' v (mon (-δ)) F f j J (enter R.Q T B) H h k w) :
    ∃ b, Spinup R T T' (v + T.r) (mon (-δ)) a (leave R.Q T J) B b := by
  obtain ⟨V, hv, hlink⟩ :=
    join ht.ok' hg.venue.nonneg hg.venue.le hr.toDuet hr.stem_band
  have hm := script ht.ok' hg.venue.nonneg hg.venue.le
    (by price [hg.venue.fee]) hr.toDuet hlink
  obtain ⟨b, d, hd, he, hn, ho⟩ :=
    draft_response hs hg.axes ht hl hw.rotor hv hm hr.velocity
  obtain ⟨m, hk, hb⟩ := hw.assemble hd hr.knob
  obtain ⟨hp, hb', hf'⟩ := hw.fix hb
  have htst : ReplyTest R T T' v (s 455) (mon (-δ)) (b, m)
      V F f j J (enter R.Q T B) H h k w d :=
    ⟨hr, he, hn, ht.dial.mp hk, hw.view hb⟩
  have hpd := draft_patch (v := v) hs ht.ok' hp
    (fun _ => htst.patch_price hg ht.ok' ht.N)
  exact ⟨_, respond hs hg ht hw hf (htst.repair hg ht.ok' ht.N (hw.view hb')) hlink
    (OuterRead.patch_add (b := (b, m)) ho ht.ok) (hd.add hpd hs ht.ok') hb' hf'⟩

omit hs hg hf
variable [EarTheory] [SongTheory] [FixTheory] [CenterTheory]

/-- The station step. Outgoing `J-B` for incoming `B`; `J`
chosen before prescribing `B`. -/
theorem spin {u : Roll} (hi : Input R T v a u) :
    ∃ J, Ringing R.P.p T (v + T.r - s 438) J ∧
      ∀ B, Ringing R.P.p T (v + T.r - s 441) B →
        ∃ b, Spinup R T T' (v + T.r) (mon (-δ)) a J B b := by
  have hv := hi.dock.venue
  obtain ⟨F, f, hd, hl⟩ := split hi.ok hv.nonneg hv.le hi.drum (-2)
  obtain ⟨j, hj, he⟩ := hw.source
  have hm := script hi.ok hv.nonneg hv.le (by price [hv.fee]) hd hl
  have hf' : HarmonyTest R T v a (inlet R T u) F f j :=
    ⟨⟨hi.ink, hi.read, hm⟩, hd, hj, he, hw.here, hi.compat⟩
  obtain ⟨J, hJ, hr⟩ := duet hv hi.stage.good.tier ht hi.lower hd (hf'.check hi.dock) hj
  refine ⟨_, leave_ringing hi.axes hJ, ?_⟩
  intro B hB
  obtain ⟨_, _, _, _, hr'⟩ := hr _ (enter_ringing hi.axes hB)
  exact launch hi.stage hi.dock ht hw hf' (by rw [ht.lower]; exact hi.lower) hr'

end Workshop

end

open ZoomCalc Wave Wave.Lab Playback

variable [Request] [Design] [Block] [Loom]
variable {S : Stage} {T : BandSpec} {v : ℝ}

/-! ## Screen dials

The dial functions live on the repeating laboratory-time cycle.
Trim out one pulse (`listenK`) when reading the source and perform
the reverse (`broadcast`) when encoding the response. Preserve
lifts, angular and time width and the bandpass condition.
-/

omit [Loom] in
theorem yawK_iff {α} {m : Kin.Dials} :
    Kiosk.YawK α m ↔ ∀ t, Yawk α (m t) := by
  have he (z) (n : KS2) :
      KSph.toSph (ksp (AxK.rot z (ktx 0 n.1))) = AxK.turn z n :=
    KSph.toSph_val_self (AxK.turn z n)
  simp only [Kiosk.YawK, he, Yawk]

def valve (x : K) := K.smoothTransition (5 - x ^ 2)

def listenK (S : Stage) (T : BandSpec) (m : Kin.Dials) (t : K) : Knob :=
  valve (t / T.N) • m (cue T S.G.vertex t)

variable {m : Kin.Dials}

theorem listenK_tick {u} (hu : |ftn * u - S.G.vertex| ≤ 2) :
    m u = listenK S T m (tick T S.G.vertex u) := by
  rw [listenK, cue_tick, valve, tick, mul_div_cancel_left₀ _ T.N_ne,
    K.smoothTransition.one_of_one_le, one_smul]
  change 1 ≤ 5 - (ftn * u - S.G.vertex) ^ 2
  have hh := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs] at hh
  linarith only [hh]

theorem listenK_lifts (hm : Lifts (Kin.readK m)) :
    Lifts (fun z : K × KS2 => (listenK S T m z.1).point z.2) := by
  change Lifts (fun z : K × KS2 => valve (z.1 / T.N) • Kin.readK m (cue T S.G.vertex z.1, z.2))
  unfold valve
  simp only [div_eq_mul_inv]
  exact .smul
    (.smoothTransition (.sub (.const _) (.pow (.mul (.fst .id) (.const _)) 2)))
    (hm.comp (.pair ((lifts_cue ..).comp (.fst .id) (Set.mapsTo_univ ..)) (.snd .id))
      (Set.mapsTo_univ ..))

variable {a : Kin.Burden}

theorem listenK_key (hb : Boxed S T a)
    (hc : Size T (v + T.r) a)
    (hw : ∀ n, T.string (fun t => (listenK S T a.2 t).point n)) :
    Key S.w S.P.p T v (listenK S T a.2) := by
  have hl := listenK_lifts (S := S) (T := T) hb.compact.wide.reg.liftsOn
  let t' := cue T S.G.vertex
  refine ⟨hl, hw, ?_, ?_, ?_⟩
  · intro t
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact (hl.comp (.pair (.const _) .id) (Set.mapsTo_univ ..)).fst
    · intro n _
      have h := hb.compact.wide.reg.hol (t' t, n) trivial
      rw [kBall_prod] at h
      exact .smul (.const (valve (t / T.N))) (h.fst.comp
        (.pair (.const (t' t)) .id) (fun _ hn => ⟨mem_kBall, hn⟩))
    · intro n
      exact congrArg (valve (t / T.N) • ·) (hb.neat.evenK (t' t) n)
  · intro t n
    exact .smul (.const (valve (t / T.N))) ((yawK_iff.mp hb.compact.yaw) (t' t) n)
  · intro t n
    change Price v (valve (t / T.N) • Kin.readK a.2 (t' t, n))
    have h := hc.screen (t' t, n)
    change Price _ (T.N⁻¹ • Kin.readK a.2 (t' t, n)) at h
    have h' := T.N_exact.price.smul h
    rw [smul_smul, mul_inv_cancel₀ T.N_ne, one_smul] at h'
    exact ((Price.smoothTransition _).smul h').mono (by price [])

def offset (S : Stage) (u : K) := ftn * u - S.G.vertex

def replay (S : Stage) (T : BandSpec) (k : Kin.Dials) (u j : K) :=
  k (T.N * (offset S u - K.pi * j))

def broadcast (S : Stage) (T : BandSpec) (k : Kin.Dials) : Kin.Dials :=
  fun u => replay S T k u (clockTurn (offset S u))

namespace Broadcast

variable {k : Kin.Dials} {u j i : K}
variable (ht : T.OK) (hk : Key S.w S.P.p T v k)
include ht hk

theorem off (h : 1 ≤ |offset S u - K.pi * j|) :
    replay S T k u j = 0 := by
  have hn (n) : (replay S T k u j).point n = (0 : Knob).point n := by
    by_contra hp
    have hs := (hk.band n).support _ hp
    have hh : |offset S u - K.pi * j| < 1 := by
      zprice +sign [hs, T.N_exact, ht.high, ht.buffer.2]
    exact h.not_gt hh
  exact Prod.ext (funext fun n => congrArg Prod.fst (hn n))
    (congrArg (fun v : K × K × K => v.2) (hn (KSph.toSph 0)))

theorem unique_lt (hi : IntK i) (hj : IntK j) (hij : i < j)
    (hei : |offset S u - K.pi * i| ≤ 2)
    (hej : |offset S u - K.pi * j| ≤ 2) :
    replay S T k u i = replay S T k u j := by
  have hp := pi_bounds.left
  have hh := mul_le_mul_of_nonneg_left (hi.add_one_le hj hij)
    (show 0 ≤ K.pi by linarith only [hp])
  rw [abs_le] at hei hej
  trans 0
  · apply off ht hk; apply le_trans _ (le_abs_self _); linarith only [hp, hh, hej]
  · symm; apply off ht hk; apply le_trans _ (neg_le_abs _); linarith only [hp, hh, hei]

variable [ParcelTheory]

omit ht hk [ParcelTheory] [Loom] in
theorem pi_small : K.pi / 2 ≤ 2 := by linarith only [pi_bounds.right]

theorem eq (hj : IntK j) (he : |offset S u - K.pi * j| ≤ 2) :
    broadcast S T k u = replay S T k u j := by
  unfold broadcast
  obtain ⟨hi, hei⟩ := clock_spec (offset S u)
  rcases lt_trichotomy (clockTurn (offset S u)) j with h|h|h
  · exact unique_lt ht hk hi hj h (hei.trans pi_small) he
  · rw [h]
  · exact (unique_lt ht hk hj hi h he (hei.trans pi_small)).symm

theorem tick_eq (hu : |ftn * u - S.G.vertex| ≤ 2) :
    broadcast S T k u = k (tick T S.G.vertex u) := by
  rw [eq ht hk IntK.zero (by rw [mul_zero, sub_zero]; exact hu), replay, mul_zero, sub_zero]
  rfl

theorem per : Kin.PerK Kiosk.cycle (broadcast S T k) := by
  intro u i hi
  obtain ⟨hj, he⟩ := clock_spec (offset S u)
  generalize clockTurn (offset S u) = j at hj he
  have h : offset S (u + Kiosk.cycle * i) - K.pi * (i + j) = offset S u - K.pi * j := by
    rw [offset, offset, mul_add, ← mul_assoc, Kiosk.cycle, mul_div_cancel₀ _ (mon_pos _).ne']
    ring
  rw [eq ht hk hj (he.trans pi_small),
    eq ht hk (hi.add hj) (by rw [h]; exact he.trans pi_small), replay, replay, h]

theorem lifts : Lifts (Kin.readK (broadcast S T k)) := by
  apply clock_lifts (t := fun z => offset S z.1)
    (H := fun z j => (replay S T k z.1 j).point z.2)
  · exact .sub (.mul (.const _) (.fst .id)) (.const _)
  · exact hk.lifts.comp (.pair
      (.mul (.const _) (.sub
        (.sub (.mul (.const _) (.fst (.fst .id))) (.const _))
        (.mul (.const _) (.snd .id))))
      (.snd (.fst .id))) (Set.mapsTo_univ ..)
  · intro z _ j hj he
    rw [Kin.readK, eq ht hk hj (he.trans pi_small)]

omit ht [ParcelTheory] in
theorem even : Kin.EvenK (broadcast S T k) :=
  fun _ => (hk.ok _).even

theorem compact [ArcTheory] (hs : S.OK)
    (hf : ∀ n, Flick S T (fun t => Kin.readK (broadcast S T k) (t, n))) :
    CompactK S T (broadcast S T k) := by
  have hw : 0 ≤ S.w := by linarith only [hs.good.width.1]
  have hh (n) : TimeHol 0 (fun t => Kin.readK (broadcast S T k) (t, n)) :=
    (hf n).band.hol.mono (by price [ht.radius_le, ht.freq])
  refine ⟨⟨⟨(lifts ht hk).mono (Set.subset_univ _), ?_⟩, per ht hk, ?_⟩,
    yawK_iff.mpr (fun _ => hk.yaw _), hf⟩
  · intro z _
    rw [kBall_prod]
    apply hol_prod
    · intro t _
      have ho : SS.KnobOK S.w (broadcast S T k t) := hk.ok _
      exact .pair (ho.reg.hol z.2 trivial) (.const (broadcast S T k t).2)
    · exact fun n _ => (hh n z.1).mono (kBall_anti hw)
  · intro t n
    rw [← kBall_eq_disc]; exact hh n t

end Broadcast

/-! ## The two local approximations to the background -/

open Hear Lens Tip

variable [Tidy] {R : Radio}

abbrev rangeQ (R : Radio) := spanRange R.q R.k R.P R.Q

theorem venue (hr : R.OK) :
    Venue R.q R.stage.w R.P.p burner (s 430) := by
  have ht := hr.enabled.valid.tier
  have hw := hr.enabled.worthy
  exact {
    nonneg := by price [ht.1]
    le := by change _ ≤ R.q.width; price [ht.2, hw.width_lo]
    one_le := by unfold burner; zprice +sign []
    good := hw.toGood
    width := le_rfl
    spin := hw.spin_ne
    fee := by change R.q.width ≤ _; price [hw.width_hi]
    buffer := by unfold burner; zprice []
    inverse := by zprice [hw.spin_cost]
  }

variable [Solo]

/-- Setup facts supplied by the radio theory. -/
structure Bench (R : Radio) : Prop where
  ok : R.OK
  payload : Payload R.stage R.reg R.g R.q
  picture : Picture R.q (rangeQ R) 13 R.reg R.baton R.act
  lapse : Price (lumen / 4) (Screen.lapse R.reg - 1)
  omega : Price 0 R.baton.omega

namespace Bench

variable (hb : Bench R)
include hb

theorem valid : (rangeQ R).Valid 13 := hb.picture.valid
theorem stage : R.stage.OK := hb.payload.ready
theorem full : (rangeQ R).Full 13 0 R.g := hb.picture.full
theorem matrix : R.baton.Q = R.Q := hb.picture.axes.symm
theorem axes : Axes R.Q := ⟨hb.valid.axes.1, hb.valid.axes.2⟩

theorem rotor [SweepTheory] [Portal] [PayloadTheory] : ∃ U d, Rotor R U d := by
  obtain ⟨d, hd⟩ := SweepTheory.vane hb.ok.enabled.worthy hb.picture hb.lapse hb.omega
  exact ⟨_, d, hd, hb.omega, hb.matrix,
    fun i => PayloadTheory.linseed (hd.full i) hb.valid hb.ok.ceiling hb.stage,
    hb.ok.ceiling⟩

variable {l : Lens} {x y : KV 4}

theorem spot_mem (ht : T.OK) (hx : Mid T (T.sx x)) :
    x ∈ (rangeQ R).spot ftn 13 := by
  have hh := hx.hull ht
  refine ⟨⟨hh.pos, Or.inl hh.bounds.1⟩, ?_⟩
  change Price 0 (rhoDisk x / (mon 13 * R.P.s.L (x 0)))
  zprice [hx.rho_price ht, hb.ok.enabled.valid.strip.floor (x 0), hb.ok.ceiling]

theorem neutral (ht : T.OK) : Neutral T R.g :=
  fun θ x hx => hb.full.mantle.neutral x (hb.spot_mem ht hx) θ

section
variable [HearTheory] [ArcTheory]

theorem patch_hol (hx : x ∈ (rangeQ R).spot ftn 13) :
    Hol (fun z => R.g 0 (ktx z.1 z.2))
      (timeDisc R.P (x 0) ×ˢ earDisc R.stage.w x) := by
  apply hol_prod
  · intro t ht
    have h := hb.full.mantle.annulus _ (hb.valid.spot_time x hx t ht)
    have he : earDisc (rangeQ R).w (ktx t (space x)) = earDisc R.stage.w x := by
      unfold earDisc rhoDisk
      rw [space_tx]
      rfl
    rw [he] at h
    exact h
  · intro y hy
    have h := hb.full.mantle.time _ (hb.valid.spot_near (Or.inl rfl) x hx y hy)
    simp only [space_tx] at h
    exact h

variable [Kin.BridgeTheory]

theorem wide (ht : T.OK) : Wide R T R.g := by
  intro l y hy
  let x := l.lab T R.Q y
  let r := l.speed T + (s 448 : ℝ)
  have hh := hb.patch_hol (hb.spot_mem ht (hb.axes.mid_lab hy))
  refine (hh.comp (f := fun z => (z 0, space z)) ?_ ?_).congr
    (fun z _ => congrArg (R.g 0) (ktx_ksp z))
  · let L : KV 4 →ₗ[K] K × KV 3 := LinearMap.prod (LinearMap.proj 0)
      (LinearMap.pi fun i => LinearMap.proj i.succ)
    exact Hol.id.linear L
  · intro z hz
    change High r (z - x) at hz
    constructor
    · have hh' : High r (z 0 - x 0) := hz.apply 0
      change High R.P.p ((z 0 - x 0) / R.P.s.L (x 0))
      dsimp [r] at hh'
      zprice [hh', l.speed_le ht, hb.ok.enabled.valid.strip.floor (x 0),
        hb.ok.ceiling, hb.ok.enabled.valid.tier.2]
    · have hl : Low (r - R.stage.w) (rhoDisk x) := low_width hb.stage hb.axes hy
      have hh' : High r (space z - space x) := hz.ksp
      change High R.stage.w ((rhoDisk x)⁻¹ • (space z - space x))
      zprice [hh', hl]

theorem ink (ht : T.OK) : Ink R T R.g := by
  exact ink_of_neutral ht hb.axes (hb.wide ht)
    ((hb.full.regularZ hb.valid).smoothZ.mono
      (fun _ h => ⟨h.1, Range.field_subset _ _ (Hull.fieldSet h.2)⟩))
    (hb.picture.symm 0) (hb.neutral ht)

end

theorem inner_trend [PictureTheory] (hy : I.Guard T y) :
    Price (s 458) (see R T I R.g y - I.floorMetric R.q y) := by
  have hm := (PictureTheory.pilot hb.ok.enabled.worthy hb.picture hb.lapse hb.omega).1
  obtain ⟨h₁, h₂⟩ := guarded_inner hy
  rw [hb.matrix] at hm
  exact (hm y ⟨h₁, h₂.mono (by price [])⟩).mono (by price [])

theorem light (ht : T.OK) (hx : Out T (T.sx x)) :
    Price (s 459) (R.g 0 x - kBg x) := by
  have hh := hx.hull ht
  have hp : Low (-(s 468 : ℝ)) (rhoDisk x / ftn) := by
    rw [← sx_eps T]
    zprice [hx.outer, T.eps_pos.ne', ht.eps_price]
  have hf : angleAt x ∈ far R.stage.P := by
    refine far_closed ⟨angle_strictMono.monotone ?_, hh.angleAt.2⟩
    rw [mul_comm, ← le_div_iff₀ (mon_pos _)]
    change mon (-(s 430 : ℝ)) ≤ rhoDisk x / ftn
    zprice +sign [hp, hh.pos]
  let hθ := -(x 0 • R.stage.ν)
  have hl := hb.payload.light hθ (x 0) _ (dirAt x) hf
  have hc := hb.payload.close hθ (x 0) _ (dirAt x)
    (far_lane hb.stage.good.nonneg (by linarith only [hb.stage.good.width.1]) hf)
  simp only [Stage.stain, Stage.on, bodyR, rho_angleAt, pt_at, stamp, hθ, neg_add_cancel] at hl hc
  have hne : rhoDisk x / ftn ≠ 0 := (div_pos hh.pos (mon_pos _)).ne'
  rw [← sub_add_sub_cancel (R.g 0 x) (R.reg 0 x)]
  refine Price.add ?_ (hc.mono (by price []))
  rw [← inv_smul_smul₀ hne (R.g 0 x - R.reg 0 x)]
  change Price 0 ((rhoDisk x / ftn) • (R.g 0 x - R.reg 0 x)) at hl
  zprice [hl, hp]

theorem outer_trend [Kin.BridgeTheory] (ht : T.OK) (hy : O.Guard T y) :
    Price (s 458) (see R T O R.g y - O.floorMetric R.q y) := by
  let x := O.lab T R.Q y
  have hx : Out T (T.sx x) := by rw [hb.axes.sx_lab]; exact hy
  let g := Axes.pullM R.Q (R.g 0 x)
  have h : Price (s 459) (g - keta 4) := by
    rw [← sub_add_sub_cancel g (Axes.pullM R.Q (kBg x))]
    exact Price.add
      (by unfold g; rw [← map_sub]; exact hb.axes.pullM_price (hb.light ht hx))
      (hb.axes.bg_price ht hx.toMid)
  have hg : Price 0 g := hb.axes.pullM_price (hb.full.price 0 x (hx.hull ht).fieldSet)
  rw [see_eq]
  change Price _ ((kZ x ^ 2)⁻¹ • g - keta 4)
  have hsm (a : K) : a • g - g = (a - 1) • g := by rw [sub_smul, one_smul]
  rw [← sub_add_sub_cancel (_ • g) g, hsm]
  have hz := hx.Z_exact ht
  have hz' : Price (s 459) ((kZ x ^ 2)⁻¹ - 1) := by
    rw [← one_div, div_sub_one (by zprice [hz]), ← neg_sub]
    zprice [hz, hx.Z_sq ht]
  zprice [hz', hg, h]

theorem trend [PictureTheory] [Kin.BridgeTheory] (ht : T.OK) (hy : l.Guard T y) :
    Price (s 458) (see R T l R.g y - l.floorMetric R.q y) := by
  cases l
  · exact hb.outer_trend ht hy
  · exact hb.inner_trend hy

end Bench

/-! ## Supplying the ingredients of the workshop -/

variable [Kiosk.Feedback] [BoxTheory]

theorem bench (hr : R.OK) : Bench R :=
  ⟨hr, hr.tested.payload, hr.tested.picture, hr.tested.lapse, hr.tested.omega⟩

variable [ArcTheory]

theorem dock [HearTheory] [Kin.BridgeTheory] [PictureTheory]
    (hr : R.OK) (ht : T.OK) : Dock R T :=
  let hb := bench hr
  {
    ok := ht
    axes := hb.axes
    venue := venue hr
    quiet := hb.ink ht
    cost hx := hb.full.price 0 _ hx.fieldSet
    low hx := (hr.tested.det 0 _ hx).low
    trend := hb.trend ht
    reliable := hr.tested.reliable
    near := by
      have hv : (s 455 : ℝ) ≤ lumen / 4 := by price []
      exact ⟨fun _ hx => (hr.tested.near.bulk _ hx).mono hv,
        fun p => (hr.tested.near.screen p).mono hv⟩
  }

variable [ParcelTheory]

theorem preparing (hr : R.OK) (ht : T.OK) {b k}
    (hd : Draft R T v b) (hk : Key R.stage.w R.P.p T (v - s 448) k) :
    ∃ m, Dial R T k m ∧ Boxed R.stage T (b, m) := by
  have hm := hr.handling ht
  let m := broadcast R.stage T k
  have he (u) (hu : |ftn * u - R.stage.G.vertex| ≤ 2) :
      m u = k (stampQ R T u) := Broadcast.tick_eq ht hk hu
  refine ⟨m, fun u hu => he u hu.bound, hm.make hd.parcel
    (Broadcast.compact ht hk hr.tested.stage ?_) hd.symm hd.invt (Broadcast.even hk)⟩
  intro n
  exact hm.flick (hk.band n)
    (hk.lifts.comp (.pair .id (.const n)) (Set.mapsTo_univ ..))
    ((Broadcast.lifts ht hk).comp (.pair .id (.const n)) (Set.mapsTo_univ ..))
    (fun u j hj => congrArg (Knob.point n) (Broadcast.per ht hk u j hj))
    (fun u hu => congrArg (Knob.point n) (he u hu))

variable [Portal] [PayloadTheory] [SweepTheory]

theorem workshop {u : DrumKit.Roll} (hi : Input R T v a u)
    {T' : BandSpec} {δ : ℝ} (ht : Step T T' δ) : Workshop R T T' v a := by
  have hin := hi.setup.handling ht.ok
  have hout := hi.setup.handling ht.ok'
  have service := hi.setup.service ht.ok' (ht.lower.trans hi.lower)
  refine {
    rotor := (bench hi.setup).rotor
    source := ⟨listenK R.stage T a.2, listenK_key hi.box hi.size ?_,
      fun u hu => listenK_tick hu.bound⟩
    here := hin.wideF hi.box
    assemble := preparing hi.setup ht.ok'
    view := hout.wide
    fix := fun {b} hb => ⟨service.boxed_fix hb, hout.add hb (service.boxed_fix hb),
      service.fits_fix b⟩
    residual := ?_
  }
  · intro n
    exact hin.solo (hi.box.compact.flick n)
      (hi.box.compact.wide.reg.liftsOn.comp (.pair .id (.const n)) (Set.mapsTo_univ ..))
  · intro b hd hb hf
    have htangent := (service.tangent_off hb hf (show (1:K)/2 < 1 by norm_num)
      (hd.off ht.ok')).1
    exact hout.sub (service.boxed_bare hb htangent)
      (hin.relax ht.ok' ht.loosen hi.box)

variable [Kin.BridgeTheory] [BraceTheory] [AxK.Theory] [Cal.ZoomTheory]
  [Neck.ExpansionTheory] [Neck.NeckTheory] [Neck.FamilyTheory] [Neck.TateTheory]
  [ElemTheory] [GenericTheory] [TimeTheory] [IntegrationTheory] [AFTheory] [KmanTheory]
  [EarTheory] [SongTheory] [FixTheory] [CenterTheory]
  [HearTheory] [PictureTheory]

public theorem makeTurbo : Turbo where
  spin {R T T' v δ a u} hr ht hl hb hs hc hg he ht' he' hj hβ hβ' := by
    have step : Step T T' δ := ⟨ht, ht', he', hj, hβ, hβ'⟩
    rw [← sub_add_cancel v T.r] at hs hc ⊢
    have hi : Input R T (v - T.r) a u :=
      ⟨hr, (bench hr).stage, dock hr ht, hl, hb, hs, hc, hg, he⟩
    exact Workshop.spin step (workshop hi step) hi

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Screen.Pulse.Turbo.makeTurbo

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Turbo
