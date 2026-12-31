module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Decode.Wire
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Wedge.Head
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Play.Lock.RayLock
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.TipAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cusp.SlotTwistAPI
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Decode

open scoped Names

open_stabilization_methods

/-!
# Decoder reference and slot law

We use a fixed reference board at a wedge station. Here we collect
our hypotheses and some consequences; in particular stability of
footprint conditions.

A stem rig produces the smooth field and frame. It can feed
the slot equations via a finite lens; we derive wires for
all the lens data except wave slots. Given exact (and linearized)
frame alignment, we use the cast to supply the wave slots
(and variation) and obtain the exact full slot law, with
the same wire regularity.

The two main estimates/interfaces here are `Rig.Locked.slots`
(variation and family regularity) and `Rig.Locked.cast`
(unique casting, for inserting the desired linear solutions).
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

open Filter Topology SmoothBranching.Ultra
open scoped ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {θ : Turf} {B : Board θ}

open Set Branching.Wedge SmoothBranching.Wedge Branching.EAlg SmoothBranching.EAlg
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise Cusp.Fast

abbrev primer (B : Board θ) := B.M.primer B.τ

section
variable [Cusp.Engine] [Tracks]

structure Stage (B : Board θ) : Prop where
  axle : B.Axle
  ki : ∀ x ∈ B.E, sp x ∈ Ha.ki
  live : B.τ.Live ⊤
  approx : Ha.Setup.Approx (2 * θ.S) B.τ.setup B.τ.setup
  primed : Primed B.τ B.M
  sounds : Sounds .base B.τ B.M 1 B.τ.rates.m B.τ.u B.τ.cusp B.τ.slots
  sounds_song {β : Budget} {A : Hy (ℝ → ℝ)} {w : Hy (Song θ)}
    (hw : WInput β B.τ B.M.lo w A) :
    Sounds β B.τ B.M A θ.underfoot w.u (songCusp B.τ w) w.slots

namespace Stage

lemma of_vocal [Gear.Climate] [RegularityAPI] [PrimerAPI] {s : Show θ}
    (h : Vocal s B.τ B.M) (e : s.toTake = B.τ)
    (a : B.Axle) (k : ∀ x ∈ B.E, sp x ∈ Ha.ki) :
    Stage B :=
  ⟨a, k, (ev_const.mp h.on).toLive, e ▸ h.near.setup, h.primed, h.sounds, h.sounds_song⟩

variable (h : Stage B)
include h

lemma valid : θ.Valid := h.live.valid

lemma pos : 0 < B.P := h.live.pos

lemma stats : PrimerStats B.τ B.M :=
  ev_const.mp h.primed.stats

lemma primer_lamp [Cusp.LocatorAPI] : (primer B).Lamp univ :=
  h.stats.motion.lamp h.valid

lemma prepared [Cusp.LocatorAPI] : B.τ.tip.Prepared B.P := by
  have v : B.τ.tip.Base univ := ⟨h.live.reg.toFine, h.live.reg.base⟩
  exact ⟨⟨v, h.primer_lamp.fclass, h.live.law.framed v h.valid⟩, h.pos,
    h.live.periodic, h.live.damped⟩

lemma rates : B.τ.rates.Valid θ.a := h.live.reg.bright.valid

omit h [Cusp.Engine] [Tracks] in
lemma alpha (θ : Turf) : 0 < θ.α := Frame.common_pos _

lemma alpha_small : θ.α < 0.01 := Frame.common_small h.rates.large

lemma minimum_eq : minimum B = Real.exp (-2 * B.τ.γ * B.P) :=
  min_eq_right (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num)
      (mul_nonneg (pow_nonneg (alpha θ).le _) h.rates.κ_pos.le)) h.pos.le))

lemma gap : Gap B (Play.Lock.gap B.τ.rates) := by
  have lt : 2 * θ.α ^ 9 < θ.α ^ 3 / 4 := by
    rw [show (9 : ℕ) = 6 + 3 from rfl, pow_add, ← mul_assoc, div_eq_inv_mul]
    gcongr
    · exact pow_pos (alpha θ) _
    · linarith [pow_le_pow_left₀ (alpha θ).le h.alpha_small.le 6]
  have k := mul_lt_mul_of_pos_left (lt.trans h.rates.gap) h.rates.κ_pos
  rw [mul_sub, h.rates.κ_mul_α, h.rates.κ_mul_α] at k
  refine ⟨h.pos.le, ?_⟩
  rw [Green.K, h.minimum_eq, ← Real.exp_add, Real.one_lt_exp_iff, ← add_mul]
  exact mul_pos (by unfold Play.Lock.gap Take.γ; linarith) h.pos

lemma margin : Real.exp (-B.τ.tip.margin * B.P) ≤ minimum B := by
  have k : 2 * B.τ.γ ≤ B.τ.tip.margin := by
    unfold Take.γ Cusp.Input.margin
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ h.rates.κ_pos.le
    rw [pow_succ, ← mul_assoc]
    gcongr
    · exact (alpha θ).le
    · linarith [pow_le_pow_left₀ (alpha θ).le h.alpha_small.le 8]
  rw [h.minimum_eq]
  gcongr
  · exact h.pos.le
  · linarith

lemma seen_margin :
    ∀ᶠ q in seen B, Real.exp (-B.τ.tip.margin * B.P) ≤ ‖q.z‖ :=
  seen_iff.mpr fun _ _ ht _ _ => ht.hz.lower.mono fun hz => h.margin.trans hz

lemma setting_profile : Ha.Profile ⊤ B.τ.tip.s :=
  h.live.studio.setup.smooth.localS

end Stage

end

variable {R : Type}

lemma time_shift (t P : ℝ) (x : V 3) : tx t x + tx P 0 = tx (t+P) x := by
  rw [← tx_add, add_zero]

lemma ground_periodic {f : Ground R} {P : ℝ} :
    Function.Periodic f.uncurry (tx P 0) ↔ Function.Periodic f P := by
  constructor
  · intro h t; funext x; simpa only [time_shift, Ground.uncurry_tx] using h (tx t x)
  · intro h y; rw [← tx_sp y, time_shift, Ground.uncurry_tx, h, Ground.uncurry_tx]

open Branching.Micro SmoothBranching.Micro in
lemma profile_jet [NormedAddCommGroup R] [NormedSpace ℝ R] {f : Ground R}
    (hf : Ha.Profile ⊤ f) {P : ℝ} (hp : 0 < P) (ht : Function.Periodic f P) (x : Hy (V 4)) :
    AllJetAt .base 1 f.uncurry x := by
  choose k hk using (exists_norm_add_grid_le (n := 3))
  let a : Hy (V 4) := tx 0 (grid (k (sp x)))
  have hs : Ev (‖sp (a+x)‖ ≤ 1/2) := .of_forall (by
    intro; unfold a; rw [add_comm, sp_add, sp_tx]; exact hk _)
  refine ((periodic_jet _ hf.cd (ground_periodic.mpr ht) hp hs).comp_add_left a).congr ?_
  refine .of_forall (.of_forall fun y => ?_)
  change _ = f.uncurry (tx 0 (grid _) + y)
  rw [add_comm, ← tx_sp y, ← tx_add, add_zero, Ground.uncurry_tx, Ground.uncurry_tx]
  exact (hf.per ..).symm

lemma class_univ [NormedAddCommGroup R] [NormedSpace ℝ R] {f : Ground R} {n : ℕ} :
    f.Class n univ ↔ ContDiff ℝ n f.uncurry :=
  ⟨fun h => contDiff_iff_contDiffAt.mpr fun x => by rw [← tx_sp x]; exact h _ trivial _,
    fun h _ _ _ => h.contDiffAt⟩

lemma periodic_compact [TopologicalSpace R] {g : ℝ → R} {P : ℝ}
    (hg : Continuous g) (hp : Function.Periodic g P) (h : 0 < P) :
    IsCompact (range g) :=
  hp.image_Icc h 0 ▸ isCompact_Icc.image hg

section
open SmoothBranching.Ultra.Extensions
open scoped SmoothBranching.Ultra.UPar
variable [Cusp.Engine] [Tracks]

lemma Stage.safe (h : Stage B) :
    ∃ K : Set (Ten ℝ), IsCompact K ∧ (∀ u ∈ K, Reduced.Good u) ∧
      ∀ x ∈ B.E, B.key.base x ∈ K := by
  let T := Icc 0 (0+B.P) ×ˢ Ha.ki
  have c : IsCompact T := isCompact_Icc.prod (isCompact_rad_le _)
  have u := (class_univ.mp h.live.smooth).continuous
  refine ⟨_, c.image (u.comp (txCLE 3).continuous), ?_, ?_⟩
  · rintro _ ⟨⟨t,x⟩, hx, rfl⟩
    change Reduced.Good (B.τ.u.uncurry (tx t x))
    rw [Ground.uncurry_tx]
    exact h.live.studio.good _ _ hx.2
  · intro x hx
    obtain ⟨y, hy, he⟩ := h.live.period.exists_mem_Ico h.pos (x 0) 0
    refine ⟨(y, sp x), ⟨Ico_subset_Icc_self hy, h.ki x hx⟩, ?_⟩
    change B.τ.u.uncurry (tx y _) = _
    rw [Ground.uncurry_tx, ← he]
    rfl

def dummy (B : Board θ) (f : ℝ → Frame.Slot θ.a) : Take θ :=
  { B.τ with slots := fun t => (f t, 0) }

/-- Footprint obligations depending only on the frame. -/
structure Small (B : Board θ) (f : ℝ → Frame.Slot θ.a) : Prop where
  cut : 0 < B.τ.cut
  foot : (dummy B f).Foot univ
  small : ∀ t ∈ univ, (dummy B f).tip.footprint B.τ.cut t ⊆ Metric.ball 0 0.12

lemma Stage.read_j1 (h : Stage B) :
    Continuous (fun a : ℝ × Frame.Slot θ.a => B.τ.u.j1.uncurry (a.2.pt a.1)) := by
  have kb : (1 : ℝ) ≤ θ.B := by upar at h.valid.tower
  have kc : 1 ≤ θ.B := by exact_mod_cast kb
  have hk : 0 + 1 ≤ Cusp.buffer θ := by
    unfold Cusp.buffer Cusp.N
    exact Nat.mul_pos (by decide) (pow_pos kc 2)
  refine (class_univ.mp ((h.live.reg.base.u.of_le hk).j1)).continuous.comp ?_
  have x : Continuous (fun f : Frame.Slot θ.a => f.X 0) :=
    (Frame.Slot.lin_X 0).mk' _ |>.continuous_of_finiteDimensional
  exact (txCLE 3).continuous.comp (continuous_fst.prodMk (x.comp continuous_snd))

lemma Stage.close_dummy (h : Stage B) {f : Hy (ℝ → Frame.Slot θ.a)}
    (hf : ∀ t : Hy ℝ, dist (f t) (B.frame t) ≺ 1) :
    B.τ.CloseTip (dummy B f) where
  setup := by
    have hs : (2 : ℝ) ≤ θ.S := by upar at h.valid.tower
    have hs' : 2 ≤ θ.S := by exact_mod_cast hs
    exact ⟨_, by omega, h.approx⟩
  period := .of_forall rfl
  damp := .of_forall rfl
  cut := .of_forall rfl
  rates := by
    change ‖B.τ.rates - B.τ.rates‖ ≺₀ 1
    simp only [sub_self, norm_zero]
    exact .zero
  frame t _ := by simpa only [dist_eq_norm] using! (hf t).little
  j1 t ht := by
    obtain ⟨s, _, nt⟩ := isCompact_Icc.exists_near ht
    have nb : Near (𝓝 (B.frame s)) (B.frame t) :=
      nt.map_nhds h.axle.frame_cd.continuous.continuousAt
    have nf : Near (𝓝 (B.frame s)) (f t) :=
      nb.trans_dist ((near_zero_iff.mpr (hf t)).congr (.of_forall (dist_comm ..)))
    have rb := (nt.prodMk nb).map_nhds h.read_j1.continuousAt
    have rf := (nt.prodMk nf).map_nhds h.read_j1.continuousAt
    exact (near_zero_iff.mp (by simpa only [sub_self, norm_zero] using! (rf.sub rb).norm)).little

lemma Stage.small [TipMakeAPI] (h : Stage B) {w : Wire θ ℝ (Frame.Slot θ.a)}
    (hw : Smooth B w) (e : w.read 0 = B.frame) :
    ∀ᶠ q in seen B, Small B (w.read q.s) := by
  refine seen_iff.mpr fun _ F ht p hp => ?_
  have close : B.τ.CloseTip (dummy B (w.read (F.s p))) :=
    h.close_dummy fun t => by
      rw [← e]
      exact hw.reg.lightly.close ht hp (.of_forall trivial)
  refine (close.safe h.live ?_ ?_).mono fun k => ⟨k.1.pos, k.2.2, k.1.small⟩
  · exact (ht.sees hw.echo hp).mono fun a =>
      ⟨h.live.periodic.s, h.live.periodic.u, fun t => Prod.ext (a.periodic t) rfl⟩
  · exact .of_forall ⟨h.live.reg.base.s, h.live.reg.base.u⟩

end

/-! ## Jet and tip wires -/

section
variable [NormedAddCommGroup R] [NormedSpace ℝ R] {w : Wire θ (V 4) R}

def Wire.dpd (w : Wire θ (V 4) R) (i : Fin 4) :=
  w.dx.clm (ContinuousLinearMap.apply ℝ R (Pi.single i 1))

def Wire.dlist (w : Wire θ (V 4) R) (l : List (Fin 4)) : Wire θ (V 4) R where
  read s := pds l (w.read s)
  linear := (l.foldr (fun i u => u.dpd i) w).linear
  ray q i y := pds l (w.ray q i y)

lemma Smooth.dlist (h : Smooth B w) (l) : Smooth B (w.dlist l) := by
  induction l with
  | nil => exact h
  | cons i l ih =>
    change Smooth _ ((w.dlist l).dpd i)
    exact ih.dx.clm _

lemma Smooth.d_dlist (h : Smooth B w) (l) :
    ∀ᶠ q in seen B, (w.dlist l).d q = fun j => pds l (w.d q j) := by
  induction l with
  | nil => exact .of_forall fun _ => rfl
  | cons i l ih =>
    filter_upwards [ih, (h.dlist l).reg.d_dx] with q ih e
    change (fun j x => (w.dlist l).dx.d q j x (Pi.single i 1)) = _
    rw [e, ih]
    rfl

def Wire.jar (w : Wire θ (V 4) R) (n : ℕ) : Wire θ (V 4) (Jar (Fin 4) n R) :=
  Wire.pi fun s => w.dlist s.val.toList

lemma Smooth.jar (h : Smooth B w) (n) : Smooth B (w.jar n) :=
  .pi fun _ => h.dlist _

lemma Smooth.d_jar (h : Smooth B w) (n) :
    ∀ᶠ q in seen B, (w.jar n).d q = fun j => Branching.jar n (w.d q j) :=
  (eventually_all.mpr fun s : Taylor.through (Fin 4) n => h.d_dlist s.val.toList).mono
    fun _ e => funext fun j => funext fun x => funext fun s => congrFun (congrFun (e s) j) x

def txTime : ℝ →L[ℝ] V 4 :=
  (txCLE 3).toContinuousLinearMap.comp (ContinuousLinearMap.inl ..)

def txSpace : V 3 →L[ℝ] V 4 :=
  (txCLE 3).toContinuousLinearMap.comp (ContinuousLinearMap.inr ..)

def tipX (a : ℕ) : Frame.Slot a →L[ℝ] V 3 :=
  LinearMap.toContinuousLinearMap ((Frame.Slot.lin_X 0).mk' _)

def tipMove (a : ℕ) : Frame.Slot a →L[ℝ] V 4 :=
  txSpace.comp (tipX a)

lemma tip_add {a : ℕ} (t : ℝ) (u : Frame.Slot a) :
    txTime t + tipMove a u = u.pt t := by
  change tx t 0 + tx 0 _ = _
  rw [← tx_add, add_zero, zero_add]
  rfl

def Wire.tip (w : Wire θ (V 4) R) (v : Wire θ ℝ (Frame.Slot θ.a)) :
    Wire θ ℝ R where
  read s t := w.read s ((v.read s t).pt t)
  linear := (w.drift txTime (v.clm (tipMove _))).linear
  ray q i y t := w.ray q i y ((v.ray q i y t).pt t)

lemma Wire.d_tip (w : Wire θ (V 4) R) (v : Wire θ ℝ (Frame.Slot θ.a)) (q : Probe θ) (i t) :
    (w.tip v).d q i t =
      w.d q i ((v.read q.s t).pt t) + fderiv ℝ (w.read q.s) ((v.read q.s t).pt t)
        ((v.d q i t).pt 0) := by
  rw [← tip_add t]
  rfl

lemma Smooth.tip (h : Smooth B w) {v : Wire θ ℝ (Frame.Slot θ.a)} (k : Smooth B v) :
    Smooth B (w.tip v) := by
  have e : w.tip v = w.drift txTime (v.clm (tipMove _)) :=
    Wire.ext (funext fun s => funext fun t => congrArg (w.read s) (tip_add t _).symm)
      (fun _ _ _ _ _ => rfl)
      (funext fun q => funext fun i => funext fun y => funext fun t =>
        congrArg (w.ray q i y) (tip_add t _).symm)
  rw [e]
  exact h.drift txTime (fun _ => rfl) rfl (k.clm _)

end

/-! ## Stem rigs

First we isolate what does not require any exact law. From a smooth rig
we can extract a blank lens; the data wires return to the primer at zero,
so this lens is close. This also gives stability of damping. With the
additional frame equations (a locked rig) we will invoke the cast
operator.
-/

open Branching.Cusp SmoothBranching.Cusp

structure Rig {θ : Turf} (_B : Board θ) where
  u : Wire θ (V 4) (Ten ℝ)
  f : Wire θ ℝ (Frame.Slot θ.a)

namespace Rig

variable (r : Rig B)

structure Ready : Prop where
  u : Smooth B r.u
  f : Smooth B r.f
  u0 : r.u.read 0 = (primer B).u.uncurry
  f0 : r.f.read 0 = B.frame

def seed (s : Slow θ) : Cusp.Input θ :=
  (B.τ.tip.r, B.τ.tip.s, Ground.curry (r.u.read s), fun t => (r.f.read s t, 0))

def pushL (z : ℂ) (s : Slow θ) : Duo (Slow θ) →ₗ[ℝ] Duo (Cusp.Input θ) where
  toFun v i := (0, 0, Ground.curry (r.u.linear z s v i), fun t => (r.f.linear z s v i t, 0))
  map_add' v w := by
    funext i
    simp only [map_add, Pi.add_apply]
    refine Prod.ext (add_zero _).symm (Prod.ext (add_zero _).symm (Prod.ext rfl ?_))
    exact funext fun t => Prod.ext rfl (add_zero _).symm
  map_smul' c v := by
    funext i
    simp only [map_smul, Pi.smul_apply, RingHom.id_apply]
    refine Prod.ext (smul_zero c).symm (Prod.ext (smul_zero c).symm (Prod.ext rfl ?_))
    exact funext fun t => Prod.ext rfl (smul_zero c).symm

def push (q : Probe θ) := r.pushL q.z q.s q.v

structure Aligned (q : Probe θ) : Prop where
  frame : (r.seed q.s).Framed univ
  var (i) : (r.seed q.s).DFramed (r.push q i) univ

structure Locked : Prop extends r.Ready where
  aligned : ∀ᶠ q in seen B, r.Aligned q

def aux : Wire θ (V 4) Aux :=
  (standing B.τ.tip.s.uncurry).prod r.u

def glass (n : ℕ) : Wire θ ℝ (Cusp.Lens θ n) :=
  (standing (fun _ => B.τ.tip.r)).prod
    ((r.f.prod (standing 0)).prod ((r.aux.jar n).tip r.f))

lemma seed_u (s) : (r.seed s).u.uncurry = r.u.read s :=
  Ground.uncurry_curry _

lemma push_u (q i) : (r.push q i).u.uncurry = r.u.d q i :=
  Ground.uncurry_curry _

lemma seed_g (s) : (r.seed s).g = r.aux.read s := by
  funext x
  rw [Cusp.Input.g, seed_u]; rfl

lemma push_g (q i) : (r.push q i).g = r.aux.d q i := by
  funext x
  rw [Cusp.Input.g, push_u]; rfl

lemma lens (s n) : (r.seed s).lens n = (r.glass n).read s := by
  funext t
  rw [Cusp.Input.lens, seed_g]; rfl

lemma blank (s) : Twist.blank (r.seed s) = (r.glass (focus θ)).read s :=
  r.lens _ _

variable {r} {q : Probe θ}

lemma Ready.seed_zero (a : r.Ready) :
    r.seed 0 = (primer B).setWave 0 := by
  rw [seed, a.u0, a.f0, Ground.curry_uncurry]; rfl

section
variable [Engine] [Tracks]

lemma Ready.aux (a : r.Ready) (h : Stage B) : Smooth B r.aux :=
  (smooth_standing B (ground_periodic.mpr h.live.periodic.s)
    (profile_jet h.setting_profile h.pos h.live.periodic.s)).prod a.u

lemma Ready.glass (a : r.Ready) (h : Stage B) (n) : Smooth B (r.glass n) :=
  (smooth_const B _).prod
    ((a.f.prod (smooth_const B 0)).prod (((a.aux h).jar n).tip a.f))

lemma Ready.dlens (a : r.Ready) (h : Stage B) (n) :
    ∀ᶠ q in seen B, ∀ i,
      (r.seed q.s).dlens (r.push q i) n = (r.glass n).d q i := by
  filter_upwards [(a.aux h).d_jar n, (a.aux h).reg.seen_cd] with q e c
  intro i; funext t
  rw [Cusp.Input.dlens, seed_g, push_g]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  change _ = ((r.aux.jar n).tip r.f).d q i t
  rw [Wire.d_tip, e, ← Jar.fd_jar (c.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))]
  rfl

omit [Engine] [Tracks] in
private lemma congr_blank {i j : Cusp.Input θ} (e : i.lens (focus θ) = j.lens (focus θ)) :
    Twist.blank i = Twist.blank j :=
  funext fun t => congrArg (fun x : Cusp.Lens θ (focus θ) => (x.1, (x.2.1.1, 0), x.2.2))
    (congrFun e t)

lemma Ready.near (a : r.Ready) (h : Stage B) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ q in seen B, Twist.Near δ (r.seed q.s) B.τ.tip := by
  have e : Twist.blank (r.seed 0) = Twist.blank B.τ.tip := by
    rw [a.seed_zero]
    exact congr_blank (i := primer B) h.stats.lens
  filter_upwards [(a.glass h (focus θ)).reg.near hd] with q d
  intro t
  rw [← e, blank, blank]
  exact d t

lemma Ready.seed_class (a : r.Ready) (h : Stage B) :
    ∀ᶠ q in seen B, ∀ k, (r.seed q.s).Class k univ := by
  filter_upwards [a.u.reg.seen_cd] with q c
  intro k
  refine ⟨class_univ.mpr (h.setting_profile.cd.of_le (WithTop.coe_le_coe.mpr le_top)), class_univ.mpr ?_⟩
  rw [seed_u]
  exact c.of_le (WithTop.coe_le_coe.mpr le_top)

lemma Ready.seed_periodic (a : r.Ready) (h : Stage B) :
    ∀ᶠ q in seen B, (r.seed q.s).Periodic B.P := by
  filter_upwards [a.u.echo, a.f.echo] with q u f
  refine ⟨h.live.periodic.s, ground_periodic.mp ?_, fun t => Prod.ext (f.periodic t) rfl⟩
  rw [seed_u]
  exact u.periodic

lemma Ready.safe (a : r.Ready) (h : Stage B) :
    ∃ K : Set (Ten ℝ), IsCompact K ∧ K ⊆ {u | Reduced.Good u} ∧
      ∀ᶠ q in seen B, ∀ x, r.u.read q.s x ∈ K := by
  obtain ⟨_, hk, hg, h0⟩ := h.primed.safe
  refine a.u.reg.safe hk Reduced.isOpen_good (fun _ hu => hg _ hu) ?_
  rw [a.u0]
  exact fun x => ev_const.mp h0 _ _

def frames (B : Board θ) : Set (Frame.Slot θ.a) :=
  {v | v.OK ∧ v.X '' Metric.closedBall 0 B.τ.cut ⊆ Metric.ball 0 0.12}

omit [Engine] [Tracks] in
lemma frames_open : IsOpen (frames B) := by
  refine isOpen_iff_mem_nhds.mpr fun v hv => ?_
  have hx : ∀ᶠ w in 𝓝 v, ∀ x ∈ Metric.closedBall 0 B.τ.cut, w.X x ∈ Metric.ball 0 0.12 := by
    apply (isCompact_closedBall ..).eventually_forall_of_forall_eventually
    intro x hx
    have hf : ContDiffAt ℝ 0 (fun p : Frame.Slot θ.a × V 3 => p.1.X p.2) (v, x) :=
      Frame.Slot.cd_X contDiffAt_fst contDiffAt_snd
    exact hf.continuousAt (Metric.isOpen_ball.mem_nhds (hv.2 ⟨x, hx, rfl⟩))
  exact (hv.1.eventually.and hx).mono fun _ h =>
    ⟨h.1, image_subset_iff.mpr fun _ hx => h.2 _ hx⟩

lemma Ready.frame_safe (a : r.Ready) (h : Stage B) :
    ∃ K, IsCompact K ∧ K ⊆ frames B ∧ ∀ᶠ q in seen B, ∀ t, r.f.read q.s t ∈ K := by
  have hk := periodic_compact h.axle.frame_cd.continuous h.axle.frame_per h.pos
  refine a.f.reg.safe hk frames_open ?_ ?_
  · rintro _ ⟨t, rfl⟩
    exact ⟨h.axle.frame_ok t, h.live.reg.small _ trivial⟩
  · rw [a.f0]
    exact fun _ => mem_range_self _

lemma Locked.prepared [LocatorAPI] [TwistAPI] (a : r.Locked) (h : Stage B) :
    ∀ᶠ q in seen B, (r.seed q.s).Prepared B.P := by
  obtain ⟨_, hd, damp⟩ := TwistAPI.damped h.valid h.prepared
  filter_upwards [a.near h hd, a.seed_class h, a.seed_periodic h,
    a.f.reg.seen_cd, a.aligned] with q n c p f l
  obtain ⟨fine, d⟩ := damp _ (c _) n
  exact ⟨⟨⟨fine, c _⟩, fun _ _ => f.contDiffAt.of_le (by decide), l.frame⟩, h.pos, p, d⟩

end

lemma Ready.push_class (a : r.Ready) :
    ∀ᶠ q in seen B, ∀ i k, (r.push q i).Class k univ := by
  filter_upwards [a.u.reg.seen_cd_d] with q u
  intro i k
  refine ⟨Ground.Class.zero, class_univ.mpr ?_⟩
  rw [push_u]
  exact (u i).of_le (WithTop.coe_le_coe.mpr le_top)

lemma twist_iff {P : ℝ} {z : ℂ} {v : Duo (Cusp.Input θ)} :
    Cusp.Input.Twist P z v.cx ↔ Turns z v (fun i => (v i).shift P) :=
  ⟨fun h => Turns.of_probe h, fun h w => h.probe w⟩

lemma Ready.twist (a : r.Ready) :
    ∀ᶠ q in seen B, Cusp.Input.Twist B.P q.z (r.push q).cx := by
  filter_upwards [a.u.echo, a.f.echo] with q u f
  rw [twist_iff]
  refine Turns.zero.prodMk (Turns.zero.prodMk (Turns.prodMk (Turns.pi fun t =>
    Turns.pi fun x => ?_) (Turns.pi fun t => (f.repeats t trivial).prodMk Turns.zero)))
  have v := u.repeats (tx t x) trivial
  change Turns _ _ (fun i => r.u.d q i (tx t x + tx B.P 0)) at v
  rw [time_shift] at v
  exact v

lemma Locked.dlamp (a : r.Locked) :
    ∀ᶠ q in seen B, ∀ i, (r.seed q.s).DLamp (r.push q i) univ := by
  filter_upwards [a.push_class, a.f.reg.seen_cd_d, a.aligned] with q c f e
  exact fun i => ⟨c i _, fun _ _ => (f i).contDiffAt.of_le (by decide), e.var i⟩

lemma class_probe {d : Duo (Cusp.Input θ)} {k : ℕ}
    (h : ∀ i, (d i).Class k univ) (w : ℂ) :
    (d.cx w).Class k univ := by
  rw [Duo.cx_apply, sub_eq_add_neg, ← neg_smul]
  exact ((h _).smul _).add ((h _).smul _)

lemma dlamp_probe [Engine] [LocatorAPI] {j : Cusp.Input θ} {d : Duo (Cusp.Input θ)}
    (hθ : θ.Valid) (hj : j.Base univ)
    (h : ∀ i, j.DLamp (d i) univ) (w : ℂ) :
    j.DLamp (d.cx w) univ := by
  have c := class_probe (fun i => (h i).reg) w
  refine ⟨c, fun t ht =>
    (((h _).fclass t ht).const_smul _).sub (((h _).fclass t ht).const_smul _),
    fun t ht => ?_⟩
  have x i : HasDerivAt (d i).frame (j.dfield (d i) t).frame t := by
    rw [LocatorAPI.dframe hθ hj (h i).reg ht]
    exact (h i).dframed t ht
  rw [← LocatorAPI.dframe hθ hj c ht, Duo.cx_apply, map_sub, map_smul, map_smul]
  exact ((x false).const_smul w.re).sub ((x true).const_smul w.im)

/-! ## Wave-slot casting

We use the cast and linearized cast of the cusp engine. For a
locked rig we prove that the wave slots solve the exact slot law
and have all the smooth wire properties.
-/

variable [Engine]

abbrev Waves (θ : Turf) := ℝ → WaveSlots θ

section
variable {j : Cusp.Input θ} {P : ℝ} {z : ℂ}
variable {d : Duo (Cusp.Input θ)} {v : Duo (Waves θ)}

def Pair (P : ℝ) (z : ℂ) (j : Cusp.Input θ) (d : Duo (Cusp.Input θ))
    (v : Duo (Waves θ)) : Prop :=
  Repeats z P univ v ∧ ∀ i, j.DLaw ((d i).setWave (v i)) univ

lemma law_probe (h : ∀ i, j.DLaw (d i) univ) (w : ℂ) : j.DLaw (d.cx w) univ := by
  rw [Duo.cx_apply, sub_eq_add_neg, ← neg_smul]
  exact ((h _).smul _).add ((h _).smul _)

lemma pair_iff :
    Pair P z j d v ↔ j.CCasts d.cx P z v.cx := by
  constructor
  · rintro ⟨h, l⟩
    exact ⟨fun w t => h.probe w t trivial, fun w => law_probe l w⟩
  · rintro ⟨h, l⟩
    refine ⟨.of_probe (fun w t _ => h w t), fun i => ?_⟩
    simpa only [Duo.cx_key] using l (Duo.key i)

def fill (P : ℝ) (z : ℂ) (j : Cusp.Input θ) :=
  Ha.chooseLin (Pair P z j)

lemma Pair.fill_spec (h : Pair P z j d v) :
    Pair P z j d (fill P z j d) := by
  refine Ha.chooseLin_spec (R := Pair P z j) ?_ ?_ ?_ _ _ h
  · exact ⟨.zero, fun _ => Cusp.Input.DLaw.zero⟩
  · exact fun _ _ _ _ f g => ⟨f.1.add g.1, fun i => (f.2 i).add (g.2 i)⟩
  · exact fun _ _ _ f => ⟨f.1.const_smul _, fun i => (f.2 i).smul _⟩

lemma fill_unique [LocatorAPI] [CastAPI] (hθ : θ.Valid)
    (hj : Twist.Base P j) (hv : ∀ i, j.DLamp (d i) univ)
    (ht : Cusp.Input.Twist P z d.cx)
    (hz : Real.exp (-j.margin * P) ≤ ‖z‖) :
    Pair P z j d v ↔ v = fill P z j d := by
  have u := CastAPI.ccast hθ hj.1 hj.2 hz (dlamp_probe hθ hj.1.toBase hv) ht
  constructor
  · intro h
    have e := u.unique (pair_iff.mp h) (pair_iff.mp h.fill_spec)
    exact funext fun i => by rw [← Duo.cx_key v, e, Duo.cx_key]
  · rintro rfl
    obtain ⟨w, hw⟩ := u.exists
    refine Pair.fill_spec (v := Duo.ofCx w) (pair_iff.mpr ?_)
    rwa [Duo.cx_ofCx]

end

variable (r)

def play (s : Slow θ) := (r.seed s).cast B.P

def wave : Wire θ ℝ (WaveSlots θ) :=
  direct (fun s => (r.play s).wave)
    (fun z s => (fill B.P z (r.play s)).comp (r.pushL z s))

def slots := r.f.prod r.wave

def dplay (q : Probe θ) (i : Bool) : Cusp.Input θ :=
  (r.push q i).setWave (r.wave.d q i)

/-- Exact casting and unique linearized casting. -/
structure Cast (q : Probe θ) : Prop where
  base : Twist.Base B.P (r.play q.s)
  iff (v) : Pair B.P q.z (r.play q.s) (r.push q) v ↔ v = r.wave.d q

variable {r}

lemma Cast.pair (c : r.Cast q) : Pair B.P q.z (r.play q.s) (r.push q) (r.wave.d q) :=
  (c.iff _).mpr rfl

lemma Cast.dlaw (c : r.Cast q) (i) :
    (r.play q.s).DLaw (r.dplay q i) univ :=
  c.pair.2 i

lemma Cast.echo (c : r.Cast q) : Echo B r.wave q :=
  ⟨fun t => congrArg Prod.snd (c.base.1.periodic.q t), c.pair.1⟩

variable [Tracks] [LocatorAPI] [TwistAPI] [CastAPI]

lemma Locked.cast (a : r.Locked) (h : Stage B) :
    ∀ᶠ q in seen B, r.Cast q := by
  filter_upwards [a.prepared h, a.dlamp, a.twist, h.seen_margin] with q p l t z
  have j : Twist.Base B.P (r.play q.s) := p.cast h.valid
  refine ⟨j, fun v => fill_unique h.valid j ?_ t z⟩
  exact fun i => ⟨(l i).reg, (l i).fclass, (l i).dframed⟩

lemma Locked.dvar (a : r.Locked) (h : Stage B) :
    ∀ᶠ q in seen B, Twist.Var B.P (r.play q.s) q.z (Duo.cx (r.dplay q)) := by
  filter_upwards [a.cast h, a.twist, a.push_class] with q c t k
  refine ⟨fun w => ?_, fun w => ⟨class_probe ?_ w, law_probe c.dlaw w⟩⟩
  · have e : ((r.wave.d q).cx w) ∘ (· + B.P) = (r.wave.d q).cx (w * q.z) :=
      funext fun x => c.pair.1.probe w x trivial
    exact congrArg₂ Cusp.Input.setWave (t w) e
  · exact fun i => ⟨(k i _).s, (k i _).u⟩

/-! ### Cast estimates

Transfer from blank inputs and blank tangent inputs.
-/

variable {S : Shape θ}

omit [CastAPI] in
private lemma Ready.transfer (a : r.Ready) (h : Stage B) (S : Shape θ) :
    ∀ᶠ F in sized B S, ∃ z₀ δ, Twist.Transfer B.P δ B.τ.tip z₀ ∧
      Ev (dist F.z z₀ < δ) ∧
      Ev (∀ p ∈ S.U, Twist.Near δ (r.seed (F.s p)) B.τ.tip) := by
  refine sized_iff.mpr fun F k => ?_
  obtain ⟨C, _, hc⟩ := k.hz.limited
  obtain ⟨z₀, n⟩ := exists_near_of_norm_le (x := F.z) (C := C) (by simpa using hc)
  have b : minimum B ≤ ‖z₀‖ := n.norm.closed isClosed_Ici k.hz.lower
  obtain ⟨δ, hd, tr⟩ :=
    TwistAPI.transfer h.valid h.prepared h.live.law (h.margin.trans b)
  have d : Ev (dist F.z z₀ < δ) := n.mem (Metric.ball_mem_nhds _ hd)
  have j := k.hi (sized_of_seen S (a.near h hd))
  refine ⟨⟨_, _, tr, d, j⟩, ?_⟩
  filter_upwards [d, j] with _ d j
  exact ⟨_, _, tr, .of_forall d, ev_const.mpr j⟩

omit [Engine] [Tracks] [LocatorAPI] [TwistAPI] [CastAPI] in
private lemma probes {w : ℂ} : w ∈ Twist.probes ↔ ∃ i, Duo.key i = w := by
  simp [Twist.probes, Duo.key, eq_comm]

lemma Locked.wave_reg (a : r.Locked) (h : Stage B) :
    Regular B r.wave := by
  intro S
  filter_upwards [
    (a.glass h (focus θ)).reg S,
    sized_input B S,
    sized_of_seen S (a.cast h),
    sized_of_seen S (a.dvar h),
    sized_of_seen S (a.dlens h (focus θ)),
    a.transfer h S
  ] with F g k c v e tr
  obtain ⟨z₀, δ, tr, n, like⟩ := tr
  let J : Hy (S.X → Cusp.Input θ) := fun p => r.play (F.s p)
  have path (p : Hy S.X) (hp : Ev (p ∈ S.U)) :
      Twist.Path B.P δ B.τ.tip p J := by
    refine ⟨?_, (like.and hp).mono (fun h => h.1 _ h.2), fun t => ?_⟩
    · filter_upwards [hp, c] with _ hp c
      exact (S.isOpen.eventually_mem hp).mono fun y hy => (c _ hy).base
    · change AllJetAt _ _ (fun a : S.X × ℝ => Twist.blank (r.seed (F.s a.1)) a.2) _
      simp only [Rig.blank]
      exact g.base p hp t
  refine ⟨fun p hp t => tr.base (path p hp) t, fun p hp t i => ?_⟩
  have dp : Twist.DPath B.P δ z₀ p J F.z
      (fun x => Duo.cx (r.dplay (F.probe x))) (fare B.P F.z) := by
    refine ⟨?_, n, fun s y hy => ?_, fun t w hw => ?_⟩
    · filter_upwards [hp, v] with _ hp v
      exact (S.isOpen.eventually_mem hp).mono v
    · refine (fare_comparable _ k.hz.unit_size ?_).1
      simp only [add_sub_cancel_left]
      exact Bound.trans (.of_le (hy.mono fun h => h.1) (hy.mono fun h => h.2)) (.const _)

    · obtain ⟨j, rfl⟩ := probes.mp hw
      simp only [Duo.cx_key]
      refine (g.var p hp t j).congr ?_
      filter_upwards [hp, e] with _ hp e
      exact (continuousAt_fst.eventually (S.isOpen.eventually_mem hp)).mono fun y hy =>
        congrFun (e _ hy j) y.2
  have b := tr.var (path p hp) dp t (Duo.key i) (probes.mpr ⟨_,rfl⟩)
  simp only [Duo.cx_key] at b
  exact b

end Rig

open Function

/-! ### Differentiating the cast equation -/

lemma swap [NormedAddCommGroup R] [NormedSpace ℝ R] {f : ℝ → ℝ → R} {d : ℝ → R}
    (c : ∀ t, ContDiffAt ℝ ∞ (uncurry f) (0,t))
    (k : ∀ t, HasDerivAt (fun y => f y t) (d t) 0)
    {t : ℝ} {v : R} (h : HasDerivAt (fun y => deriv (f y) t) v 0) :
    HasDerivAt d v t := by
  have e : delta f = d := funext fun t => (k t).deriv
  have hd : DifferentiableAt ℝ (delta f) t := by
    have eq : delta f = fun t => fderiv ℝ (uncurry f) (0,t) (1,0) :=
      funext fun t => delta_eq ((c t).differentiableAt (by simp))
    rw [eq]
    have hc : ContDiffAt ℝ ∞ (fderiv ℝ (uncurry f)) (0,t) :=
      (c t).fderiv_right (by simp)
    exact ((hc.differentiableAt (by simp)).comp t
      ((differentiableAt_const _).prodMk differentiableAt_id)).clm_apply (differentiableAt_const _)
  have hd' := hasDerivAt_delta ((cd_fderiv (c t) (m := ∞) (by simp)).differentiableAt (by simp))
  rw [delta_fderiv ((c t).of_le (by decide))] at hd'
  have hv : v = deriv (delta f) t := h.unique
    ((ContinuousLinearMap.apply ℝ R (1 : ℝ)).hasFDerivAt.comp_hasDerivAt 0 hd')
  rw [hv, ← e]
  exact hd.hasDerivAt

lemma Probe.step_zero (q : Probe θ) (i) : (q.step i).s 0 = q.s := by
  simp [Probe.step]

lemma Trace.step [NormedAddCommGroup R] [NormedSpace ℝ R]
    {w : Wire θ ℝ R} {q : Probe θ} (h : Trace w q) (ha : q.active = true) (i t) :
    HasDerivAt (fun y => w.read ((q.step i).s y) t) (w.d q i t) 0 := by
  simpa only [h.actual ha] using h.spec i t

lemma dlaw_path [Engine] [LocatorAPI] {j : ℝ → Cusp.Input θ} {j₀ v : Cusp.Input θ}
    (hθ : θ.Valid) (hj : j 0 = j₀) (fine : j₀.Fine univ)
    (cg : ContDiff ℝ (depth θ) v.g)
    (law : ∀ᶠ y in 𝓝 0, (j y).Law univ)
    (c : ∀ t, ContDiffAt ℝ ∞ (fun a : ℝ × ℝ => (j a.1).q a.2) (0,t))
    (k : ∀ t, HasDerivAt (fun y => (j y).lens (depth θ) t) (j₀.dlens v (depth θ) t) 0) :
    j₀.DLaw v univ := by
  subst j₀
  intro t ht
  refine swap (f := fun y => (j y).q) c (fun t => (k t).snd.fst) ?_
  rw [LocatorAPI.dfield cg.contDiffAt]
  have h := (LocatorAPI.smooth hθ (fine.lens ht)).differentiableAt (by simp)
  refine (h.hasFDerivAt.comp_hasDerivAt (f := fun y => (j y).lens (depth θ) t) 0 (k t)).congr_of_eventuallyEq ?_
  exact law.mono fun y l => (l _ ht).deriv.trans (LocatorAPI.field _ _)

namespace Rig

variable [Engine] [Tracks] [LocatorAPI] [TwistAPI] [CastAPI] {r : Rig B}

lemma Locked.active (a : r.Locked) (h : Stage B) :
    ∀ᶠ q in seen B, q.active = true → ∀ i t,
      HasDerivAt (fun y => r.wave.read ((q.step i).s y) t) (r.wave.d q i t) 0 := by
  filter_upwards [
    seen_active B,
    a.cast h,
    eventually_all.mpr (step_seen (a.cast h)),
    (a.wave_reg h).seen_cd_step,
    a.f.reg.seen_cd_step,
    (a.glass h (depth θ)).trace,
    a.dlens h (depth θ),
    (a.aux h).reg.seen_cd_d
  ] with q hz c ci w f g l u
  intro ha
  let dv i := delta (fun y => r.wave.read ((q.step i).s y))
  have d i t : HasDerivAt (fun y => r.wave.read ((q.step i).s y) t) (dv i t) 0 :=
    hasDerivAt_delta ((w ha i _ (Metric.mem_ball_self zero_lt_one) t).differentiableAt (by simp))
  have cn i : ∀ᶠ y in 𝓝 0, r.Cast ((q.step i).probe y) :=
    (Metric.eventually_nhds_iff_ball.mpr ⟨1, zero_lt_one, ci i ha⟩)
  suffices dv = r.wave.d q from this ▸ d
  refine (c.iff _).mp ⟨?_, fun i => ?_⟩
  · rw [hz ha, repeats_one]
    intro t _ i
    refine (d i (t+B.P)).unique ((d i t).congr_of_eventuallyEq ?_)
    exact (cn i).mono fun y k => k.echo.periodic t
  · refine dlaw_path (j := fun y => r.play ((q.step i).s y)) h.valid
      (by rw [q.step_zero]) c.base.1.toFine ?_ ((cn i).mono fun _ k => k.base.2) ?_ ?_
    · rw [Cusp.Input.g_setWave, push_g]
      exact (u i).of_le (WithTop.coe_le_coe.mpr le_top)
    · have hm := Metric.mem_ball_self (x := (0:ℝ)) zero_lt_one
      exact fun t => (f ha i _ hm t).prodMk (w ha i _ hm t)
    · intro t
      have bl : HasDerivAt (fun y => (r.seed ((q.step i).s y)).lens (depth θ) t)
          ((r.seed q.s).dlens (r.push q i) (depth θ) t) 0 := by
        simp only [Rig.lens, l]
        exact g.step ha i t
      exact bl.fst.prodMk ((bl.snd.fst.fst.prodMk (d i t)).prodMk bl.snd.snd)

lemma Locked.wave (a : r.Locked) (h : Stage B) : Smooth B r.wave :=
  ⟨a.wave_reg h, (a.wave_reg h).trace_direct rfl (a.active h),
    (a.cast h).mono fun _ c => c.echo⟩

lemma Locked.slots (a : r.Locked) (h : Stage B) : Smooth B r.slots :=
  a.f.prod (a.wave h)

lemma Locked.play_zero (a : r.Locked) (h : Stage B) :
    r.play 0 = primer B := by
  have p : (r.seed 0).Prepared B.P := seen_origin (a.prepared h)
  have w : (r.seed 0).Casts B.P (primer B).wave := by
    rw [a.seed_zero]
    exact ⟨fun t => congrArg Prod.snd (h.stats.periodic.q t), h.stats.motion.law⟩
  have e := (CastAPI.cast h.valid p).unique (p.casts h.valid) w
  rw [play, Input.cast, e, a.seed_zero]
  rfl

end Rig

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Decode
