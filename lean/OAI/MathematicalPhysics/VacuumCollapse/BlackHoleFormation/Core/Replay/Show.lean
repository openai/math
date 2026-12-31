module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.ReplayScreening
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Replay.Dailies
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.PropagateAPI

import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Replay.Recurrence
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.InteriorNorms
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormComp

/-!
# Screening

Each launch uses a high-quality take, with its own replay
loop. Here we turn this into the interior service:

* Around a seam of a take, on loop or not, the background provides
  a reference germ; if used for launch it backs the readiness scale
  of the encoder. The replay solution then gives exactness (even if
  the loop is just one cycle); continuity uses continuity of replay.
* High-quality takes support uniform low-order comparison of that
  solution to the base station.
* Echo: at a fixed take the `Tracks` synchronization transfers
  by decoder and readout estimates.
* Finally, use a whole sequence, with quality improving to get
  approximation; and use `SetUp.launch` to get launch readiness for
  exactly these starting frames.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Replay

set_option autoImplicit false
noncomputable section

section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open Filter Set SmoothBranching.PDE SmoothBranching.Interior SmoothBranching.EAlg SmoothBranching.EAlg.Reduced SmoothBranching.Interior.Camera
open SmoothBranching.Interior.Plant (Input)
open scoped ContDiff Topology Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

local notation "ord" => Merger.reserve Target.r

section One
variable (s : Plan) (t : Take) (l : Loop)

local notation "ε" => s.f.ε t.h
local notation "ok" => Segment.Small s.f.j ε
local notation "enc" => t.c.encoder (l.n 0)

/-- Protect the input ball even on bad requests. -/
private def feed (r : Request) : Input := by
  classical
  exact if ok (enc r) then enc r else ⟨0, 0⟩

local notation "path" => fun r => l.play (feed s t l r)

private def screen (r : Request) : Solution :=
  t.c.decoded l.n (path r) (t.c.backdrop l.n (path r))

local notation "run" => screen s t l

variable [Target] [BaseStation] [BiGauge] [BiSeries] [Scene] [Service]

/-- A take and its loop fit the launch index and reference. -/
private structure Show (n : ℕ) : Prop where
  al : Aligned s
  f : Fine s t
  tr : Tracks t.c s.f t.h l
  margin : Service.margin = t.c.o
  j0 : Scene.j0 = s.f.j
  power : Scene.h n ^ Scene.q = ε ^ (s.f.j + 30)
  germ : ∀ y, BiSeries.i n =ᶠ[𝓝 (tx 0 y)] t.seed (l.n 0)

namespace Show
variable {s t l} {n : ℕ} (a : Show s t l n)
include a

private lemma timing : t.c.Timing := a.tr.book.toTiming

private lemma pos : 0 < ε := pow_pos a.tr.tiny.1 _

private lemma small (r) : ok (feed s t l r) := by
  unfold feed
  split
  · assumption
  exact ⟨.zero, (energy_zero _).trans_le (div_nonneg (pow_nonneg a.pos.le _) (by norm_num)),
    (abs_zero).trans_le (pow_nonneg a.pos.le _)⟩

private lemma plays (r) : TakePath t.c s.f t.h l.n (feed s t l r) (path r) :=
  a.tr.path (a.small r)

private lemma warm (k) : t.c.Warm (l.n k) := a.tr.warm _

private lemma tube : Interior.tube = t.c.tube := by
  unfold Interior.tube; rw [a.margin]; rfl

/-! ## Exactness and continuity -/

private lemma feeds {r} (hr : Ready n r) :
    feed s t l r = enc r ∧ ∀ y ∈ inputDisk, 0 < r.d y 1 1 := by
  obtain ⟨g, b, m, p⟩ := a.f.encodes a.timing (a.warm 0) (a.tr.low _) (fun x hx =>
    (jnorm_mono (Nat.le_succ _)).trans (a.tr.main _ x hx)) a.j0 a.power
    (fun y _ => a.germ y) r hr
  refine ⟨ite_eq_left (show ok (enc r) from ⟨g, b.trans ?_, m⟩), p⟩
  rw [show (20:ℕ) = 11+9 from rfl, pow_add, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left ((pow_le_of_le_one a.pos.le
    (a.f.tiny.trans (by norm_num)) (by decide)).trans a.f.tiny) (pow_nonneg a.pos.le _)

private lemma exact [ReducedAPI] {r} (hr : Ready n r) : Exact r (run r) := by
  have p := a.plays r
  have lift := Camera.lift a.tr.book.toCabinet l.n _ (a.f.static a.al)
    p.seam a.warm p.solves p.update
  rw [p.lam, (a.feeds hr).1, encoder_lam] at lift
  exact lift.exact a.margin p.seam a.timing a.warm hr (a.feeds hr).2
    (p.data.trans (congrArg _ (a.feeds hr).1))

private lemma cont {ι : Type} (F : Filter ι) (r : ι → Request) (r₀ : Request)
    (good : Ready n r₀) (ev : ∀ᶠ i in F, Ready n (r i))
    (lam : Tendsto (fun i => (r i).lam) F (𝓝 r₀.lam))
    (d : ∀ x ∈ inputDisk, Tendsto (fun i => (r i).d x) F (𝓝 (r₀.d x)))
    (e : ∀ x ∈ inputDisk, Tendsto (fun i => (r i).e x) F (𝓝 (r₀.e x))) :
    (∀ x ∈ Interior.tube, TendsCAt ord F (fun i => (run (r i)).u) (run r₀).u x) ∧
    ∀ t', TendsCAt ord F (fun i => (run (r i)).c) (run r₀).c t' := by
  rw [a.tube]
  refine decode_cont a.timing a.warm (fun i => (a.plays (r i)).seam) (a.plays _).seam
    (a.tr.play_tends (fun i => a.small (r i)) (a.small r₀) ?_ ?_)
  · rw [(a.feeds good).1]
    exact (encoder_cont (a.feeds good).2 d e).congr'
      (ev.mono fun _ h => congrArg _ (a.feeds h).1.symm)
  · rw [(a.feeds good).1, encoder_lam]
    exact lam.congr' (ev.mono fun _ h => by dsimp only; rw [(a.feeds h).1, encoder_lam])

/-! ## Uniform approximation (through the reserve order) -/

private lemma drift (r) : ContDiff ℝ ∞ (run r).c ∧ ∀ t' < Service.margin, (run r).c t' = 0 :=
  ⟨drift_cd a.timing .., fun _ h => drift_zero a.timing _ _ (h.trans_eq a.margin)⟩

private lemma wave_jet (r i x) (hx : x ∈ slab t.c.J) :
    jnorm ord ((path r).w i) x ≤ t.h := by
  refine (jnorm_mono ?_).trans (((a.plays r).small i x hx).trans ?_)
  · have := a.tr.orders; omega
  · unfold Segment.Format.ε
    rw [← pow_mul]
    exact pow_le_of_le_one a.tr.tiny.1.le a.tr.tiny.2.le
      (mul_pos a.tr.positive (by decide)).ne'

private lemma wave (r i x) (hx : x ∈ slab t.c.J) : ‖(path r).w i x‖ ≤ 1 :=
  (norm_le_jnorm ..).trans ((a.wave_jet r i x hx).trans a.tr.tiny.2.le)

private lemma read (r i) : |t.c.b (l.n i) ((path r).w i)| ≤ t.h + t.h :=
  (b_bound a.timing (a.warm _) ((a.plays r).seam.reg i)
    (fun _ hx => (norm_le_jnorm ..).trans (a.wave_jet _ _ _ hx))).trans
      (add_le_add le_rfl ((a.tr.read _).trans_eq (Real.rpow_one _)))

omit a in
private lemma drift_error (hd : s.d.Timing) (m : ℕ) :
    ∃ C, ∀ t l n, Show s t l n → ∀ r u,
      jnorm m (deriv (screen s t l r).c) u ≤ C * t.h := by
  obtain ⟨C, p, h⟩ := drift_jet hd m
  refine ⟨C*2, fun t l n a r u => ?_⟩
  rcases lt_or_ge u t.c.o with lt | ge
  · have near : (screen s t l r).c =ᶠ[𝓝 u] 0 :=
      (gt_mem_nhds lt).mono fun _ h => drift_zero a.timing _ _ h
    rw [jnorm_congr near.deriv, deriv_zero, jnorm_zero_fun]
    exact mul_nonneg (by positivity) a.tr.tiny.1.le
  · let k := t.c.index (tx u 0)
    have here : t.c.Here k u := a.timing.here
      ((neg_neg_of_pos a.timing.pos).trans (a.timing.pos.trans_le ge))
    have b := h t.c a.f.console l.n (l.play (feed s t l r)) k _
      (a.timing.sub (interior_subset (a.timing.phase here)))
    rw [sub_add_cancel] at b
    rw [mul_assoc, two_mul]
    exact b.trans (mul_le_mul_of_nonneg_left (a.read r k) p.le)

private lemma picture (r) {x} {k} (here : t.c.Here k (x 0)) (hx : sp x ∈ disk) :
    (run r).u =ᶠ[𝓝 x]
      fun y => decode (t.c.still (l.n k) ((path r).w k) (y - t.c.zv k)) :=
  ((a.plays r).seam.germ a.timing here hx).mono fun _ h => congrArg decode h

local notation "B" => s.f.book.B

omit a in
private lemma error :
    ∃ C, ∀ t l n, Show s t l n → ∀ r x, x ∈ Interior.tube →
      ContDiffAt ℝ ∞ (screen s t l r).u x ∧
      jnorm ord ((screen s t l r).u - BaseStation.i) x ≤ C * t.h + t.η := by
  obtain ⟨C, pc, h⟩ := still_compare ord B
  let D := max 1 B
  refine ⟨C * D ^ ord, fun t l n a r x hx => ?_⟩
  rw [a.tube] at hx
  let k := t.c.index x
  have here : t.c.Here k (x 0) := a.timing.here hx.1
  refine ⟨decode_cd ((a.plays r).seam.stitched a.timing (a.warm _) here hx.2), ?_⟩
  have loc := slab_mono interior_subset (a.timing.loc here)
  have reg := a.timing.loc_region here (radius (disk_sub hx.2))
  let w := (l.play (feed s t l r)).w k
  let U := decode ∘ t.c.still (l.n k) w
  have shot : Console.Hit ord (x - t.c.zv k) (U - t.seed (l.n k)) (C * D ^ ord * t.h) := by
    have warm := a.warm k
    have regular := (a.plays r).seam.reg k
    have le : 1 ≤ D := le_max_left ..
    have p := (a.tr.low (l.n k)).plate reg
    have b := a.wave_jet r k _ loc
    constructor
    · exact ((decode_cd (warm.still regular reg)).sub (decode_cd (warm.plate reg))).of_le
        (WithTop.coe_le_coe.mpr le_top)
    · exact (h warm regular reg ((norm_le_jnorm ..).trans p) (a.wave r k _ loc)
        le (p.trans (le_max_right ..)) (b.trans (a.tr.tiny.2.le.trans le))).trans
          (mul_le_mul_of_nonneg_left b (mul_nonneg pc.le (pow_nonneg (zero_le_one.trans le) _)))
  have total := shot.add (a.f.hit a.al (l.n k) (reg.2.trans (by norm_num)))
  rw [sub_add_sub_cancel] at total
  have germ : (screen s t l r).u - BaseStation.i =ᶠ[𝓝 x]
      fun y => (U - BaseStation.i) (y + -t.c.zv k) := by
    filter_upwards [a.picture r here hx.2] with y e
    rw [← sub_eq_add_neg, Pi.sub_apply, Pi.sub_apply, e, (a.f.periodic a.al k).sub_eq]
    rfl
  rw [jnorm_congr germ, jnorm_comp_add_right, ← sub_eq_add_neg]
  exact total.2

/-! ## Late orders: no comparison needed -/

private lemma higher (r) :
    ∃ C, ∀ x ∈ Interior.tube, jnorm (⌈BaseStation.P⌉₊ + 100) (run r).u x ≤ C := by
  let m := ⌈BaseStation.P⌉₊ + 100
  have le : m ≤ s.f.j - 3 := by
    have e := a.tr.orders
    unfold m
    rw [a.f.period a.al]
    omega
  let D := ε⁻¹ + ε ^ 8
  obtain ⟨C, -, h⟩ := jnorm_comp_compact (k := m) (g := decode) (E := V 4)
    (isCompact_closedBall 0 D) (fun _ _ => smooth_decode) D
  rw [a.tube]
  refine ⟨C, fun x hx => ?_⟩
  let k := t.c.index x
  have here : t.c.Here k (x 0) := a.timing.here hx.1
  let f := t.c.still (l.n k) ((path r).w k)
  have germ : (run r).u =ᶠ[𝓝 x] fun y => (decode ∘ f) (y + -t.c.zv k) := by
    simp only [← sub_eq_add_neg]
    exact a.picture r here hx.2
  rw [jnorm_congr germ, jnorm_comp_add_right, ← sub_eq_add_neg]
  have loc := slab_mono interior_subset (a.timing.loc here)
  have reg := a.timing.loc_region here (radius (disk_sub hx.2))
  have finite : (m : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have plate := ((a.warm k).plate reg).of_le finite
  have perturb := ((a.plays r).seam.reg k).smooth.contDiffAt
    ((isOpen_slab isOpen_Ioo).mem_nhds reg.1) |>.of_le finite
  have jet : jnorm m f (x - t.c.zv k) ≤ D :=
    (jnorm_add plate perturb).trans (add_le_add
      ((jnorm_mono (by omega)).trans ((a.tr.main _).plate reg))
      ((jnorm_mono le).trans ((a.plays r).small _ _ loc)))
  exact h (plate.add perturb) (mem_closedBall_zero_iff.mpr ((norm_le_jnorm ..).trans jet)) jet

/-! ## Asymptotic synchronization -/

local notation "L" => l.length
local notation "P" => t.c.T

-- Convert the loop echo factor to exponential decay in chamber time.

private lemma decay {I E : Type} [SeminormedAddCommGroup E] {F : Filter I}
    {time : I → ℝ} {v : I → E} (pos : ∀ᶠ i in F, 0 ≤ time i)
    (C : ℝ) (h : ∀ᶠ i in F, ∀ k : ℕ, ∀ u ∈ Icc (0 : ℝ) P,
      time i = u + k * P → ‖v i‖ ≤ C * 2⁻¹ ^ (k / L)) :
    Decay F time v := by
  let k i := ⌊time i / P⌋₊
  have p : 0 < P := (mul_pos (by norm_num) a.timing.pos).trans a.timing.period
  have d : Decay F (fun i => ((k i / L : ℕ) : ℝ)) v := by
    refine Decay.mk (C := C) (Real.log_pos (by norm_num : (1:ℝ) < 2)) ?_
    filter_upwards [pos, h] with i pi hi
    rw [abs_of_nonneg (Nat.cast_nonneg _), mul_comm (-_), Real.exp_nat_mul,
      Real.exp_neg, Real.exp_log (by norm_num)]
    refine hi _ _ ⟨sub_nonneg.mpr ((le_div_iff₀ p).mp
      (Nat.floor_le (div_nonneg pi p.le))), ?_⟩ (sub_add_cancel ..).symm
    rw [sub_le_iff_le_add, add_comm, ← add_one_mul]
    exact (div_le_iff₀ p).mp (Nat.lt_floor_add_one _).le
  have pp := mul_pos (Nat.cast_pos.mpr a.tr.length) p
  refine d.retime (inv_pos.mpr pp) 1 (pos.mono fun i pi => ?_)
  rw [abs_of_nonneg pi, abs_of_nonneg (Nat.cast_nonneg _), inv_mul_le_iff₀ pp,
    mul_right_comm, ← div_le_iff₀ p]
  refine (Nat.lt_floor_add_one _).le.trans ?_
  exact_mod_cast (show k i + 1 ≤ _ from Nat.lt_mul_div_succ (k i) a.tr.length)

private lemma echo_c (r r') (m : ℕ) :
    Decay atTop id (fun v => deriv (run r).c v -
      deriv (run r').c (v + ((L*m : ℕ) : ℝ)*P)) := by
  obtain ⟨D, b⟩ := a.tr.echo (a.small r) (a.small r') m
  obtain ⟨C, h⟩ := (isCompact_Icc (a := 0) (b := P)).exists_bound_of_continuousOn
    ((t.c.roll.smooth_rise.continuous_deriv (by simp)).continuousOn)
  refine a.decay (eventually_ge_atTop 0) (C*D) (.of_forall ?_)
  rintro v k u hu rfl
  change ‖deriv (t.c.drift l.n (path r)) _ - deriv (t.c.drift l.n (path r')) _‖ ≤ _
  have hi := a.timing.sub (interior_subset (a.timing.within hu.1 hu.2))
  rw [add_assoc, ← add_mul, ← Nat.cast_add, deriv_cycle a.timing _ _ _ hi,
    deriv_cycle a.timing _ _ _ hi, a.tr.repeat_n, ← mul_sub, norm_mul, mul_assoc]
  refine mul_le_mul (h u hu) ?_ (norm_nonneg _) ((norm_nonneg _).trans (h u hu))
  exact b_sub a.timing (a.warm _) ((a.plays _).seam.reg _) ((a.plays _).seam.reg _)
    (fun _ hx => b k _ (slab_mono interior_subset (a.timing.port_inner hx)))

private lemma echo_u (r r') (m : ℕ) :
    Decay chamberTail (fun x => x 0)
      (fun x => (run r).u x - (run r').u (x + t.c.zv (L*m))) := by
  obtain ⟨D, b⟩ := a.tr.echo (a.small r) (a.small r') m
  have cd : ContDiff ℝ 1 decode := contDiff_iff_contDiffAt.mpr fun _ => smooth_decode
  obtain ⟨K, h⟩ := cd.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_closedBall ..)
    (isCompact_closedBall 0 (B+1))
  have pos : ∀ᶠ x in chamberTail, 0 ≤ x 0 :=
    (tendsto_comap.mono_left inf_le_left).eventually (eventually_ge_atTop 0)
  have disk_ : ∀ᶠ x in chamberTail, sp x ∈ disk :=
    mem_inf_of_right (mem_principal_self _)
  refine a.decay pos (K*D) (disk_.mono fun x hx k u hu eq => ?_)
  have here : t.c.Here k (x 0) := eq.symm ▸ a.timing.here_add k hu
  have also : t.c.Here (k+L*m) ((x + t.c.zv (L*m)) 0) := by
    rw [Pi.add_apply, Console.zv_time, eq, add_assoc, ← add_mul, ← Nat.cast_add]
    exact a.timing.here_add _ hu
  rw [(a.picture r here hx).self_of_nhds,
    (a.picture r' also (by rwa [sp_add, Console.sp_zv, add_zero])).self_of_nhds,
    Console.zv_add, a.tr.repeat_n]
  dsimp only
  rw [add_sub_add_right_eq_sub, mul_assoc]
  have loc := slab_mono interior_subset (a.timing.loc here)
  have mem (r i) : t.c.still (l.n k) ((path r).w i) (x - t.c.zv k) ∈
      Metric.closedBall 0 (B+1) := by
    have p := (a.tr.low (l.n k)).plate (a.timing.loc_region here (radius (disk_sub hx)))
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_add_le ..).trans
      (add_le_add ((norm_le_jnorm ..).trans p) (a.wave r i _ loc))
  refine (h.norm_sub_le (mem _ _) (mem _ _)).trans (mul_le_mul_of_nonneg_left ?_ K.2)
  simpa only [still, Pi.add_apply, add_sub_add_left_eq_sub] using b k _ loc

end Show
end One

/-! ## The service -/

private theorem packageReplay [Target] [BaseStation] [BiGauge] [FinitePropagation] [ReducedAPI]
    (h : Available) : HasReplay := by
  obtain ⟨s, t, p⟩ := h
  choose l tr using fun n => replay (p.takes n).on
  let sc := s.scene t
  obtain ⟨series, ready, germ⟩ := p.launch fun n => (l n).n 0
  let svc : Service := ⟨s.d.o, 1, fun n => screen s (t n) (l n)⟩
  let phrase : Refrain := ⟨fun n => (l n).length, fun n => (tr n).length⟩
  have a (n) : Show s (t n) (l n) n :=
    ⟨p.toAligned, p.takes n, tr n, congrArg Console.o (p.takes n).console.symm,
      rfl, pow_mul .., germ n⟩
  refine ⟨series, sc, svc, phrase, ?_, ⟨.of_forall fun n => (a n).cont⟩, ready⟩
  refine ⟨p.timing.pos, ?_, p.budget, fun x hx =>
    p.cd _ ((radius (disk_sub hx)).trans (by norm_num)),
    fun n _ h => (a n).exact h, fun n => (a n).drift, ?_, ?_, ?_, ?_⟩
  · exact (le_mul_of_one_le_left p.timing.pos.le (by norm_num)).trans_lt
      (p.timing.period.trans_eq p.period.symm)
  · intro ε hε
    obtain ⟨C, h⟩ := Show.drift_error p.timing ord
    have ht := p.h_tends.const_mul C
    rw [mul_zero] at ht
    exact (ht.eventually (ge_mem_nhds hε)).mono fun n hn r x => (h _ _ _ (a n) r x).trans hn
  · intro ε hε
    obtain ⟨C, h⟩ := Show.error (s := s)
    have ht := (p.h_tends.const_mul C).add p.tends
    rw [mul_zero, add_zero] at ht
    exact (ht.eventually (ge_mem_nhds hε)).mono fun n hn r x hx =>
      (h _ _ _ (a n) r x hx).imp_right fun b => b.trans hn
  · intro _ n r r' T hT
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, T = (((l n).length*m : ℕ) : ℝ) * (t n).c.T := by
      rcases hT with rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨Stride.reps, by
          rw [← (a n).f.period (a n).al, Nat.cast_mul, mul_assoc]; rfl⟩
    exact ⟨(a n).echo_u _ _ _, (a n).echo_c _ _ _⟩
  · intro n r
    obtain ⟨D, b⟩ := (a n).higher r
    obtain ⟨C, h⟩ := Show.drift_error p.timing (⌈BaseStation.P⌉₊ + 100)
    exact ⟨max D (C * (t n).h), fun x hx => le_max_of_le_left (b x hx),
      fun x => le_max_of_le_right (h _ _ _ (a n) r x)⟩

public theorem screening [Target] [Anchor] [Dailies] [FinitePropagation] [ReducedAPI] :
    Screening :=
  ⟨Dailies.ev.mono fun h => @packageReplay _ Anchor.base Anchor.gauge _ _ h⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Assembly.Core] attribute [instance] BlackHoleFormation.Core.Replay.screening

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Replay
