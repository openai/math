module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.MatchSpec
public import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.StraightSpec
public import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Backstage
import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Heard
import OAI.MathematicalPhysics.NewtonianGravity.NC.LateArith
import OAI.MathematicalPhysics.NewtonianGravity.NC.List
import OAI.MathematicalPhysics.NewtonianGravity.NC.Field
import OAI.MathematicalPhysics.NewtonianGravity.NC.Product

-- Access the forecast choices here; the clients of these interfaces
-- needn't see them (or their dependencies).
import all OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Query
import all OAI.MathematicalPhysics.NewtonianGravity.One.Screen
import all OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Backstage

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Problem
open Filter
open Three (Knobs hierarchy)

variable {P : Problem}

/-! ## Choice of constants, run property -/

def tunes (P : Problem) (k : Knobs) : Filter (Song P.r) :=
  Predict.songs (P.theme k) (P.atlas k).J

theorem tendsto_song (P : Problem) :
    ∀ᶠ o in P.outer, Tendsto Run.song o.fiber (P.tunes o.k) := by
  filter_upwards [P.outer_prefix (fun k => (P.atlas k).J)] with o pre
  refine via fun F hf => (o.eventually_fiber).mpr ?_
  filter_upwards [(Predict.eventually_songs ..).mp hf, pre] with c hc pre
  rintro x ⟨rfl, rfl, valid⟩
  exact hc _ ⟨rfl, pre _ valid.good _, rfl⟩

/-- Atlas mounted; the designated predictor works for it. -/
structure Ready (P : Problem) (k : Knobs) : Prop where
  atlas : (P.atlas k).Valid (P.rig k)
  margin : 0 < P.tipMargin k
  playable : (P.atlas k).Playable (P.rig k) (P.tipMargin k)
  plays : ∀ᶠ w in P.tunes k, (P.atlas k).Plays (P.rig k) w (P.tipMargin k)
  forecast : (P.predictor k).Valid (P.model k) P.m (P.theme k) (P.atlas k).J k

theorem ready (pred : Predict.Spec) (m : P.Matched) :
    ∀ᶠ k in hierarchy, P.Ready k := by
  filter_upwards [m, (Three.tendsto_knob_hi 1000).eventually (eventually_ge_atTop 100)] with k m h
  have v : (P.atlas k).Valid (P.rig k) := m _
  obtain ⟨pos, hc, hw⟩ := select_spec v.plays
  refine ⟨v, pos, hc, hw, ?_⟩
  rw [predictor_def]
  refine select_spec (pred _ _ _ _ _ P.m_pos P.m_total (P.l_pos _) ?_ v.model)
  rw [one_div, Knobs.A, Knobs.lo_eq_inv]
  exact inv_anti₀ (by norm_num) h

/-- On a good run we can apply both atlas and forecast. -/
structure Plays (x : P.Run) : Prop where
  margin : 0 < P.tipMargin x.k
  atlas : (P.atlas x.k).Plays (P.rig x.k) x.song (P.tipMargin x.k)
  forecast : x.forecast.Good (P.model x.k) x.song P.m x.k x.prog
  close (ζ i) : ‖x.wide ζ i - (P.model x.k).target x.song i‖ ≤ P.tipMargin x.k

theorem plays (r : ∀ᶠ k in hierarchy, P.Ready k) :
    ∀ᶠ x in P.run, Plays x := by
  rw [eventually_run]
  filter_upwards [P.outer_k.eventually r, P.tendsto_song] with o hr ts
  filter_upwards [o.fiber_o, o.fiber_valid, ts.eventually hr.plays,
    ts.eventually hr.forecast.good, ts.eventually (hr.forecast.close _ hr.margin)]
    with x ho hx ps fg fc
  subst o
  exact ⟨hr.margin, ps, fg _ hx.prog, fun ζ i => fc _ hx.prog ζ i⟩

theorem Plays.matched {x : P.Run} (p : Plays x) (ζ : ℝ) :
    (P.atlas x.k).Matched (P.rig x.k) x.song (P.tipMargin x.k)
      (x.wide ζ) x.forecast.pose (x.tips ζ) :=
  p.atlas.matched _ _ _ (p.close ζ) (p.forecast.tracks ζ)

theorem posed (r : ∀ᶠ k in hierarchy, P.Ready k) : P.Posed where
  frame := r.mono fun _ h => h.atlas.frame
  range := (plays r).mono fun _ h => (norm_snd_le _).trans h.forecast.box

/-! ## Matching guarantees read on actual queries -/

namespace Query
variable (q : P.Query) (ζ : ℝ) (s : Side)

theorem match_wish :
    (P.atlas q.k).wish (P.rig q.k) q.song q.x.forecast.pose q.i s =
      Speed.wish P.D P.t P.m q.site (q.y, q.vel s) := by
  let e := edgeAt q.i s
  let l := q.x.layout
  change Speed.wish _ _ _ (l.site (e.enc s))
    (l.y (e.enc s), l.vel P.sep (q.song.step e) e s) = _
  rw [show e.enc s = q.i from enc_edgeAt .., q.vel_eq]
  rfl

theorem match_ray :
    ((P.atlas q.k).scene (P.rig q.k) q.song).ray ((P.rig q.k).m, q.x.forecast.pose.2)
      (edgeAt q.i s) s = Train.ray q.site (s.time 1) (q.vel s) := by
  let e := edgeAt q.i s
  let l := q.x.layout
  change Train.ray (l.site (e.enc s)) (s.time 1) (l.vel P.sep (q.song.step e) e s) = _
  rw [show e.enc s = q.i from enc_edgeAt .., q.vel_eq]
  rfl

theorem match_ratio :
    (P.atlas q.k).ratio (P.rig q.k) q.song q.x.forecast.pose q.i s = q.ratio s := by
  rw [Match.Atlas.ratio, match_wish, ratio, q.spin_eq]
  rfl

theorem match_rays :
    (P.atlas q.k).rays (P.rig q.k) q.song q.x.forecast.pose (q.x.tips ζ) q.i s =
      q.rays (q.panel ζ) s := by
  rw [Match.Atlas.rays, match_ratio]
  rfl

end Query

theorem Plays.perform {q : P.Query} (p : Plays q.x) (ζ : ℝ) :
    q.Performs (q.panel ζ) := by
  have matchData := p.matched ζ
  have header : (q.panel ζ).setting.head =
      (P.model q.k).header q.song q.i q.x.prog q.x.seed := p.forecast.header q.i ζ
  have cert (s) : Match.Certified (Train.split q.site) (P.farRule q.k) s
      q.inst.toTerminalSite (q.access s) :=
    p.atlas.certified q.i s
  refine {
    margin := p.margin
    tag := by rw [header]; rfl
    prog := by rw [header]; rfl
    config := ⟨⟨p.forecast.fits q.i ζ, p.forecast.mass q.i ζ⟩, by rw [header]; rfl⟩
    cert := cert
    axis := fun s => ?_
    yaw := p.forecast.yaw q.i ζ
    bound := matchData.bound q.i
    column := matchData.column q.i
    size := fun s => by rw [← q.match_ratio]; exact matchData.size q.i s
    hit := fun s => ?_
    pole := matchData.pole q.i
  }
  · rw [header, (cert s).out]
    cases s <;> exact p.atlas.axis q.i _
  · have h := matchData.hit q.i s
    rw [q.match_ratio, q.match_wish, q.match_ray] at h
    exact h

theorem Plays.shape {q : P.Query} (p : Plays q.x) (ζ : ℝ) :
    (q.rays (q.panel ζ) .future).2 = (q.next.rays (q.next.panel ζ) .past).2 := by
  rw [← q.match_rays, ← q.next.match_rays]
  exact (p.matched ζ).shape q.i

/-! ## Neighborhood -/

theorem neighbor (i : ℤ) (s s' : Side) : (i - (edgeAt i s).enc s').natAbs ≤ 8 := by
  cases s <;> cases s' <;>
    simp only [edgeAt_future, edgeAt_past, Edge.enc_future, Edge.enc_past, src_edge, dst_edge] <;>
    omega

/-! ## Identifying the access -/

open NC Set

theorem freeze (s) {p q : P.Query} (he : p.k = q.k)
    (hi : p.index s = q.index s) : p.access s = q.access s := by
  rw [Query.index, Query.index] at hi
  rw [Query.access, Query.access, Match.Atlas.access, Match.Atlas.access,
    Encode.inj hi, he]

theorem finite_index (k s) :
    Set.Finite ((fun q : P.Query => q.index s) '' {q | q.k = k}) := by
  have h : Set.Finite (univ ×ˢ Iio (P.theme k).K ×ˢ univ ×ˢ
      Iic ((P.atlas k).J * (P.theme k).K) : Set (Match.Key P.r)) :=
    finite_univ.prod ((finite_Iio _).prod (finite_univ.prod (finite_Iic _)))
  apply (h.image code).subset
  rintro _ ⟨q, (rfl : q.k = k), rfl⟩
  have hk : 0 < q.song.K := Nat.mul_pos (by decide) P.period_pos
  exact ⟨q.song.key _ _, ⟨trivial, Nat.mod_lt _ hk, trivial, mem_Iic.mpr (min_le_right ..)⟩, rfl⟩

variable {α : Type} {S : Late P.Outer α} {q : α → P.Query}

theorem Heard.free_index (s : Side) (h : Heard S q) :
    Free S (fun a => (q a).index s) := by
  intro r hr
  have small : ∀ᶠ a in S.l, (q a).h ≤ 2 * S.n a :=
    h.size.mono fun a sz => (q a).h_le_n.trans sz.1
  filter_upwards [h.known h.free_h ⟨fun _ => 2, S.eventually_l.mp small⟩ r hr,
    h.idx r hr, h.fiber_theme, h.fiber_k] with o known i ht hk
  have hJ := (Runs.const (C := S.ctx o) (m := .rate (r * S.rate o)) (P.atlas o.k).J).congr
    (hk.mono fun _ h => (congrArg (fun k => (P.atlas k).J) h).symm)
  exact known.key ht hJ (i.edgeAt (.const s))
    (Eventually.of_forall fun a =>
      (Nat.div_le_self ..).trans ((edgeAt_i_le ..).trans (q a).i_le_h))

theorem Heard.free_flip (rd : ∀ᶠ k in hierarchy, P.Ready k) (h : Heard S q) :
    Free S (fun a => (q a).flip) := by
  intro r hr
  filter_upwards [h.idx r hr, h.fiber_k,
    (P.outer_k.eventually rd).filter_mono h.outer] with o i hk rd
  have e (n : ℤ) :
      (P.atlas o.k).flip n = decide ((P.theme o.k).P ≤ n.natAbs % (P.theme o.k).K) :=
    rd.atlas.flips _
  have ht : Runs (.rate (r * S.rate o)) (S.ctx o)
      (fun a => (P.atlas o.k).flip (q a).i) := by
    simp only [e]
    nc
  exact ht.congr (hk.mono fun _ h => by rw [Query.flip, h])

/-! ## Computing at one design

By the time we ask for the pose, the operand includes the seed; by the
time we ask for a panel, we can estimate the dither, and there is a guard.
Heard information gives the long prefix in the calls below. We generate
the pose and settings by predictor recovery. To compute paired tips:

1. With supplied measurements and discrete operands, we can play
   the atlas in NC (on approximate masses!). This includes computing
   neighbors' placement data used for evaluating a tip.
2. Lipschitz control absorbs the mass errors.
3. Compose with the actual measurement and operand computations.
-/

/-- We only need to recover the score through a fixed multiple of the
size (depending on the design). -/
def buffer (P : Problem) (k : Knobs) :=
  select fun B => (P.predictor k).Access P.m (P.theme k) (P.atlas k).J B

-- Enlarge to cover the factor-two variation between context and
-- encounter sizes; have room to access neighbors too.
def depthFactor (P : Problem) (k : Knobs) := P.buffer k * 2 + 4

def depth (n : α → ℕ) (q : α → P.Query) (a : α) :=
  P.depthFactor (q a).k * n a

/-- The asymptotic conditions at a fixed design. -/
structure Spot (k : Knobs) (C : Ctx α) (q : α → P.Query) : Prop where
  ready : P.Ready k
  big : Tendsto C.n C.l atTop
  knobs : ∀ᶠ a in C.l, (q a).k = k
  plays : ∀ᶠ a in C.l, Plays (q a).x
  size : ∀ᶠ a in C.l, (q a).n ≤ 2 * C.n a
  prog : ∀ᶠ a in C.l, (q a).x.prog ≤ (q a).x.c
  tunes : Tendsto (fun a => (q a).song) C.l (P.tunes k)

variable {k : Knobs} {C : Ctx α} {m : NC.Mode} {ζ : α → ℝ}

theorem Spot.theme (s : Spot k C q) :
    ∀ᶠ a in C.l, (q a).song.toTheme = P.theme k :=
  s.knobs.mono fun _ h => h ▸ rfl

theorem runs_depth (h : ∀ᶠ a in C.l, (q a).k = k) :
    Runs .nc C (depth C.n q) :=
  ((Runs.const (P.depthFactor k)).mul Runs.n).congr
    (h.mono fun _ e => by rw [depth, e])

theorem Spot.depth_budget (s : Spot k C q) :
    ∀ᶠ a in C.l, P.buffer k * (q a).n ≤ depth C.n q a := by
  filter_upwards [s.size, s.knobs] with a h hk
  rw [depth, hk]
  calc
    _ ≤ P.buffer k * (2 * C.n a) := Nat.mul_le_mul_left _ h
    _ = _ := (mul_assoc ..).symm
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)

theorem Spot.room (s : Spot k C q) :
    ∀ᶠ a in C.l, (q a).i.natAbs + 8 ≤ depth C.n q a := by
  filter_upwards [s.size, s.big.eventually (eventually_ge_atTop 4)] with a h hn
  have factor : 4 ≤ P.depthFactor (q a).k := Nat.le_add_left _ _
  refine le_trans ?_ (Nat.mul_le_mul_right (C.n a) factor)
  have := (q a).i_le_h.trans ((q a).h_le_n.trans h)
  omega

/-- Basic operands in a computation context. -/
structure Ear (m : NC.Mode) (C : Ctx α) (q : α → P.Query) : Prop where
  score : Song.Known m C (fun a => (q a).song) (depth C.n q)
  idx : Runs m C fun a => (q a).i
  prog : Runs m C fun a => (q a).x.prog
  seed : Runs m C fun a => (q a).x.seed

/-- Guard just at the focus. -/
def Guard (q : P.Query) (z : ℝ) : Prop :=
  |z| ≤ 10 ∧ Predict.Clear q.cuts z q.L⁻¹

def Reads (m : NC.Mode) (C : Ctx α) (q : α → P.Query) : Prop :=
  Predict.Predictor.Readable m C (fun a => (q a).x.forecast)
    (fun a => (q a).song) (fun a => (q a).i)

/-- Recover pose data and stamps, requiring even just a fixed power
accuracy for the mass measurements. -/
theorem Spot.reads (s : Spot k C q) (h : Ear m C q)
    (mass : Approx m C Predict.microscope (fun _ => P.m)) : Reads m C q := by
  have r : (P.predictor k).Recover _ _ _ (P.buffer k) :=
    (select_spec s.ready.forecast.access).recover
  have score := h.score.mono
    ((Runs.const (P.buffer k)).mul (h.score.n s.theme h.idx)) s.depth_budget
  let F (a : α) := P.predictor k (q a).song (q a).x.prog
  have fc : ∀ᶠ a in C.l, F a = (q a).x.forecast :=
    s.knobs.mono fun _ h => by subst k; rfl
  have r := r s.tunes (s.prog.and s.size) score h.idx h.prog
    (h.seed.congr (fc.mono fun _ e => (congrArg Predict.Cast.seed e).symm)) mass
  refine ⟨r.pose.congr (fc.mono fun _ e => congrArg _ e), ?_⟩
  intro j z hj hz guard
  refine (r.stamp hj hz ?_).congr (fc.mono fun a e => congrArg (·.stamp (j a) (z a)) e)
  filter_upwards [fc, guard] with a e g
  change _ ∧ _ ∧ Predict.Clear ((F a).cuts _) _ _
  rw [e]
  exact g

theorem runs_unpose {w : α → RWord} (hw : Runs m C w) :
    RunsR m C (fun a => Predict.unpose (w a)) := by
  have u := RunsR.unword (X := Predict.Duo) hw
  exact ((u.fst.min .one).max (.neg .one)).pair
    ((u.snd.min .one).max (.neg .one))

theorem Reads.runPose (h : Reads m C q) :
    RunsR m C (fun a => (q a).x.forecast.pose) :=
  runs_unpose h.pose

theorem Reads.runStamp (h : Reads m C q)
    (hz : Approx m C Predict.microscope ζ)
    (g : ∀ᶠ a in C.l, Guard (q a) (ζ a))
    {j : α → ℤ} (hj : Runs m C j)
    (d : ∀ᶠ a in C.l, ((q a).i - j a).natAbs ≤ 8) :
    Runs m C fun a => (q a).x.forecast.stamp (j a) (ζ a) :=
  h.stamp hj hz (d.and g)

/-- Placement at a neighboring encounter. -/
theorem Spot.runWide (s : Spot k C q) (h : Ear .nc C q)
    (r : Reads .nc C q)
    (hz : Approx .nc C Predict.microscope ζ)
    (g : ∀ᶠ a in C.l, Guard (q a) (ζ a))
    {j : α → ℤ} (hj : Runs .nc C j)
    (d : ∀ᶠ a in C.l, ((q a).i - j a).natAbs ≤ 8) :
    RunsR .nc C fun a => (q a).x.wide (ζ a) (j a) := by
  have range : ∀ᶠ a in C.l, (j a).natAbs ≤ depth C.n q a :=
    (s.room.and d).mono fun _ ⟨hr, hd⟩ => by omega
  have index := h.score.n s.theme hj
  have poly : C.Poly (fun a => (q a).song.n (j a)) := by
    have pc := h.score.poly_c.add (h.score.poly_depth.mono range)
    refine ((IsPoly.const (P.l k)).mul pc).mono ?_
    exact s.knobs.mono fun _ he => by subst k; exact le_rfl
  obtain ⟨_, _, play, _⟩ := s.ready.atlas.model.solver
  have site := ((play s.tunes h.score).command hj range).fst
  let placement a v := ((P.model k).rule v).full ((q a).song.n (j a))
    ((q a).x.forecast.setting (j a) (ζ a))
  have works v : RunsR .nc C fun a => placement a v := RunsR.pi fun b =>
    (s.ready.atlas.model.place v).runs_full poly index
      (r.runStamp hz g hj d).fst (.const b)
  refine (RunsR.switch (x := placement) works site).congr ?_
  exact s.knobs.mono fun _ he => by subst k; rfl

namespace Query
variable (b : P.Query) (z : ℝ) (side : Side) (μ : Mass P.D.Body)

/-- Local inputs, with possibly perturbed masses. -/
def tipArg : Predict.Local P.D :=
  let e := edgeAt b.i side
  Predict.arg e μ (b.x.wide z) b.x.forecast.pose (b.x.forecast.far z e)

def tipRead :=
  (P.atlas b.k).read b.song (edgeAt b.i side) (b.tipArg z side μ) side

theorem admissible (h : Plays b.x) (he : dist P.m μ ≤ P.tipMargin b.k) :
    (P.model b.k).Admits b.song P.m (P.tipMargin b.k) (edgeAt b.i side)
      (b.tipArg z side μ) :=
  ⟨(dist_comm ..).trans_le he, h.forecast.box, h.close .., h.close ..⟩

theorem dist_tipArg : dist (b.tipArg z side μ) (b.tipArg z side P.m) = dist P.m μ := by
  rw [tipArg, tipArg, Predict.arg, Predict.arg, Prod.dist_eq]
  simp [Prod.dist_eq, dist_comm μ P.m]

theorem read_error (h : Plays b.x) (he : dist P.m μ ≤ P.tipMargin b.k) :
    dist (b.tipRead z side μ) ((b.panel z).tip side) ≤ b.L * dist P.m μ := by
  let e := edgeAt b.i side
  let read := (P.atlas b.k).read b.song e
  have eq : (b.panel z).tip side = read (b.tipArg z side P.m) side := rfl
  rw [eq]
  refine (dist_le_pi_dist (read _) _ _).trans ?_
  have lip := h.atlas.lip _ _ _ (b.admissible z side μ h he)
    (b.admissible z side P.m h (by rw [dist_self]; exact h.margin.le))
  rw [← dist_eq_norm, ← dist_eq_norm, b.dist_tipArg] at lip
  refine lip.trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
  have hA : 0.005 * b.k.A ≤ 1 :=
    (mul_le_mul_of_nonneg_left (b.k.lo_le_one _) (by norm_num)).trans (by norm_num)
  refine (Real.rpow_le_self_of_one_le (b.song.one_le_L _) hA).trans ?_
  apply pow_le_pow_right₀ one_le_two
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add_left
  exact (Edge.natAbs_near _).trans_le (edgeAt_i_le ..)

end Query

theorem Spot.runTip (s : Spot k C q) (h : Ear .nc C q)
    (r : Reads .nc C q)
    (hz : Approx .nc C Predict.microscope ζ)
    (g : ∀ᶠ a in C.l, Guard (q a) (ζ a))
    {μ : α → Mass P.D.Body}
    (hm : RunsR .nc C μ) (he : ∀ᶠ a in C.l, dist P.m (μ a) ≤ P.tipMargin k)
    (side : Side) :
    RunsR .nc C fun a => (q a).tipRead (ζ a) side (μ a) := by
  let e a := edgeAt (q a).i side
  have edge : Runs .nc C e := h.idx.edgeAt (.const _)
  have wn := s.runWide h r hz g edge.near (Eventually.of_forall fun a => by
    rw [← (e a).enc_side]; exact neighbor ..)
  have wf := s.runWide h r hz g edge.far (Eventually.of_forall fun a => by
    rw [← (e a).enc_flip]; exact neighbor ..)
  have st := r.runStamp hz g edge.src (Eventually.of_forall fun _ => neighbor _ side .future)
  have arg : RunsR .nc C (fun a => (q a).tipArg (ζ a) side (μ a)) :=
    (hm.pair (wn.pair wf)).pair (r.runPose.pair (RunsR.unword st.snd))
  have known := h.score.mono (edge.edge_i.add (.const 1))
    (s.room.mono fun a h => le_trans (Nat.add_le_add (edgeAt_i_le ..) (by decide)) h)
  have adm : ∀ᶠ a in C.l, (P.model k).Admits (q a).song P.m (P.tipMargin k)
      (e a) ((q a).tipArg (ζ a) side (μ a)) := by
    filter_upwards [s.knobs, s.plays, he] with a hk p he
    subst k
    exact (q a).admissible _ _ _ p he
  refine ((s.ready.playable s.tunes known edge arg adm).apply side).congr ?_
  exact s.knobs.mono fun _ hk => by subst k; rfl

/-! ### Absorbing mass errors -/

-- Run the tip prediction with the measured masses in place
-- of true masses. The error multiplier is at most the square
-- of the context scale by `Query.read_error` and size control.
-- Thus to get power `p`, allow one extra power for adding errors
-- and two for the multiplier, in addition to requiring the
-- measurement accuracy for recovering the stamps etc.
theorem Spot.accuracy_nc (s : Spot k C q) (h : Ear .nc C q)
    (hz : Approx .nc C Predict.microscope ζ)
    (g : ∀ᶠ a in C.l, Guard (q a) (ζ a))
    {p M : ℝ} (hp : p + 3 ≤ M) (hM : Predict.microscope ≤ M)
    (mass : Approx .nc C M (fun _ => P.m))
    (side : Side) :
    Approx .nc C p (fun a => ((q a).panel (ζ a)).tip side) := by
  have r := s.reads h (mass.mono hM)
  obtain ⟨w, hw, we⟩ := mass
  have small : ∀ᶠ a in C.l, dist P.m (unword _ (w a)) ≤ P.tipMargin k := by
    have pos : 0 < M := lt_of_lt_of_le (by unfold Predict.microscope; positivity) hM
    have t := (tendsto_rpow_neg_atTop pos).comp
      ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp s.big)
    filter_upwards [we, t.eventually (gt_mem_nhds s.ready.margin)] with _ h h'
    exact h.trans (le_of_lt h')
  have run := s.runTip h r hz g (RunsR.unword hw) small side
  refine (run.approx _).of_dist s.big ?_
  filter_upwards [s.knobs, s.plays, s.size, small, we] with a hk plays size small we
  subst k
  refine ((q a).read_error _ _ _ plays small).trans ?_
  have bound : (q a).L ≤ (2 ^ C.n a : ℝ) ^ 2 := by
    rw [← pow_mul, Nat.mul_comm]
    exact pow_le_pow_right₀ one_le_two size
  refine (mul_le_mul bound we dist_nonneg (sq_nonneg _)).trans ?_
  rw [← Real.rpow_two, ← Real.rpow_add (by positivity)]
  exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ one_le_two) (by linarith only [hp])

/-- Supply all the discrete and measurement operands, to use the
atlas's NC algorithm. -/
theorem Spot.accuracy (s : Spot k C q) (h : Ear m C q)
    (hz : Approx m C Predict.microscope ζ)
    (g : ∀ᶠ a in C.l, Guard (q a) (ζ a))
    {p M : ℝ} (hp : p + 3 ≤ M) (hM : Predict.microscope ≤ M)
    (mass : Approx m C M (fun _ => P.m))
    (side : Side) :
    Approx m C p (fun a => ((q a).panel (ζ a)).tip side) := by
  obtain ⟨_, z, ez⟩ := hz
  obtain ⟨_, w, ew⟩ := mass
  have score := h.score
  have data := ((score.runs_c.pair score.runs_take).pair (h.idx.pair h.prog)).pair
    (h.seed.pair (z.pair w))
  refine Approx.supply data ?_
  let D := C.more _ data.small
  have s' : Spot k D q :=
    ⟨s.ready, s.big, s.knobs, s.plays, s.size, s.prog, s.tunes⟩
  have ear : Ear .nc D q := {
    score :=
      ⟨Runs.extra.fst.fst.fst, score.poly_c, runs_depth s'.knobs, score.poly_depth,
        Runs.extra.fst.fst.snd⟩
    idx := Runs.extra.fst.snd.fst
    prog := Runs.extra.fst.snd.snd
    seed := Runs.extra.snd.fst
  }
  exact s'.accuracy_nc ear ⟨_, Runs.extra.snd.snd.fst, ez⟩ g hp hM
    ⟨_, Runs.extra.snd.snd.snd, ew⟩ side

/-! ## Return to the late calculus -/

theorem Seen.spots (h : Seen S q) (rd : ∀ᶠ k in hierarchy, P.Ready k) :
    ∀ᶠ o in S.outer, Spot o.k (S.ctx o) q := by
  filter_upwards [(P.outer_k.eventually rd).filter_mono h.outer,
    h.fiber_k, h.tendsto_fiber, P.tendsto_song.filter_mono h.outer,
    S.eventually_l.mp h.size,
    S.eventually_l.mp ((P.query_x.comp h.query).eventually (plays rd))]
    with o rd knobs f t sz plays
  exact ⟨rd, S.big o, knobs, plays, sz.mono fun _ => And.left,
    (f.eventually o.fiber_valid).mono fun _ hx => hx.prog, t.comp f⟩

theorem Seen.ear (h : Seen S q) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ o in S.outer, Ear (.rate (r * S.rate o)) (S.ctx o) q := by
  have hd : Free S (depth S.n q) :=
    Free.of_nc (h.fiber_k.mono fun _ hk => runs_depth hk)
  have bound : ∀ᶠ o in S.outer, ∀ᶠ a in S.fiber o,
      depth S.n q a ≤ P.depthFactor o.k * S.n a :=
    h.fiber_k.mono fun _ hk => hk.mono fun _ e => by rw [depth, e]
  filter_upwards [h.known hd ⟨_, bound⟩ r hr,
    h.idx r hr, h.prog r hr, h.seed r hr] with _ score i g seed
  exact ⟨score, i, g, seed⟩

theorem cheap_pose (rd : ∀ᶠ k in hierarchy, P.Ready k) :
    P.PoseCheap := by
  intro α S q h
  refine ⟨⟨0, ?_⟩, ?_⟩
  · filter_upwards [(P.query_x.comp h.query).eventually (posed rd).range] with _ r
    rw [Real.rpow_zero]
    exact r
  · intro r hr p
    filter_upwards [h.spots rd, h.ear hr, h.mass.approx r hr Predict.microscope]
      with _ s ear mass
    exact (s.reads ear mass).runPose.snd.approx p

theorem Seen.aware (h : Seen S q) (rd : ∀ᶠ k in hierarchy, P.Ready k)
    (hz : Cheap S ζ) (g : ∀ᶠ a in S.l, Guard (q a) (ζ a)) :
    Aware S q (fun a => (q a).panel (ζ a)) where
  toSeen := h
  setting := by
    intro r hr
    filter_upwards [h.spots rd, h.ear hr, h.mass.approx r hr Predict.microscope,
      hz.approx r hr Predict.microscope, S.eventually_l.mp g]
      with _ s ear mass z g
    exact ((s.reads ear mass).runStamp z g ear.idx
      (Eventually.of_forall fun _ => by simp)).fst
  tip side := by
    refine ⟨⟨2, ?_⟩, ?_⟩
    · filter_upwards [(P.query_x.comp h.query).eventually (plays rd), h.size] with a p sz
      rw [Real.rpow_two, Late.L, ← pow_mul, Nat.mul_comm]
      calc
        _ ≤ _ := (p.perform (q := q a) _).bound side
        _ ≤ (q a).L := Real.rpow_le_self_of_one_le (q a).one_le_L
          ((mul_le_mul_of_nonneg_left ((q a).k.lo_le_one _) (by norm_num)).trans (by norm_num))
        _ ≤ _ := pow_le_pow_right₀ one_le_two sz.1
    · intro r hr p
      filter_upwards [h.spots rd, h.ear hr,
        h.mass.approx r hr (max (p + 3) Predict.microscope),
        hz.approx r hr Predict.microscope, S.eventually_l.mp g]
        with _ s ear mass z g
      exact s.accuracy ear z g (le_max_left ..) (le_max_right ..) mass side

/-! ## Exact locality

The predictor gives exact locality of settings, cuts, pose etc., on a
linear-size prefix. We need panel equality as well, i.e. locality of reading
the atlas; recover this from `Playable` by padding. Its domain is common to
all songs (placement targets here depend only on the site); it suffices to
work on dense word inputs by continuity.
-/

namespace Padding

open Predict Metric

lemma words (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E] :
    Dense (range (unword E)) := by
  let q (i : Fin (Coord.d E)) : ℚ → ℝ := Rat.cast
  have cast : DenseRange (Pi.map q) := DenseRange.piMap (fun _ => Rat.denseRange_cast)
  refine Dense.mono ?_ ((Coord.e E).symm.surjective.denseRange.comp cast
    (Coord.e E).symm.continuous)
  rintro _ ⟨v, rfl⟩
  refine ⟨List.ofFn fun i => ((v i).num, (v i).den), congrArg (Coord.e E).symm ?_⟩
  funext i
  rw [List.getElem?_ofFn, dite_eq_left i.isLt]
  exact (Rat.cast_def _).symm

/-- Domain as closure. -/
def openDomain (P : Problem) (k : Knobs) (e : Edge) : Set (Local P.D) :=
  let W := (P.model k).target default
  let r := P.tipMargin k
  (ball P.m r ×ˢ ball (W e.near) r ×ˢ ball (W e.far) r) ×ˢ ball 0 1 ×ˢ univ

def domain (P : Problem) (k : Knobs) (e : Edge) := closure (openDomain P k e)

lemma mem (hr : 0 < P.tipMargin k) (w) {e x} :
    x ∈ domain P k e ↔ (P.model k).Admits w P.m (P.tipMargin k) e x := by
  simp only [domain, openDomain, closure_prod_eq, closure_univ,
    closure_ball _ hr.ne', closure_ball _ one_ne_zero, mem_prod, mem_closedBall,
    mem_univ, and_true, dist_eq_norm, sub_zero]
  exact ⟨fun h => ⟨h.1.1, h.2, h.1.2.1, h.1.2.2⟩, fun h => ⟨⟨h.mass, h.near, h.far⟩, h.pose⟩⟩

lemma dense (P : Problem) (k e) :
    domain P k e ⊆ closure (domain P k e ∩ range (unword _)) := by
  have op : IsOpen (openDomain P k e) :=
    (isOpen_ball.prod (isOpen_ball.prod isOpen_ball)).prod (isOpen_ball.prod isOpen_univ)
  refine closure_minimal ?_ isClosed_closure
  intro x hx
  exact closure_mono (inter_subset_inter_left _ subset_closure)
    (op.inter_closure ⟨hx, words _ x⟩)

lemma cont (hr : 0 < P.tipMargin k) (w)
    (h : (P.atlas k).Plays (P.rig k) w (P.tipMargin k)) (e) :
    ContinuousOn ((P.atlas k).read w e) (domain P k e) := by
  let K : NNReal := ⟨Model.readCost w (P.rig k).k e.near, Real.rpow_nonneg (w.L_pos _).le _⟩
  refine (LipschitzOnWith.of_dist_le_mul (K := K) (fun x hx y hy => ?_)).continuousOn
  rw [dist_eq_norm, dist_eq_norm]
  exact h.lip _ _ _ ((mem hr w).mp hx) ((mem hr w).mp hy)

structure Call (P : Problem) (k : Knobs) where
  w : Song P.r
  e : Edge
  r : RWord
  hr : unword _ r ∈ domain P k e
  pad : ℕ

def ticket (a : Call P k) :=
  (a.w.c, a.e, a.r, a.w.take (a.e.i + 1))

def table (P : Problem) (k : Knobs) : Ctx (Call P k) where
  inp a := code (ticket a)
  n a := (code (ticket a)).size + a.w.c + a.e.i + 1 + a.pad
  l := comap Call.w (P.tunes k)
  small := IsPoly.self.mono (.of_forall fun a => by omega)

/-- Can evaluate on domain words to arbitrary accuracy given by padding. -/
lemma accuracy (h : P.Ready k) :
    ∃ ans, Runs .nc (table P k) ans ∧ ∀ᶠ a in (table P k).l,
      dist ((P.atlas k).read a.w a.e (unword _ a.r)) (unword _ (ans a)) ≤
        ((2 : ℝ) ^ a.pad)⁻¹ := by
  have t : Runs .nc (table P k) ticket := Runs.of_encode Runs.inp
  have e := t.snd.fst
  have known : Song.Known .nc (table P k) Call.w (fun a => a.e.i + 1) := {
    runs_c := t.fst
    poly_c := IsPoly.self.mono (.of_forall fun a => by dsimp [table]; omega)
    runs_depth := e.edge_i.add (.const 1)
    poly_depth := IsPoly.self.mono (.of_forall fun a => by dsimp [table]; omega)
    runs_take := t.snd.snd.snd
  }
  obtain ⟨ans, run, ok⟩ := h.playable tendsto_comap known e (RunsR.unword t.snd.snd.fst)
    (.of_forall fun a => (mem h.margin _).mp a.hr) 1
  refine ⟨ans, run, ok.mono fun a acc => acc.trans ?_⟩
  rw [Ctx.eps, Ctx.mag, pow_one]
  refine inv_anti₀ (by positivity) (pow_le_pow_right₀ one_le_two ?_)
  exact (Nat.le_add_left ..).trans (Nat.le_add_right ..)

-- Thus exact agreement on domain words: replicate calls with
-- identical tickets, letting the padding increase. Conclude
-- by continuity.
lemma exact_read (h : P.Ready k) :
    ∀ᶠ w in P.tunes k, ∀ (w' : Song P.r), w'.Prefix (P.atlas k).J →
      ∀ e : Edge, w.Same w' (e.i + 1) →
        EqOn ((P.atlas k).read w e) ((P.atlas k).read w' e) (domain P k e) := by
  obtain ⟨ans, run, ok⟩ := accuracy h
  obtain ⟨S, hs, eq⟩ := run.local
  have both := h.plays.and (eventually_comap.mp (ok.and (eventually_mem_set.mpr hs)))
  rw [tunes, eventually_songs] at both ⊢
  filter_upwards [both] with c hc
  intro w hw w' pre e same
  obtain ⟨p, good⟩ := hc w hw
  obtain ⟨p', good'⟩ := hc w' ⟨same.theme.symm.trans hw.1, pre, same.c.symm.trans hw.2.2⟩
  refine EqOn.of_subset_closure ?_ (cont h.margin _ p e) (cont h.margin _ p' e)
    inter_subset_left (dense ..)
  rintro _ ⟨hx, r, rfl⟩
  have t := (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num)).inv_tendsto_atTop
  apply dist_le_zero.mp
  rw [← zero_add (0 : ℝ)]
  refine ge_of_tendsto (t.add t) (.of_forall fun n => ?_)
  let a : Call P k := ⟨w, e, r, hx, n⟩
  let b : Call P k := ⟨w', e, r, hx, n⟩
  obtain ⟨ha, sa⟩ := good a rfl
  obtain ⟨hb, sb⟩ := good' b rfl
  have tk : ticket a = ticket b := by simp only [ticket, a, b, same.c, same.take]
  have size : (table P k).n a = (table P k).n b := by
    dsimp only [table]
    rw [tk, show a.w.c = b.w.c from same.c]
  rw [eq a sa b sb size (congrArg code tk)] at ha
  exact (dist_triangle _ _ _).trans (add_le_add ha ((dist_comm ..).trans_le hb))

end Padding

open Predict

/-- Can apply locality from this run to any variant. -/
structure Stable (x : P.Run) : Prop where
  center : 0 < x.c
  pos : 0 < P.buffer x.k
  plays : Plays x
  forecast (i τ) :
    x.song.Same (x.withGhost τ).song (P.buffer x.k * x.song.n i) →
    x.forecast.Matches (x.withGhost τ).forecast i
  tips (τ e) : x.song.Same (x.withGhost τ).song (e.i + 1) →
    EqOn ((P.atlas x.k).read x.song e) ((P.atlas x.k).read (x.withGhost τ).song e)
      (Padding.domain P x.k e)

lemma stable (rd : ∀ᶠ k in hierarchy, P.Ready k) : ∀ᶠ x in P.run, Stable x := by
  have data := (plays rd).and (P.eventually_all_ghost (P.run_prefix (fun k => (P.atlas k).J)))
  rw [eventually_run] at data ⊢
  filter_upwards [data, P.outer_k.eventually rd, P.tendsto_song] with o dat rd ts
  have acc : (P.predictor o.k).Access _ _ _ (P.buffer o.k) := select_spec rd.forecast.access
  filter_upwards [o.fiber_o, o.fiber_c.eventually (eventually_gt_atTop 0), o.fiber_valid,
    dat, ts.eventually acc.locality, ts.eventually (Padding.exact_read rd)]
    with x ho hc valid result localCast localTip
  subst o
  exact ⟨hc, acc.pos, result.1,
    fun i τ => localCast _ valid.prog i _ (result.2 τ),
    fun τ => localTip _ (result.2 τ)⟩

namespace Stable

variable {q : P.Query} {τ : Ghost} (h : Stable q.x)
variable (same : q.song.Same (q.withGhost τ).song (P.buffer q.k * q.n))

include h in
lemma reach (s) : (edgeAt q.i s).i + 1 ≤ P.buffer q.k * q.n := by
  refine le_trans ?_ (q.h_le_n.trans (Nat.le_mul_of_pos_left _ h.pos))
  rw [Nat.add_comm]
  exact Nat.add_le_add h.center (edgeAt_i_le ..)

include h same

lemma index : q.index = (q.withGhost τ).index := by
  funext s
  let e := edgeAt q.i s
  have depth : e.i / q.song.K ≤ _ :=
    (Nat.div_le_self ..).trans ((Nat.le_succ _).trans (h.reach s))
  rw [Query.index, Query.index, Song.key, Song.entry, same.tape _ _ depth]
  rfl

lemma panel {ζ ζ'} (eq : cell q.cuts ζ = cell q.cuts ζ') :
    q.panel ζ = (q.withGhost τ).panel ζ' := by
  let y := q.x.withGhost τ
  have link : q.x.forecast.Matches y.forecast q.i := h.forecast _ τ same
  have setting {j} (hj : (q.i - j).natAbs ≤ 8) :
      q.x.forecast.setting j ζ = y.forecast.setting j ζ' :=
    congrArg Prod.fst (link.stamp hj eq)
  have wide {j} (hj : (q.i - j).natAbs ≤ 8) : q.x.wide ζ j = y.wide ζ' j :=
    congrArg _ (setting hj)
  refine Panel.ext (setting (by simp)) ?_
  funext s
  let e := edgeAt q.i s
  have near : (q.i - e.near).natAbs ≤ 8 := by rw [← e.enc_side]; exact neighbor ..
  have far : (q.i - e.far).natAbs ≤ 8 := by rw [← e.enc_flip]; exact neighbor ..
  have state : q.x.forecast.far ζ e = y.forecast.far ζ' e := by
    rw [Cast.far, link.stamp (j := e.src) (neighbor _ s .future) eq]
    rfl
  have tip := h.tips τ e (same.mono (h.reach s))
    ((Padding.mem h.plays.margin _).mpr (q.admissible ζ s P.m h.plays
      (by rw [dist_self]; exact h.plays.margin.le)))
  refine (congrFun tip s).trans ?_
  simp only [Query.tipArg, arg]
  rw [wide near, wide far, link.pose, state]
  rfl

end Stable

lemma Stable.cuts {q : P.Query} (h : Stable q.x) : CutOK q where
  card := h.plays.forecast.count q.i
  empty e := by rw [Query.cuts, e]; exact h.plays.forecast.empty
  panel := h.panel (τ := q.x.ghost) ⟨rfl, rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩

end OAI.MathematicalPhysics.NewtonianGravity.One.Problem

/-!
## Bootstrapping from a short message

We now establish coverage between the current tag,
readings from the current encounter, and auxiliary (ghost) information from
the dither. The dither is a continuing coordinate of the configuration, and
we arrange to read it by first predicting the reference layout.

* For starting up prediction we can supply a fake schedule, indexed by
  zero padding of the ghost bits after the **current** message.
  Since we're not yet trusting data from other encounters, this
  doesn't have to be coordinated. What matters is that the schedule
  suffices for predicting the current layout (in particular `Query.y`,
  required by the premise of listening).
* Now that we have that layout, we can distinguish the dither from
  motion of the reference, and so read it. This provides enough
  ghost bits for any fixed linear lookahead, thanks to our guard.
* We can now recover local predictions on the actual schedule. These
  too only depend on a finite ghost prefix: this lets us splice
  trajectories indexed by different ghosts.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Problem

open Filter NC
open Three (Knobs)

variable {P : Problem}

/-! ### Local agreement -/

theorem label_mono {τ σ : Ghost} {c i j : ℕ}
    (h : τ.label c j = σ.label c j) (le : i ≤ j) : τ.label c i = σ.label c i :=
  (τ.label_take c le).symm.trans ((congrArg _ h).trans (σ.label_take c le))

/-- Matching labels through a depth matches the song information. -/
theorem records (P : Problem) :
    ∀ᶠ q in P.queries, ∀ (τ : Ghost) b,
      τ.label q.x.c b = q.x.ghost.label q.x.c b →
      q.song.Same (q.withGhost τ).song b := by
  filter_upwards [P.query_o.eventually (P.outer_robust fun _ => 0), P.query_valid]
    with q h v τ b e
  refine ⟨rfl, rfl, fun s i hi => (h.sched s).agree v.good (label_mono e.symm hi),
    fun i hi => ?_⟩
  rw [Run.msg_eq, Run.msg_eq]
  exact label_mono e.symm hi

theorem quiet (m : ℕ) : ∀ᶠ c : ℕ in atTop, ghostDepth c (m * c) = 0 := by
  have h : Tendsto (fun c : ℕ => (m : ℝ) * c / 2 ^ c) atTop (nhds 0) := by
    simpa only [pow_one, ← mul_div_assoc, mul_zero] using
      (tendsto_pow_const_div_const_pow_of_one_lt 1 (r := 2) one_lt_two).const_mul (m : ℝ)
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one)] with c hc
  have lt : m * c < 2 ^ c := by
    rw [← Nat.cast_lt (α := ℝ), Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact (div_lt_one (pow_pos zero_lt_two _)).mp hc
  exact ite_eq_right lt.not_ge

/-- Locality of the pose plus initial silence: all ghost operands share
exactly the same pose and seed, without any requirement on the message. -/
theorem fixed (hs : ∀ᶠ q in P.queries, Stable q.x) :
    ∀ᶠ q in P.queries, ∀ τ,
      (q.withGhost τ).x.poseVar = q.x.poseVar ∧ (q.withGhost τ).x.seed = q.x.seed := by
  have d := P.at_c (F := fun o c => ghostDepth c (P.buffer o.k * P.l o.k * c) = 0)
    (Eventually.of_forall fun _ => quiet _)
  filter_upwards [records P, hs, d] with q m s hd τ
  have label :
      τ.label q.x.c (P.buffer q.k * q.song.n 0) =
      q.x.ghost.label q.x.c (P.buffer q.k * q.song.n 0) := by
    rw [Ghost.label, Ghost.label]
    have d0 : P.buffer q.k * q.song.n 0 = P.buffer q.o.k * P.l q.o.k * q.x.c := by
      rw [Nat.mul_assoc]
      rfl
    rw [d0, hd]
    rfl
  have link := s.forecast 0 τ (m τ _ label)
  exact ⟨congrArg Prod.snd link.pose.symm, link.seed.symm⟩

theorem entries {q : P.Query} {τ : Ghost}
    (h : q.song.Same (q.withGhost τ).song q.i.natAbs)
    {e : Edge} (he : e.i ≤ q.i.natAbs) :
    (q.withGhost τ).song.entry e = q.song.entry e :=
  (h.tape _ _ ((Nat.div_le_self ..).trans he)).symm

theorem step {q : P.Query} {τ : Ghost}
    (h : q.song.Same (q.withGhost τ).song q.i.natAbs)
    {e : Edge} (he : e.i ≤ q.i.natAbs) :
    (q.withGhost τ).song.step e = q.song.step e := by
  simp only [Song.step, Song.out, entries h he]
  rfl

theorem units {q : P.Query} {τ : Ghost}
    (h : q.song.Same (q.withGhost τ).song q.i.natAbs) :
    (q.withGhost τ).V = q.V := by
  refine congrArg (q.song.g q.song.pal.central ^ q.song.c * ·)
    (Finset.prod_congr ?_ fun i hi => ?_)
  · rfl
  · exact congrArg q.song.g (entries h (e := ⟨_, i⟩) (Finset.mem_range.mp hi).le)

theorem pose_y {q : P.Query} {τ : Ghost}
    (b : P.BlueprintsAt q.k (P.blueprint q.k))
    (h : q.song.Same (q.withGhost τ).song q.i.natAbs)
    (e : (q.withGhost τ).x.poseVar = q.x.poseVar) :
    (q.withGhost τ).y = q.y := by
  have f : (P.blueprint q.k).full P.sep (q.withGhost τ).song.tape (edge q.i) =
      (P.blueprint q.k).full P.sep q.song.tape (edge q.i) :=
    b.valid.agree fun _ le =>
      (h.tape _ _ (le.trans ((Nat.div_le_self ..).trans (edgeAt_i_le _ .future)))).symm
  let r := P.poseRow q.k
  change ((P.blueprint q.k).tip P.D.d P.sep (q.withGhost τ).song r.1 r.2
    (q.withGhost τ).x.poseVar (edge q.i) .future).1 = _
  rw [Blueprint.tip, Blueprint.R, f, e]
  rfl

theorem times {q : P.Query} {τ : Ghost}
    (b : P.BlueprintsAt q.k (P.blueprint q.k))
    (h : q.song.Same (q.withGhost τ).song q.i.natAbs) :
    (q.withGhost τ).time = q.time := by
  obtain ⟨_, _, _, _, t⟩ := b.strong.times
  refine (t (q.withGhost τ).song rfl (edge q.i)).trans
    (Eq.trans ?_ (t q.song rfl (edge q.i)).symm)
  rw [entries h (e := edge q.i) (edgeAt_i_le _ .future)]
  rfl

/-- Exact current-data replay given the ghost prefix for predicting the panel. -/
theorem replicates (hb : P.Blueprints) (hs : ∀ᶠ q in P.queries, Stable q.x) :
    P.Replicates := by
  refine ⟨P.buffer, ?_⟩
  filter_upwards [records P, P.query_k.eventually hb, fixed hs, hs] with q m b g s τ e
  have h := m τ _ e
  have h' := h.mono (q.i_le_h.trans (q.h_le_n.trans (Nat.le_mul_of_pos_left _ s.pos)))
  exact { i := rfl, h := rfl, n := rfl, o := rfl, E := rfl, J := rfl, site := rfl, leg := rfl
          V := units h'
          y := pose_y b h' (g τ).1
          gain := step h' (edgeAt_i_le _ .future)
          time := times b h'
          panel := funext fun _ => (s.panel h rfl).symm
          cuts := (s.forecast _ _ h).cuts.symm
          flip := rfl
          index := (s.index h).symm }

/-! ### Fake schedule -/

def pad (l : List Bool) : Ghost :=
  fun j => l[j]?.getD false

theorem pad_take (l : List Bool) : (pad l).take l.length = l := by
  simp only [Ghost.take]
  refine List.ext_getElem (by simp) fun i _ hi => ?_
  simp [pad, hi]

theorem pad_label (τ : Ghost) (c i : ℕ) :
    (pad (τ.label c i)).label c i = τ.label c i := by
  have e := pad_take (τ.take (ghostDepth c i))
  rw [τ.length_take] at e
  exact e

def Query.substitute (q : P.Query) :=
  q.withGhost (pad (q.song.msg q.i.natAbs))

/-- Replacing the ghost without changing the current message
preserves the current layout data we need (and also the seed). -/
theorem shared (hb : P.Blueprints) (hs : ∀ᶠ q in P.queries, Stable q.x) :
    ∀ᶠ q in P.queries, q.substitute.y = q.y ∧ q.substitute.x.seed = q.x.seed := by
  filter_upwards [records P, P.query_k.eventually hb, fixed hs] with q m b g
  unfold Query.substitute
  rw [Run.msg_eq]
  exact ⟨pose_y b (m _ _ (pad_label ..)) (g _).1, (g _).2⟩

variable {α : Type} {S : Late P.Outer α} {q : α → P.Query}

theorem runs_padding {m : NC.Mode} {C : Ctx α}
    {l : α → List Bool} {c j : α → ℕ}
    (hl : Runs m C l) (hc : Runs m C c) (hj : Runs m C j) :
    Runs m C (fun a => (pad (l a)).label (c a) (j a)) := by
  have poly : C.Poly fun a => (j a + 1).size := (hj.add (Runs.const 1)).small
  refine Runs.list (runs_ghostDepth hc hj) (((NC.IsPoly.const 6).mul poly).mono
    (Eventually.of_forall fun a => ghostDepth_le (c a) (j a))) ?_
  intro β D p e i hi _
  exact ((hl.lift e).getElem?_list hi.up).getD (Runs.const false)

theorem free_depth (h : Preheard S q) (B : Knobs → ℕ) :
    Free S fun a => B (q a).k * S.n a := by
  intro _ _
  filter_upwards [h.fiber_k] with o ho
  exact ((Runs.const (B o.k)).mul Runs.n).congr (ho.mono fun _ ha => by rw [ha]; rfl)

-- Avoid reducing the specific choice of padding when transporting
-- fields which in fact don't depend on it.
attribute [local irreducible] pad

/-- We can hear the fake schedule, using zero padding past the message. -/
theorem substituted (h : Initial S q) :
    Heard S (fun a => (q a).substitute) := by
  refine { outer := h.outer, rate := h.rate, depth := h.depth
           center := h.center, prog := h.prog, idx := h.idx, mass := h.mass, z := h.z
           tendsto_fiber := h.tendsto_fiber.mono fun o f => via fun _ e =>
             (f.eventually (o.eventually_all_ghost e)).mono fun _ ha => ha _
           listen := fun B => ?_ }
  intro r hr
  filter_upwards [h.msg r hr, h.center r hr, free_depth h.toPreheard B r hr] with o hm hc hd
  simp only [Run.msg_eq]
  exact runs_padding hm hc hd

/-- We can now predict the current layout. -/
theorem cheap_y (hb : P.Blueprints) (hs : ∀ᶠ q in P.queries, Stable q.x)
    (hl : P.Legible) (h : Initial S q) :
    Cheap S (fun a => (q a).y) := by
  have f := h.query.eventually (shared hb hs)
  refine (hl ⟨substituted h, ?_⟩).y.congr (f.mono fun _ => And.left)
  exact h.seed.congr (f.mono fun _ ha => ha.2.symm)

/-! ### Listening further -/

/-- With cheap dither, read a longer ghost prefix.
Feed the echo recovery theorem measurements to one power. -/
theorem more_bits (h : Initial S q) {u : α → ℝ} (hu : Cheap S u)
    (hg : ∀ᶠ a in S.l, Echo.guard P.m (q a).x.z (q a).h (q a).x.ghost (u a)) :
    Free S (fun a => (q a).x.ghost.take (7 * (q a).h.size)) := by
  have fh : Free S (fun a => (q a).h) := (substituted h).free_h
  have pos := h.query.eventually (P.tendsto_h.eventually (eventually_gt_atTop 0))
  intro r hr
  filter_upwards [fh r hr, h.poly_h, h.mass.approx r hr 1, h.z.approx r hr 1, hu.approx r hr 1,
      S.eventually_l.mp pos, S.eventually_l.mp hg] with
    o hh ph ⟨_, hm, em⟩ ⟨_, hz, ez⟩ ⟨_, hs, es⟩ hp hg
  refine ((hh.pair hs).pair (hm.pair hz)).supply (Echo.free (G := Set.univ) ?_
    (hasSample_of_word Runs.extra.fst.snd es) ⟨Runs.extra.fst.fst, ph⟩ hp hg)
  exact sampled (S.big o) (Eventually.of_forall fun _ => Set.mem_univ _)
    Runs.extra.snd.fst Runs.extra.snd.snd em ez

/-- Coverage for any fixed linear lookahead. -/
theorem deep (h : Here S q) (B : Knobs → ℕ) :
    ∀ᶠ a in S.l,
      ghostDepth (q a).x.c (B (q a).k * S.n a) ≤ 7 * (q a).h.size := by
  let b := fun k => B k * 2 * P.l k
  have d := P.at_h (F := fun o i => ghostBits (b o.k * i) ≤ 7 * i.size)
    (Eventually.of_forall fun _ => Echo.depth_le _)
  filter_upwards [h.size, h.query.eventually d] with a ha hd
  refine le_trans (ghostDepth_mono _ ?_) ((ghostDepth_le _ _).trans hd)
  simp only [b, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ ha.2

theorem listens (hb : P.Blueprints) (hs : ∀ᶠ q in P.queries, Stable q.x)
    (hl : P.Legible) : P.Listens := by
  intro α S q ζ h read guard
  have hz := read (cheap_y hb hs hl h)
  have hu : Cheap S (fun a => (ζ a - 1) / (2 * (1 / 1000)) + 1 / 2) := by nc
  refine ⟨⟨h.toPreheard, fun B => ?_⟩, h.seed⟩
  intro r hr
  filter_upwards [more_bits h hu guard _ hr, free_depth h.toPreheard B _ hr, h.center _ hr,
    S.eventually_l.mp (deep h.toHere B)] with o hm hd hc cov
  refine (hm.take (runs_ghostDepth hc hd)).congr (cov.mono fun a ha => ?_)
  rw [Run.msg_eq]
  exact Ghost.take_take _ ha

end OAI.MathematicalPhysics.NewtonianGravity.One.Problem

/-! ## Reference stage (Paper I §§ZB–C) -/

namespace OAI.MathematicalPhysics.NewtonianGravity.One
open Problem Filter

/-- Panel, prediction, matching, locality, bootstrapping. -/
public theorem Plan.spec (pred : Predict.Spec) (P : Problem)
    (hb : P.Blueprints) (mat : P.Matched) :
    P.ScreenOK ∧ P.Backstage ∧ P.Replicates ∧ (P.Legible → P.Listens) := by
  have rd := ready pred mat
  have ps := P.query_x.eventually (plays rd)
  have st := stable rd
  have sq := P.query_x.eventually st
  refine ⟨{
    posed := posed rd
    poseCheap := cheap_pose rd
    cuts := sq.mono fun _ p => p.cuts
    aware := fun _ _ _ _ h => h.aware rd
  }, {
    perform := ps.mono fun _ p => ?_
    shape := ps.mono fun _ p => p.shape
    freeze := freeze
    finite := finite_index
    index := fun _ _ _ s h => h.free_index s
    flip := fun _ _ _ h => h.free_flip rd
  }, replicates hb sq, listens hb sq⟩
  rintro _ ⟨_, rfl⟩
  exact p.perform _

end OAI.MathematicalPhysics.NewtonianGravity.One
