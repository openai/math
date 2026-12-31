module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Compact.Survey
import OAI.MathematicalPhysics.NewtonianGravity.NC.At
import OAI.MathematicalPhysics.NewtonianGravity.NC.Bridge
import OAI.MathematicalPhysics.NewtonianGravity.NC.Calc

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Compact.Shoot

open Two Final Filter NC
open scoped Topology FastNormed FastBox FastBoxCLM FastCoord

namespace Predicting

variable {D : Dim} {I : D.Idx} {γ : ℝ} {ι : Type}

/-! ## The family on a fiber -/

section

/-- Parameters of a prediction. `q` tells us how many powers of T to
reserve for iteration gain; it can be arbitrarily large, to trade for a
fixed power of L. -/
structure Case (I : D.Idx) (γ : ℝ) where
  v : ℝ
  q : ℤ
  t : ℕ → Track D.d
  dom : ℕ → Set (Loc D.d)
  K : D.Env
  pos : 0 < v
  big : 1000 ≤ q
  gain : γ ≤ (q - 1 : ℝ) * v
  budget : (4 * q : ℝ) * v ≤ 1
  ok : Track.Good v t dom
  bounded : D.Bounded I K

def Case.scale (c : Case I γ) (m : ℤ) (n : ℕ) := (scaleL n ^ c.v) ^ m

lemma Case.scale_eq (c : Case I γ) (m : ℤ) (n : ℕ) :
    c.scale m n = scaleL n ^ (m * c.v : ℝ) := by
  rw [mul_comm, Real.rpow_mul (scaleL.pos n).le, Real.rpow_intCast]
  rfl

variable (S : Late (Case I γ) ι)

def tr (i : ι) := (S.proj i).t (S.n i)
def domain (i : ι) := (S.proj i).dom (S.n i)
def count (i : ι) := (tr S i).steps.count
def T (i : ι) := S.L i ^ (S.proj i).v
def pow (m : ℤ) (i : ι) := (T S i) ^ m

lemma pow_eq (m : ℤ) (i : ι) :
    pow S m i = S.L i ^ (m * (S.proj i).v : ℝ) :=
  (S.proj i).scale_eq m (S.n i)

lemma one_le_T (i : ι) : 1 ≤ T S i :=
  Real.one_le_rpow (S.one_le_L _) (S.proj i).pos.le

lemma pow_pos (m : ℤ) (i : ι) : 0 < pow S m i :=
  zpow_pos (zero_lt_one.trans_le (one_le_T S i)) _

lemma T_large (c : Case I γ) : Tendsto (T S) (S.fiber c) atTop :=
  ((tendsto_rpow_atTop c.pos).comp (S.tendsto_L_fiber c)).congr'
    ((S.proj_ok c).mono fun i hi => congrArg (fun z : Case I γ => S.L i ^ z.v) hi.symm)

/-- Set up the batch-estimate framework on one fiber. Design `t`, `dom`
and the power scale to work definitionally, even as total functions,
across all fibers. Compact ranges are only fixed fiberwise. -/
def fam (c : Case I γ) : Family D ι :=
  let f := family D c.ok c.pos (S.big c)
  { f with
    b := ⟨S.fiber c, T S, one_le_T S, T_large S c⟩
    t := tr S
    dom := domain S
    ok := by
      filter_upwards [S.proj_ok c, f.ok] with i hi h
      simp only [tr, domain, Batch.p, T, hi]
      exact h }

/-- A numerical computation of probe arguments (constant probes on fibers). -/
structure Cursor (x : ι → D.Args) : Prop where
  api : FamilyAPI
  rate : S.rate = 1
  shrink : Tendsto Case.v S.outer (𝓝 0)
  cheap : Cheap S x
  probe : ∀ᶠ c in S.outer, Probe I (fam S c) (fun i (_ : ℝ) => x i)

end

variable {S : Late (Case I γ) ι} {x : ι → D.Args}
namespace Cursor
variable (h : Cursor S x)
include h

lemma index (n : ι → ℕ) : Cursor (S.index n) (fun z => x z.1) :=
  ⟨h.api, h.rate, h.shrink, h.cheap.index n,
    (h.probe.and (Late.Ext.index S n).fiber).mono fun _ z => z.1.reindex z.2⟩

lemma survey : ∀ᶠ c in S.outer, Survey I (fam S c) x :=
  h.probe.mono fun _ => h.api.survey

/-! The scale is subpower; counts are cheap lengths. -/

lemma count_short : S.Short (count S) := by
  have hc : ∀ᶠ i in S.l, (count S i : ℝ) ≤ T S i :=
    S.eventually_l.mpr (h.probe.mono fun _ h => h.count)
  intro r hr
  filter_upwards [hc, (h.shrink.comp S.tendsto_proj).eventually (ge_mem_nhds hr)]
    with i hc hi
  rw [h.rate, Pi.one_apply, mul_one]
  exact hc.trans (S.pow_mono i hi)

lemma exponent (m : ℤ) :
    Tendsto (fun i => m * (S.proj i).v : ι → ℝ) S.l (𝓝 0) := by
  simpa only [mul_zero, Function.comp_apply] using (h.shrink.comp S.tendsto_proj).const_mul (m : ℝ)

lemma moderate_pow (m : ℤ) : S.Moderate (pow S m) := by
  refine ⟨1, ((h.exponent m).eventually (ge_mem_nhds zero_lt_one)).mono fun i hi => ?_⟩
  rw [Real.norm_of_nonneg (pow_pos ..).le, pow_eq]
  exact S.pow_mono i hi

lemma lower_pow (m : ℤ) :
    ∀ᶠ i in S.l, S.L i ^ (-1 : ℝ) ≤ pow S m i :=
  ((h.exponent m).eventually (le_mem_nhds neg_one_lt_zero)).mono fun i hi =>
    (S.pow_mono i hi).trans_eq (pow_eq ..).symm

lemma moderate_T : S.Moderate (T S) := by
  rw [← show pow S 1 = T S from funext fun _ => zpow_one _]
  exact h.moderate_pow 1

end Cursor

/-! ## Compact computations -/

variable {E H : Type}

namespace Cursor
variable (h : Cursor S x)
include h

lemma confine : S.Env (fun _ => I) (fun i => env (x i)) :=
  h.probe.mono fun _ hp => hp.confined

lemma loc : Cheap S (fun i => (x i).loc I) :=
  (h.cheap.loc (I := fun _ => I) h.confine :)

/-! ## Accessing a track on cheap operands -/

/-- Perturbing to a nearby, free input word will stay in the domain of the
isolated prediction. -/
lemma near_loc {y : ι → Loc D.d} (hy : S.Near (fun i => (x i).loc I) y) :
    ∀ᶠ c in S.outer, ∀ᶠ i in S.fiber c, y i ∈ thick c.v c.dom (S.n i) := by
  have hm := hy.symm.lt_safe (f := pow S (-2)) ⟨_, h.lower_pow _⟩
  refine (h.probe.and (S.eventually_l.mp hm)).mono fun c ⟨hp, hm⟩ => ?_
  let b := (fam S c).b
  have hb := (b.little (show (-2 : ℤ) < -1 by decide)).bound one_half_pos
  filter_upwards [hp.thick (m := -2) (by decide), hm, hb, S.proj_ok c]
    with i hw hm hb hi
  have he := Metric.thickening_thickening_subset _ _ _
    (Metric.mem_thickening_iff.mpr ⟨_, hw, hm⟩)
  rw [b.norm, b.norm] at hb
  have hr := add_le_add hb hb
  rw [← add_mul, add_halves, one_mul] at hr
  have hh : y i ∈ Metric.thickening (pow S (-1) i) (domain S i) :=
    Metric.thickening_mono hr _ he
  rw [domain, pow_eq, hi, Int.cast_neg, Int.cast_one, neg_one_mul] at hh
  exact hh

omit h in
lemma fast_congr {c : Ctx ι} {t t' : ι → Track D.d} {y}
    (hf : Track.Fast c t y) (he : t =ᶠ[c.l] t') : Track.Fast c t' y where
  read := hf.read.congr (he.mono fun i hi => by dsimp only; rw [hi])
  src := hf.src.congr (he.mono fun i hi => by dsimp only; rw [hi])
  dst := hf.dst.congr (he.mono fun i hi => by dsimp only; rw [hi])
  count := hf.count.congr (he.mono fun i hi => by rw [hi])
  step hj hk := by
    have hs := hf.step hj ((he.and hk).mono fun _ hi => by rw [hi.1]; exact hi.2)
    exact {
      remote := hs.remote.congr (he.mono fun i hi => by rw [hi])
      shrink := hs.shrink.congr (he.mono fun i hi => by dsimp only; rw [hi])
      state := hs.state.congr (he.mono fun i hi => by dsimp only; rw [hi])
      time := hs.time.congr (he.mono fun i hi => by dsimp only; rw [hi]) }

variable {j : ι → ℕ}

/-- Common NC supply for any free valid index: add the index and the
free location word as NC operands on each fiber. -/
lemma supply (hj : Free S j) (hb : ∀ᶠ i in S.l, j i ≤ count S i) :
    ∃ (w : ι → ℕ × RWord) (y : ι → Loc D.d),
      Free S w ∧ S.Near (fun i => (x i).loc I) y ∧
      ∀ᶠ c in S.outer, ∀ hw, let C := (S.ctx c).more w hw
        Track.Fast C (tr S) y ∧ Track.StepNC C (tr S) y j := by
  obtain ⟨v, hv, hy⟩ := h.loc.word
  refine ⟨_, _, hj.pair hv, hy, ((h.near_loc hy).and (S.eventually_l.mp hb)).mono ?_⟩
  rintro c ⟨hm, hb⟩ hw C
  have r := Runs.extra (hx := hw) (m := .nc)
  have hf := c.ok.predict (C := C) (S.big c) (RunsR.unword r.snd) hm
  have hf' : Track.Fast C (tr S) (fun i => unword (Loc D.d) (v i)) :=
    fast_congr (D := D) hf ((S.proj_ok c).mono fun i hi => by dsimp only [tr]; rw [hi]; rfl)
  exact ⟨hf', hf'.step r.fst hb⟩

/-- Stability transfer for any of the track readouts. -/
lemma stable [FastBox E] [Coord E] {w : ι → ℕ × RWord} {z y : ι → Loc D.d}
    (f : ι → Loc D.d → E) (hw : Free S w) (hy : S.Near z y)
    (hb : ∀ᶠ i in S.l, ABound (pow S (-1) i) (f i) (z i) (T S i))
    (hr : ∀ᶠ c in S.outer, ∀ hs, RunsR .nc ((S.ctx c).more w hs) (fun i => f i (y i))) :
    Cheap S (fun i => f i (z i)) ∧ S.Near (fun i => f i (z i)) (fun i => f i (y i)) := by
  have he : AEst S.l z (pow S (-1)) f (T S) :=
    AEst.of_bound (.of_forall (pow_pos S _)) one_pos (Asymptotics.isBigO_refl ..)
      (by simpa only [one_mul] using hb)
  have hn := hy.aEst he ⟨_, h.lower_pow _⟩ h.moderate_T
  have hm := h.moderate_T.of_isBigO he.isBigO
  exact ⟨(Cheap.supply hw (hm.near hn) hr).near hn.symm, hn⟩

omit h in
lemma near_fst [PseudoMetricSpace E] [PseudoMetricSpace H]
    {u v : ι → E × H} (hn : S.Near u v) :
    S.Near (fun i => (u i).1) (fun i => (v i).1) :=
  fun d => (hn d).mono fun _ hi => by rw [Prod.dist_eq] at hi; exact (le_max_left ..).trans hi

/-- The pointwise track bounds (forget fixed range choices). -/
lemma tracks :
    ∀ᶠ i in S.l, ∃ a b r,
      Track.At (pow S (-1) i) (T S i) a b r (tr S i) ((x i).loc I) :=
  S.eventually_l.mpr (h.probe.mono fun _ hp => hp.track.mono fun _ hi => ⟨_, _, _, hi⟩)

lemma count_free : Free S (count S) := by
  obtain ⟨_, _, hw, _, r⟩ := h.supply (.const 0) (.of_forall fun _ => Nat.zero_le _)
  exact hw.supply (r.mono fun _ hc hs => (hc hs).1.count)

lemma readouts :
    Cheap S (fun i => CE.readout (tr S i).dst.prim (tr S i).iso ((x i).loc I)) ∧
    Cheap S (fun i => CE.readout (epochPrim D.d) (tr S i).src.push ((x i).loc I)) ∧
    Cheap S (fun i => CE.readout (epochPrim D.d) (tr S i).dst.push
      ((tr S i).iso.eval ((x i).loc I))) := by
  obtain ⟨w, y, hw, hy, r⟩ := h.supply (.const 0) (.of_forall fun _ => Nat.zero_le _)
  obtain ⟨hc, he⟩ := h.stable (fun i => CE.readout (tr S i).dst.prim (tr S i).iso) hw hy
    (h.tracks.mono fun _ ⟨_, _, _, t⟩ => t.read.bound)
    (r.mono fun _ hc hs => (hc hs).1.read)
  have he' : S.Near (fun i => (tr S i).iso.eval ((x i).loc I))
      (fun i => (tr S i).iso.eval (y i)) :=
    ((near_fst hy).pair (near_fst he) :)
  refine ⟨hc, ?_, ?_⟩
  · exact (h.stable (fun i => CE.readout (epochPrim D.d) (tr S i).src.push) hw hy
      (h.tracks.mono fun _ ⟨_, _, _, t⟩ => t.src.bound)
      (r.mono fun _ hc hs => (hc hs).1.src)).1
  · exact (h.stable (fun i => CE.readout (epochPrim D.d) (tr S i).dst.push) hw he'
      (h.tracks.mono fun _ ⟨_, _, _, t⟩ => t.dst.bound)
      (r.mono fun _ hc hs => (hc hs).1.dst)).1

/-- Access at a step index. The dummy final data are allowed. -/
structure Access (S : Late (Case I γ) ι) (x : ι → D.Args) (j : ι → ℕ) : Prop where
  state : Cheap S (fun i => (tr S i).steps.x (j i) ((x i).loc I))
  time : Cheap S (fun i => (tr S i).steps.t (j i) ((x i).loc I))
  remote : Free S (fun i => (tr S i).remote (j i))
  scale : Cheap S (fun i => (tr S i).σ (j i))
  inv : Cheap S (fun i => ((tr S i).σ (j i))⁻¹)

lemma access (hj : Free S j) (hb : ∀ᶠ i in S.l, j i ≤ count S i) : Access S x j := by
  obtain ⟨_, _, hw, hy, r⟩ := h.supply hj hb
  have b := h.tracks.and hb
  have bounds : ∀ᶠ i in S.l,
      pow S (-1) i ≤ ‖(tr S i).σ (j i)‖ ∧ ‖(tr S i).σ (j i)‖ ≤ T S i := by
    refine b.mono fun i ⟨⟨_, _, _, t⟩, hi⟩ => ?_
    obtain z := t.shrink _ hi
    rw [Real.norm_of_nonneg ((pow_pos ..).le.trans z.1)]
    exact z
  have hc := Cheap.supply hw (h.moderate_T.of_le (bounds.mono fun _ => And.right))
    (r.mono fun _ hr hs => (hr hs).2.shrink)
  exact {
    state := (h.stable (fun i => (tr S i).steps.x (j i)) hw hy
      (b.mono fun _ ⟨⟨_, _, _, t⟩, hi⟩ => t.bound_x _ hi) (r.mono fun _ a u => (a u).2.state)).1
    time := (h.stable (fun i => (tr S i).steps.t (j i)) hw hy
      (b.mono fun _ ⟨⟨_, _, _, t⟩, hi⟩ => t.bound_t _ hi) (r.mono fun _ a u => (a u).2.time)).1
    remote := hw.supply (r.mono fun _ a u => (a u).2.remote)
    scale := hc
    inv := hc.inv ⟨_, ((h.lower_pow _).and bounds).mono fun _ z => z.1.trans z.2.1⟩
  }

/-! ## The comparison lift and endpoints -/

lemma comparison : Cheap S (fun i => cmp I (tr S i) (x i)) :=
  (h.cheap.fst.pair (h.cheap.fullLift h.confine h.readouts.1
    (h.survey.mono fun _ a => a.cmp_time)) :)

lemma entry_src : Cheap S (fun i => entry I (tr S i).src (x i)) :=
  (h.cheap.fst.pair (h.cheap.fullLift h.confine h.readouts.2.1
    (h.survey.mono fun _ a => a.src_time)) :)

lemma entry_dst :
    Cheap S (fun i => entry I (tr S i).dst (cmp I (tr S i) (x i))) := by
  let y i := cmp I (tr S i) (x i)
  have hl : ∀ᶠ i in S.l, (y i).loc I = (tr S i).iso.eval ((x i).loc I) :=
    S.eventually_l.mpr (h.survey.mono fun _ a =>
      a.lift.mono fun _ hi => hi.loc_fullLift)
  have hr : Cheap S (fun i =>
      CE.readout (epochPrim D.d) (tr S i).dst.push ((y i).loc I)) :=
    h.readouts.2.2.congr (hl.mono fun _ hi => congrArg _ hi.symm)
  have he : S.Env (fun _ => I) (fun i => env (y i)) := h.survey.mono fun _ a => a.cmp_env
  exact (h.comparison.fst.pair
    (h.comparison.fullLift he hr (h.survey.mono fun _ a => a.dst_time)) :)

omit h in
lemma anchor (cut : Case I γ → EpochCut) {A : ι → Anchor D.d} {y : ι → D.Args}
    (hc : ∀ c, ∀ᶠ i in S.fiber c, (A i).cut = cut c)
    (he : Cheap S (fun i => entry I (A i) (y i)))
    (hm : ∀ᶠ c in S.outer, Lands (fun i => entry I (A i) (y i)) (S.fiber c)
      (epochCrossing I (cut c)).dom) :
    Cheap S (fun i => anchored I (A i) (y i)) := by
  refine (he.post_fiber_compact (f := fun c => epochPoint I (cut c))
    (hm.mono fun _ a => a.mono fun _ hz => (epochOK_of_mem hz).nc)).congr ?_
  refine S.eventually_l.mpr (.of_forall fun c => ((S.proj_ok c).and (hc c)).mono ?_)
  intro i hi
  dsimp only [anchored]
  rw [hi.1, hi.2]

lemma src : Cheap S (fun i => anchored I (tr S i).src (x i)) :=
  anchor (fun c => (fam S c).src.cut) (fun c => (fam S c).ok.mono fun _ z => z.1)
    h.entry_src (h.survey.mono fun _ a => a.src)

lemma dst : Cheap S (fun i => anchored I (tr S i).dst (cmp I (tr S i) (x i))) :=
  anchor (fun c => (fam S c).dst.cut) (fun c => (fam S c).ok.mono fun _ z => z.2.1)
    h.entry_dst (h.survey.mono fun _ a => a.dst)

/-! ## Mesh -/

lemma regular_post [FastBox E] [Coord E] (f : D.Inputs × D.Base → E)
    (hf : ∀ θ b, θ.Good I b → NCAt f (θ, b)) :
    Cheap S (fun i => f (env (x i))) :=
  (h.cheap.fst.pair h.cheap.snd.fst).post_fiber_compact (f := fun _ => f)
    (h.confine.mono fun _ a => a.mono fun z => hf z.1 z.2)

lemma ticking (hj : Free S j) (hb : ∀ᶠ i in S.l, j i ≤ count S i) :
    Cheap S (fun i => clock I (tr S i) (j i) (x i)) := by
  unfold clock
  apply Cheap.add
  · have a := h.readouts.2.1
    exact (a.snd.fst.add (h.loc.fst.fst.mul a.snd.snd) :)
  · have hs := h.count_short.mono hb
    refine Cheap.sum_range hj hs ?_
    have hz : ∀ᶠ z in (S.index j).l, z.2 ≤ count (S.index j) z :=
      S.eventually_index.mpr (hb.mono fun _ hi _ hj => hj.le.trans hi)
    exact (((h.index j).access (.idx hs.moderate) hz).time :)

lemma reference_cheap (hj : Free S j) (hb : ∀ᶠ i in S.l, j i ≤ count S i) :
    Cheap S (fun i => reference I (tr S i) (j i) (x i)) := by
  unfold reference
  refine Cheap.pair ?_ (Cheap.fst ?_)
  · have hf := h.regular_post (fun z => z.1.internalMap I z.2) (fun _ _ hg => hg.nc_internal)
    exact (hf.clm_apply (h.access hj hb).state :)
  · refine (h.cheap.fst.advance h.cheap.snd.fst
      (h.cheap.fst.fst.fst.mul (h.ticking hj hb)) .zero h.confine ?_ :)
    exact (h.survey.and (S.eventually_l.mp hb)).mono fun _ hi => hi.1.time hi.2

lemma mesh_cheap (hj : Free S j) (hb : ∀ᶠ i in S.l, j i ≤ count S i) :
    Cheap S (fun i => mesh I (tr S i) (j i) (x i)) :=
  (.ite (hj.eq (.const 0)) h.src (.ite (hj.eq h.count_free) h.dst (h.reference_cheap hj hb)))

/-! ## Individual flow -/

omit h in
lemma shrink_tide {σ : ι → ℝ} {z : ι → Extended D}
    (hs : Cheap S σ) (hz : Cheap S z) :
    Cheap S (fun i => tideShrink (σ i) (z i)) := by
  have ha := hz.fst.fst
  have hb := ((hs.smul ha.fst.fst).pair ha.fst.snd).pair ha.snd
  exact ((hb.pair hz.fst.snd).pair hz.snd :)

lemma time_factor : Cheap S (fun i => (x i).1.time I (x i).2.1.1) := by
  refine h.regular_post (fun z => z.1.time I z.2.1) ?_
  intro θ b hg
  have a := NCAt.id (x := (θ, b))
  exact (hg.ncAt_time.after (a.fst.pair a.snd.fst) rfl :)

lemma mass : Cheap S (fun i => (x i).1.w.mass I) := by
  refine h.regular_post (fun z => z.1.w.mass I) ?_
  intro θ b hg
  exact (hg.pos.ncAt_mass I).after (NCAt.id (x := (θ, b))).fst.snd.fst rfl

variable {τ : ι → ℝ}

lemma request_cheap (hj : Free S j) (hb : ∀ᶠ i in S.l, j i ≤ count S i)
    (ht : Cheap S τ) :
    Cheap S (fun i => request I (tr S i) (x i) (j i) (τ i)) := by
  have a := h.access hj hb
  have r := h.cheap.fst.fst
  unfold request
  refine Cheap.pair ?_ (Cheap.pair ?_ (Cheap.pair ?_ ?_))
  · simp only [Bool.cond_eq_ite]
    exact .ite (a.remote.eq (.const true)) .one (Cheap.one.neg)
  · exact (h.mass.pair (a.scale.pair (r.fst.pair (a.inv.smul r.snd.fst))) :)
  · exact ((h.time_factor.mul a.time).add ht :)
  · exact shrink_tide a.scale ((h.mesh_cheap hj hb).pair (r.snd.snd.pair .zero))

lemma finish_cheap (hj : Free S j) (hb : ∀ᶠ i in S.l, j i < count S i)
    (ht : Cheap S τ) (hs : ∀ᶠ i in S.l, ‖τ i‖ ≤ pow S (-16) i) :
    Cheap S (fun i => finish I (tr S i) (j i) (x i) (τ i)) := by
  have a := (h.survey.and ((S.eventually_l.mp hb).and (S.eventually_l.mp hs))).mono
    fun c z => z.1.job (j := j) (τ := τ) z.2.1 ((fam S c).b.big_of_le z.2.2)
  have hle := hb.mono fun _ hi => hi.le
  have hr := h.request_cheap hj hle ht
  have hf := hr.post_fiber_compact (f := fun _ => answer I) (a.mono fun _ z => z.1)
  refine (shrink_tide (h.access hj hle).inv hf).congr (S.eventually_l.mpr ?_)
  exact a.mono fun _ z => z.2.mono fun _ e => e.symm

/-! ## Residuals and their derivatives -/

variable {z : ι → Step D}

lemma shift_cheap (hz : Cheap S z) :
    Cheap S (fun i => shift (x i) (z i)) := by
  have a := h.cheap.fst
  have b := hz.fst
  exact ((a.fst.pair (a.snd.fst.pair (a.snd.snd.add b.fst.fst.fst))).pair
    (h.cheap.snd.add ((hz.snd.pair b.fst.snd).pair b.snd)) :)

lemma shifted (hz : Cheap S z) (hs : ∀ᶠ i in S.l, ‖z i‖ ≤ pow S (-16) i) :
    Cursor S (fun i => shift (x i) (z i)) :=
  { h with
    cheap := h.shift_cheap hz
    probe := (h.probe.and (S.eventually_l.mp hs)).mono fun c a =>
      a.1.shift ((fam S c).b.e_const ((fam S c).b.big_of_le a.2)) }

lemma reset : Cursor S (fun i => ref (x i)) :=
  { h with
    cheap := (Cheap.zero.pair h.cheap.fst.snd).pair h.cheap.snd
    probe := h.probe.mono fun _ z => z.ref }

lemma finish_dt (hj : Free S j) (hb : ∀ᶠ i in S.l, j i < count S i)
    (hz : Cheap S z) (hs : ∀ᶠ i in S.l, ‖z i‖ ≤ pow S (-16) i) :
    Cheap S (fun i => finish I (tr S i) (j i) (x i) (dt (z i))) :=
  h.finish_cheap hj hb hz.fst.fst.fst.snd (hs.mono fun _ hi =>
    (max_le_iff.mp (max_le_iff.mp (max_le_iff.mp (max_le_iff.mp hi).1).1).1).2)

lemma residual (hj : Free S j) (hb : ∀ᶠ i in S.l, j i < count S i)
    (hz : Cheap S z) (hs : ∀ᶠ i in S.l, ‖z i‖ ≤ pow S (-16) i) :
    Cheap S (fun i => (prob I (tr S i)).residual (j i) (x i) (z i)) :=
  (((h.shifted hz hs).mesh_cheap hj.succ hb).sub
    (h.finish_dt hj hb hz hs).fst :)

lemma jac (hj : Free S j) (hb : ∀ᶠ i in S.l, j i < count S i) :
    Cheap S (fun i => (prob I (tr S i)).jac (j i) (x i)) := by
  -- Spend one power taking the fiberwise estimate to the total filter.
  have he : AEst S.l (fun _ => 0) (pow S (-17))
      (fun i => (prob I (tr S i)).residual (j i) (x i)) (pow S 3) :=
    Late.aEst_of_fiber (r := pow S (-16)) (w := pow S 2)
      ((h.survey.and (S.eventually_l.mp hb)).mono fun _ a => a.1.residual a.2)
      (.of_forall (pow_pos _ _))
      (.of_forall fun c => (fam S c).b.little (by decide))
      (.of_forall fun c => (fam S c).b.little (by decide))
  refine Cheap.zero.fderiv he ⟨_, h.lower_pow _⟩ (h.moderate_pow _) (-1) ?_
  intro y hy hb'
  simp only [dist_zero_right] at hb'
  exact h.residual hj hb hy ((hb'.and (h.lower_pow _)).mono fun _ a => a.1.trans a.2)

lemma inverse (hj : Free S j) (hb : ∀ᶠ i in S.l, j i < count S i) :
    Cheap S (fun i => ((prob I (tr S i)).jac (j i) (ref (x i))).inverse) := by
  have e : ∀ᶠ i in S.l, let J := (prob I (tr S i)).jac (j i) (ref (x i))
      J.IsInvertible ∧ ‖J.inverse‖ ≤ pow S 173 i :=
    S.eventually_l.mpr ((h.survey.and (S.eventually_l.mp hb)).mono fun _ a => a.1.inverse a.2)
  exact (h.reset.jac hj hb).clm_inverse (e.mono fun _ a => a.1)
    ((h.moderate_pow _).of_le (e.mono fun _ a => a.2))

/-! ## A sweep on an accessible vector -/

open Newton

variable {v : ι → Vec D}

/-- Work on the context of an added index below the count, equipped
with its own (free) index operand. -/
def Reads (S : Late (Case I γ) ι) (v : ι → Vec D) :=
  Cheap (S.index (count S)) (fun z => v z.1 z.2)

def SmallTape (S : Late (Case I γ) ι) (v : ι → Vec D) :=
  ∀ᶠ i in S.l, ‖v i‖ ≤ pow S (-18) i

lemma shifted_tape (hb : ∀ᶠ i in S.l, j i ≤ count S i)
    (hs : SmallTape S v)
    (hv : Cheap S (fun i => ∑ k ∈ Finset.range (j i), v i k)) :
    Cursor S (fun i => along (x i) (v i) (j i)) :=
  { h with
    cheap := h.shift_cheap (hv.congr (.of_forall fun _ => (prefixMap_apply ..).symm))
    probe := (h.probe.and ((S.eventually_l.mp hs).and (S.eventually_l.mp hb))).mono fun c a =>
      a.1.along ((fam S c).b.e_const ((fam S c).b.big_of_le a.2.1)) a.2.2 }

local notation "Sidx" => S.index (count S)

lemma idx : Free Sidx Prod.snd := .idx h.count_short.moderate

lemma at_steps (hv : Reads S v) (hs : SmallTape S v) :
    Cursor Sidx (fun z => along (x z.1) (v z.1) z.2) := by
  refine (h.index _).shifted_tape ?_ ?_ ?_
  · exact Late.mem_index.mono fun _ hi => hi.le
  · exact (Late.Ext.index S _).tendsto.eventually hs
  · have a := Cheap.prefix_sums (x := fun i j => v i j) h.count_short hv
    have e : (S.index (fun i => count S i + 1)).Ext Sidx (fun z => (z.1, z.2)) :=
      (Late.Ext.index S _).of_index h.idx h.count_short.idx.moderate
        (Late.mem_index.mono fun _ hi => Nat.lt_succ_of_lt hi)
    exact a.lift e

omit h in
lemma small_coord (hs : SmallTape S v) : ∀ᶠ z in (Sidx).l, ‖v z.1 z.2‖ ≤ pow Sidx (-16) z :=
  S.eventually_index.mpr (hs.mono fun i hi j _ =>
    (tape_bound _ _).trans (hi.trans
      (zpow_le_zpow_right₀ (one_le_T _ _) (by decide : (-18 : ℤ) ≤ -16))))

omit h in
lemma sweep_eq (I : D.Idx) (t : Track D.d) (a : D.Args) (w : Vec D)
    (j : ℕ) (hj : j < t.steps.count) :
    (prob I t).sweep (ref a) a w j =
      w j - ((prob I t).jac j (ref a)).inverse
        ((prob I t).residual j (along a w j) (w j)) := by
  rw [(prob I t).sweep_apply _ _ _ j hj, Problem.update, along, shift_eq,
    show (prob I t).step = inc D from rfl]

lemma sweep (hv : Reads S v) (hs : SmallTape S v) :
    Reads S (fun i => (prob I (tr S i)).sweep (ref (x i)) (x i) (v i)) := by
  have hb : ∀ᶠ z in (Sidx).l, z.2 < count Sidx z := Late.mem_index
  have r := (h.at_steps hv hs).residual h.idx hb hv (small_coord hs)
  have k := (h.index _).inverse h.idx hb
  refine (Cheap.sub hv (k.clm_apply r)).congr (hb.mono ?_)
  intro z hj
  exact (sweep_eq I (tr Sidx z) _ _ _ hj).symm

/-! ## Picard limit -/

def roundFn (S : Late (Case I γ) ι) (x : ι → D.Args) (i : ι) :=
  (prob I (tr S i)).sweep (ref (x i)) (x i)

def FastGain (S : Late (Case I γ) ι) (x : ι → D.Args) : Prop :=
  ∀ᶠ i in S.l, Solved (roundFn S x i) (pow S (-18) i) (S.L i ^ (-γ))

lemma fastGain
    (a : ∀ᶠ c in S.outer, Tiny I (fam S c) c.q (fun i (_ : ℝ) => x i)) : FastGain S x := by
  refine S.eventually_l.mpr (a.mono fun c hc => ?_)
  filter_upwards [(h.api.test hc).center, S.proj_ok c] with i hi he
  have g : Solved (roundFn S x i) (pow S (-(2 * c.q)) i) (pow S (-c.q + 1) i) :=
    hi.self_of_nhds.solved
  have hq : pow S (-c.q + 1) i ≤ S.L i ^ (-γ) := by
    rw [pow_eq, he, Int.cast_add, Int.cast_neg, Int.cast_one,
      add_comm _ (1 : ℝ), ← sub_eq_add_neg, ← neg_sub, neg_mul]
    exact S.pow_mono i (neg_le_neg c.gain)
  have hr : pow S (-(2 * c.q)) i ≤ pow S (-18) i :=
    (fam S c).b.le (by have := c.big; omega) i
  exact ⟨g.fixed, g.tendsto, fun n => (g.iter n).trans hr,
    fun n => (g.error n).trans (pow_le_pow_left₀ (pow_pos ..).le hq n),
    g.bound.trans hr⟩

lemma iterates (hg : FastGain S x) (n : ℕ) :
    Reads S (fun i => (roundFn S x i)^[n] 0) := by
  induction n with
  | zero => exact (Cheap.zero : Cheap Sidx (fun _ => (0 : Step D)))
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact h.sweep ih (hg.mono fun _ hi => hi.iter n)

omit h in
lemma coord_error [NormedAddCommGroup E] {f : Tape E → Tape E} {a q : ℝ}
    (h : Solved f a q) (n j : ℕ) :
    dist ((f^[n] 0) j) ((solution f) j) ≤ q ^ n := by
  simpa only [NNReal.coe_one, one_mul] using
    (lp.lipschitzWith_one_eval ⊤ j).dist_le_mul_of_le (h.error n)

lemma limit (hg : FastGain S x) (hp : 0 < γ) :
    Reads S (fun i => solve I (tr S i) (x i)) := by
  refine Cheap.of_approx fun p => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt (p / γ)
  refine ⟨_, h.iterates hg n, S.eventually_index.mpr (hg.mono fun i hi j _ => ?_)⟩
  rw [dist_comm]
  have he : (S.L i ^ (-γ)) ^ n ≤ S.L i ^ (-p) := by
    rw [← Real.rpow_mul_natCast (S.L_pos i).le, neg_mul, mul_comm]
    exact S.pow_mono i (neg_le_neg ((div_lt_iff₀ hp).mp hn).le)
  exact ((coord_error hi n j).trans he :)

lemma result (hg : FastGain S x) (hp : 0 < γ) :
    Cheap S (fun i => (F I (tr S i) (x i), G I (tr S i) (x i))) := by
  let v i := solve I (tr S i) (x i)
  have hv : Reads S v := h.limit hg hp
  have hs : SmallTape S v := hg.mono fun _ hi => hi.bound
  apply Cheap.pair
  · have ht : Cursor S (fun i => along (x i) (v i) (count S i)) :=
      h.shifted_tape (.of_forall fun _ => le_rfl) hs (Cheap.sum_range h.count_free h.count_short hv)
    exact (ht.comparison.snd :)
  · unfold G
    refine Cheap.sum_range h.count_free h.count_short ?_
    have hb : ∀ᶠ z in (Sidx).l, z.2 < count Sidx z := Late.mem_index
    have a := (h.at_steps hv hs).finish_dt h.idx hb hv (small_coord hs)
    exact (a.snd.snd.neg :)

end Cursor

/-! ## From probes to prediction

First a quantitative sensitivity estimate. -/

lemma sensitivity [FastBox E] [FastBox H]
    {b : Batch ι} {m k : ℤ} {a : ι → E} {f : ι → E → H}
    (h : b.Est k (fun i z => f i (a i + b.p m i • z))) :
    ∀ᶠ i in b.l, ∀ y, dist (a i) y ≤ b.p (m - 1) i →
      ‖f i y‖ ≤ b.p (k + 1) i ∧
      dist (f i (a i)) (f i y) ≤ b.p (k + 1 - m) i * dist (a i) y := by
  have he : AEst b.l a (b.p m) f (b.p k) := .of_rescale (.of_forall (b.pos _)) h
  have hw : m - 1 < m := sub_lt_self _ one_pos
  have ht : k < k + 1 := lt_add_one _
  obtain ⟨_, hd, C, _, hb⟩ := he.bound
  obtain ⟨_, hd', C', _, hl⟩ := he.mov.lip
  filter_upwards [hb, hl, b.absorb_small hd hw, b.absorb_small hd' hw,
      b.absorb_const C ht, b.absorb_const C' ht] with i hb hl hr hr' hs hs'
  intro y hy
  rw [abs_of_pos (b.pos _ _)] at hb hl
  refine ⟨(hb.bound y ((dist_comm ..).trans_le hy |>.trans_lt hr)).trans hs.le, ?_⟩
  refine (hl _ (Metric.mem_ball_self (mul_pos hd' (b.pos ..))) _
    (((dist_comm ..).trans_le hy).trans_lt hr')).trans ?_
  rw [b.p_sub]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hs'.le (b.pos ..).le) dist_nonneg

namespace Case

variable (c : Case I γ)

lemma slack {m : ℤ} (h : m ≤ 2 * (4 * c.q)) : (m : ℝ) * c.v ≤ 2 := by
  have he : (m : ℝ) ≤ 2 * (4 * c.q : ℝ) := by exact_mod_cast h
  refine (mul_le_mul_of_nonneg_right he c.pos.le).trans ?_
  rw [mul_assoc]
  exact mul_le_of_le_one_right zero_le_two c.budget

lemma radius (n : ℕ) :
    scaleL n ^ (-100 : ℝ) ≤ c.scale (-(4 * c.q) - 1) n := by
  rw [scale_eq]
  apply L_mono
  rw [← neg_add', Int.cast_neg, neg_mul]
  exact neg_le_neg ((c.slack (by have := c.big; omega)).trans (by norm_num))

def Center (n : ℕ) (x : D.Args) : Prop :=
  env x ∈ c.K ∧ ‖x.1.1‖ ≤ c.scale (-(4 * c.q)) n ∧
    x.loc I ∈ Metric.thickening (c.scale (-16) n) (c.dom n)

def outcome (n : ℕ) (x : D.Args) := (F I (c.t n) x, G I (c.t n) x)

/-- Wider for the intermediate prediction from exact inputs. -/
def buffer (n : ℕ) (_ : Unit) (x : D.Args) (y : D.Box × ℝ) : Prop :=
  (∃ z, c.Center n z ∧ dist z x ≤ scaleL n ^ (-100 : ℝ)) ∧ y = c.outcome n x

lemma estimates (api : FamilyAPI) :
    ∀ᶠ n in atTop, ∀ x, c.Center n x → ∀ y, dist x y ≤ scaleL n ^ (-100 : ℝ) →
      (‖y‖ ≤ scaleL n ^ (100 : ℝ) ∧ ‖c.outcome n y‖ ≤ scaleL n ^ (100 : ℝ)) ∧
      dist (c.outcome n x) (c.outcome n y) ≤ scaleL n ^ (100 - 1 : ℝ) * dist x y := by
  let m := -(4 * c.q)
  have := c.big
  have h₁ (n) : c.scale (100 + 1) n ≤ scaleL n ^ (100 : ℝ) :=
    (c.scale_eq ..).trans_le (L_mono ((c.slack (by omega)).trans (by norm_num)))
  have h₂ (n) : c.scale (100 + 1 - m) n ≤ scaleL n ^ (100 - 1 : ℝ) :=
    (c.scale_eq ..).trans_le (L_mono ((c.slack (by omega)).trans (by norm_num)))
  let l := wide atTop (fun n => {x | c.Center n x})
  have hn : Tendsto Prod.fst l atTop := wide_fst
  let s := family D c.ok c.pos hn
  have h : Tiny I s c.q (fun i (_ : D.Args) => i.2) :=
    .of_point c.bounded c.big (eventually_wide.mpr (.of_forall fun _ _ h => h))
  have h' : Tiny I s c.q (fun i z => i.2 + s.b.p m i • z) := by
    refine h.jitter_add ?_
    simpa only [add_zero] using (s.b.e_id (E := D.Args)).scale m
  have t := api.test h'
  have r := (h'.toProbe.est.raise (by decide : (1 : ℤ) ≤ 100)).pair (t.f.pair t.g)
  have e := sensitivity (b := s.b) (m := m) (k := 100) (a := Prod.snd)
    (f := fun i z => (z, c.outcome i.1 z)) r
  refine (eventually_wide.mp e).mono fun n he x hx y hy => ?_
  obtain ⟨hb, hl⟩ := he x hx y (hy.trans (c.radius _))
  rw [Prod.norm_def, max_le_iff] at hb
  rw [Prod.dist_eq, max_le_iff] at hl
  dsimp only at hb hl
  exact ⟨⟨hb.1.trans (h₁ n), hb.2.trans (h₁ n)⟩,
    hl.2.trans (mul_le_mul_of_nonneg_right (h₂ n) dist_nonneg)⟩

lemma upgrade (api : FamilyAPI) {r p : ℝ} (h : PredictExact r (p + 1) c.buffer) {u}
    (hu : (4 * c.q : ℝ) * c.v ≤ u) :
    Predict r p 100 (Slot.Query u I c.K (fun n => (c.t n).move (c.dom n))
      (fun n => realize I (c.t n))) := by
  have inc {n x}
      (hx : Slot.Valid I c.K (scaleL n ^ (-u)) ((c.t n).move (c.dom n)) x) :
      c.Center n x := by
    have a : scaleL n ^ (-u) ≤ c.scale (-(4 * c.q)) n := by
      rw [scale_eq, Int.cast_neg, Int.cast_mul, Int.cast_ofNat, neg_mul]
      exact L_mono (neg_le_neg hu)
    have b : c.scale (-(4 * c.q)) n ≤ c.scale (-16) n :=
      zpow_right_mono₀ (Real.one_le_rpow (scaleL.one_le n) c.pos.le) (by have := c.big; omega)
    exact ⟨hx.env, hx.field.trans a, Metric.thickening_mono (a.trans b) _ hx.loc⟩
  refine predict_of_lipschitz h ((c.estimates api).mono ?_) ((c.estimates api).mono ?_)
  · rintro n he _ x _ ⟨hx, rfl⟩
    exact (he _ (inc hx) x ((dist_self _).trans_le
      (Real.rpow_nonneg (scaleL.pos n).le _))).1.2
  · rintro n he _ x _ y ⟨hx, rfl⟩ hy
    exact ⟨_, ⟨⟨x, inc hx, hy⟩, rfl⟩, (he _ (inc hx) _ hy).2⟩

end Case

/-! ## Buffered inputs are probes -/

lemma tiny_buffer {w : ι → Unit} {y : ι → D.Box × ℝ}
    (h : ∀ᶠ i in S.l, (S.proj i).buffer (S.n i) (w i) (x i) (y i)) :
    ∀ᶠ c in S.outer, Tiny I (fam S c) c.q (fun i (_ : ℝ) => x i) := by
  obtain ⟨z, hz⟩ := Filter.skolem.mp (h.mono fun _ a => a.1)
  refine (S.eventually_l.mp hz).mono fun c hc => ?_
  have a : Tiny I (fam S c) c.q (fun i (_ : ℝ) => z i) :=
    .of_point c.bounded c.big ((hc.and (S.proj_ok c)).mono fun i hi => by rw [← hi.2]; exact hi.1.1)
  refine a.jitter ((fam S c).b.e_const ((fam S c).b.big_of_le
    ((hc.and (S.proj_ok c)).mono fun i hi => ?_)))
  rw [← dist_eq_norm, dist_comm, ← hi.2]
  exact hi.1.2.trans (((S.proj i).radius _).trans
    ((fam S (S.proj i)).b.le (sub_le_self _ zero_le_one) i))

/-- The exact-input prediction is available at any fixed positive rate, and
to any fixed power precision, provided the track exponent is sufficiently small. -/
lemma below (api : FamilyAPI) (I : D.Idx) (hd : 0 < γ) {r : ℝ} (hr : 0 < r) (p : ℝ) :
    ∀ᶠ v in 𝓝[>] (0 : ℝ), ∀ c : Case I γ, c.v = v → PredictExact r p c.buffer := by
  let l : Filter (Case I γ) := comap Case.v (𝓝[>] 0)
  have hv : Tendsto Case.v l (𝓝[>] 0) := tendsto_comap
  suffices a : ∀ᶠ c in l, PredictExact r p c.buffer from eventually_comap.mp a
  refine eventually_predictExact hr
    ⟨_, tendsto_nat_floor_atTop.comp (tendsto_inv_nhdsGT_zero.comp hv)⟩ 100 ?_ ?_
  · refine .of_forall fun c => (c.estimates api).mono ?_
    rintro n he _ _ _ ⟨⟨_, hx, hy⟩, _⟩
    exact (he _ hx _ hy).1.1
  · intro ι S hl hrate w x y _ hx h
    have ht := tiny_buffer h
    have hc : Cursor S x :=
      ⟨api, hrate, by rw [hl]; exact hv.mono_right nhdsWithin_le_nhds,
        hx, ht.mono fun _ a => a.toProbe⟩
    exact (hc.result (hc.fastGain ht) hd).congr (h.mono fun _ hi => hi.2.symm)

/-! ## Choosing the width and splitting the hierarchy -/

lemma width {u : ℝ} (hu : 0 < u) :
    ∀ᶠ v in 𝓝[>] (0 : ℝ), ∃ q : ℤ, 1000 ≤ q ∧
      u / 8 ≤ (q - 1 : ℝ) * v ∧ (4 * q : ℝ) * v ≤ u := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (ge_mem_nhds (div_pos hu (by norm_num : (0 : ℝ) < 4000)))] with v hv he
  change 0 < v at hv
  have hm := (le_div_iff₀ (by norm_num : (0 : ℝ) < 4000)).mp he
  let z := u / 4 / v
  refine ⟨⌊z⌋, Int.le_floor.mpr ((le_div_iff₀ hv).mpr ?_), ?_, ?_⟩
  · rw [Int.cast_ofNat]
    linear_combination hm / 4
  · have hz : u / 4 ≤ (⌊z⌋ + 1 : ℝ) * v :=
      (div_le_iff₀ hv).mp (Int.lt_floor_add_one z).le
    linear_combination hz + hm / 8 + 498 * hv.le
  · linear_combination 4 * (le_div_iff₀ hv).mp (Int.floor_le z)

lemma finite_idx (D : Dim) : Finite D.Idx := by
  refine Finite.of_injective (fun i : D.Idx => (i.lab, i.visit)) ?_
  rintro ⟨_, _⟩ ⟨_, _⟩ h
  cases h
  rfl

end Predicting

/-- The estimates imply low-rate slot prediction (the probe computation
and final stability upgrade are in `Predicting`). -/
public theorem prediction (api : FamilyAPI) : Prediction := by
  intro D a b ha hb
  have := Predicting.finite_idx D
  refine eventually_all.mpr (fun I => (hierarchy_split b).mpr (.of_forall fun k => ?_))
  let u := k.lo a
  let γ := u / 8
  have hu : 0 < u := k.lo_pos a
  have hd : 0 < γ := div_pos hu (by norm_num)
  have hv : Tendsto (fun l => l.lo b) hierarchy (𝓝[>] 0) := by
    simp only [Knobs.lo_eq_inv]
    exact tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_knob_hi b)
  have h := Predicting.below api I hd (k.lo_pos 28500) (k.hi 28500 + 1)
  filter_upwards [hv.eventually (Predicting.width hu), hv.eventually h] with l hq he
  obtain ⟨q, hq, hg, hm⟩ := hq
  have e₁ : (hybrid b k l).lo b = l.lo b := by
    rw [Knobs.lo, Knobs.loq, Knobs.hiq, hybrid_ge le_rfl]; rfl
  have e₂ {j} (hj : j < b) : (hybrid b k l).lo j = k.lo j := by
    rw [Knobs.lo, Knobs.loq, Knobs.hiq, hybrid_lt hj]; rfl
  have e₃ : (hybrid b k l).hi 28500 = k.hi 28500 := by
    rw [Knobs.hi, Knobs.hiq, hybrid_lt (ha.trans hb)]; rfl
  rw [e₁, e₂ hb, e₂ (ha.trans hb), e₃]
  intro t dom ht K hK
  let c : Predicting.Case I γ := {
    v := l.lo b
    q := q
    t := t
    dom := dom
    K := K
    pos := l.lo_pos b
    big := hq
    gain := hg
    budget := hm.trans (k.lo_le_one a)
    ok := ht
    bounded := hK }
  exact c.upgrade api (he c rfl) hm

end OAI.MathematicalPhysics.NewtonianGravity.Three.Compact.Shoot
