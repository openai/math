module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Build.Cert
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Merger.Worker
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Panel.Stamp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.RunContinuity
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Launch.Gauge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchSuccess
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchWideAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Star.Bloom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Star.SkyAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Last.MainAgenda
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Threshold
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Launch.Lift
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDESobolevBridge

/-!
# Extracting a singular seed

Reflecting experiment; cf. ADk.

This file is at the seam where we use a further application of the
asymptotically flat argument after calibration and stride choice,
to obtain the *persistent* core.

* Definitions `coreKit` etc. keep track of which cores are
  certified for reuse in a spacetime.
* `mold` gives a fixed-row prescription for these singular cores.
  With later success guaranteed (for *all* choices) it gives a
  stability property (`sequential`), around each choice.
  This is the crucial use of **lower** hemicontinuity of fold repair.
  At the beginning of the file we do the topology argument to lift
  this to persistence as specified in our API.
* Launches. We show how to run the argument with any choices
  (parameter `Probe`). We then settle on a single late row, at
  which we know about every choice in a neighborhood. We also use
  a launch at rest (the static-end centers as inputs): for this
  particular choice we have secured the asymptotically flat results.
  Also that the resulting seed data, in the station presentation
  (constant length rescaling and smooth relabeling understood),
  even serve as a center in the flat-data construction. See
  `CampOK`, `Victory` and the use of `Last.Agenda`. We needn't
  identify choices of continuation for the two statements.

See `Victory`: then `Star.API` follows by calibration with this
as the desired conclusion (at target order raised for the
asymptotically flat argument).

## Persistence

Topology argument for later use.
We set up a strength of the stability conclusion for an individual
late row sufficient to form an `Offer`.

We assume we are in a fixed neighborhood (in one finite-order ball) of
inputs to that row; all responses to inputs in that neighborhood are
successful. Our assumption of stability concerns which responses
are available for a **sequence** of such inputs, convergent up to a
particular finite order on the open disk, in the sense of
`TendsCAt`. It gives convergence of

* the exit section (as a function of angle),
* fold data at least on an intermediate annulus.

We then lift stability of the response to the filters needed in
`Core`. For this we use an ε-δ test on slightly smaller compact sets,
and make choices of responses meeting it to improving precision.
We also use that beyond a radius within our disk the data on the fold
are the unchanged launch data; there we don't need to retain any
extra collar for the stability test on outputs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Star

set_option autoImplicit false
noncomputable section

open SmoothBranching.Extensions

open PDE _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise

/-! ## Neighborhoods of inputs -/

def launchDisk : Set (V 3) := {x | rad x ≤ 0.14}

structure Ball (j : ℕ) (u₀ u : Inp) (ε : ℝ) : Prop where
  lam : |u.lam - u₀.lam| ≤ ε
  data : CBall j launchDisk (u.d - u₀.d) ε

def pool (j : ℕ) (u₀ : Inp) (δ : ℝ) : Set Inp :=
  {u | u.Valid ∧ ∃ ε < δ, Ball j u₀ u ε}

section

variable {ι : Type} {l : Filter ι} {j : ℕ} {u₀ v : Inp}

lemma cast_le_infty (n : ℕ) : (n : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

lemma Ball.mono {ε δ : ℝ} (h : Ball j u₀ v ε) (he : ε ≤ δ) :
    Ball j u₀ v δ :=
  ⟨h.lam.trans he, h.data.mono he⟩

lemma Ball.trans {w : Inp} {ε δ : ℝ} (h : Ball j u₀ v ε) (h' : Ball j v w δ) :
    Ball j u₀ w (δ + ε) := by
  refine ⟨(abs_sub_le _ _ _).trans (add_le_add h'.lam h.lam), ?_⟩
  simpa only [sub_add_sub_cancel] using h'.data.add h.data

lemma mem_pool {δ : ℝ} (hp : 0 < δ) (h : u₀.Valid) : u₀ ∈ pool j u₀ δ :=
  ⟨h, 0, hp, by simp, by rw [sub_self]; exact CBall.zero⟩

lemma Inp.Tends.shrinks {u : ι → Inp} (h : Tends l u u₀) (j : ℕ) :
    Shrinks (Ball j u₀) l u := by
  have h' : TendsCOn ∞ l (fun i => (u i).d) u₀.d launchDisk := h.data
  intro ε hp
  filter_upwards [Metric.tendsto_nhds.mp h.lam ε hp,
    h'.shrinks_cBall_sub (cast_le_infty j) (isCompact_rad_le _) ε hp] with i hi hdi
  exact ⟨by simpa [Real.dist_eq] using hi.le, hdi⟩

lemma Inp.Tends.pool {u : ι → Inp} {δ : ℝ} (h : Tends l u v)
    (h₀ : v ∈ pool j u₀ δ) (hv : ∀ᶠ i in l, (u i).Valid) :
    ∀ᶠ i in l, u i ∈ pool j u₀ δ := by
  obtain ⟨-, ε, he, hb⟩ := h₀
  obtain ⟨e', hep, he'⟩ := exists_between (sub_pos.mpr he)
  filter_upwards [hv, h.shrinks j e' hep] with i hi hi'
  exact ⟨hi, _, lt_sub_iff_add_lt.mp he', hb.trans hi'⟩

lemma tendsCAt_of_shrinks {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f₀ : E → F} {f : ι → E → F} {D : Set E} {x : E}
    (h : Shrinks (CBall j D) l (fun i => f i - f₀))
    (hx : D ∈ 𝓝 x) (hf : ContDiffAt ℝ j f₀ x) :
    TendsCAt j l f f₀ x := by
  have : TendsCAt j l (fun i => (f i - f₀) + f₀) (0 + f₀) x :=
    (h.cBall_tendsCAt hx).add hf.tendsCAt
  simpa only [sub_add_cancel, zero_add] using this

/-- Finite-order convergence of inputs on the open disk, for testing stability. -/
public structure Approach (j : ℕ) (u : ℕ → Inp) (u₀ : Inp) : Prop where
  lam : Tendsto (fun i => (u i).lam) atTop (𝓝 u₀.lam)
  data : ∀ x, rad x < 0.14 → TendsCAt j atTop (fun i => (u i).d) u₀.d x

lemma converges {u : ℕ → Inp} (h : Shrinks (Ball j u₀) atTop u) (hv : u₀.Valid) :
    Approach j u u₀ := by
  constructor
  · refine Metric.nhds_basis_closedBall.tendsto_right_iff.mpr fun ε hp =>
      (h ε hp).mono fun i hi => ?_
    simpa only [Metric.mem_closedBall, Real.dist_eq] using hi.lam
  · intro x hx
    apply tendsCAt_of_shrinks (D := launchDisk)
    · exact fun ε hp => (h ε hp).mono fun i hi => hi.data
    · exact continuous_rad.continuousAt (ge_mem_nhds hx)
    · exact (hv.smooth hx.le).self_of_nhds.of_le (cast_le_infty _)

lemma stable {α : Type} (f : α → Inp) (U : α → Prop) (P : α → Prop) (hv : u₀.Valid)
    (h : ∀ a : ℕ → α, (∀ i, U (a i)) → Approach j (f ∘ a) u₀ → ∀ᶠ i in atTop, P (a i)) :
    ∃ δ > 0, ∀ x, U x → Ball j u₀ (f x) δ → P x := by
  by_contra! hf
  obtain ⟨b, -, hb, hb'⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose a hu hd hno using fun i => hf (b i) (hb i)
  have shrink : Shrinks (Ball j u₀) atTop (f ∘ a) := fun η he =>
    (hb'.eventually (ge_mem_nhds he)).mono fun i hi => (hd i).mono hi
  obtain ⟨i, hi⟩ := (h a hu (converges shrink hv)).exists
  exact hno i hi

/-- If a test passes eventually whenever inputs approach the sample's,
thin to an input neighborhood where all replies pass. -/
public lemma Offer.Valid.thin [CoreKit] [CoreClean] {o : Offer} (ho : o.Valid j)
    (P : Core → Prop)
    (h : ∀ c : ℕ → Core, (∀ i, o.reply (c i)) →
      Approach j (fun i => (c i).toInp) o.sample.toInp → ∀ᶠ i in atTop, P (c i)) :
    ∃ o' : Offer, o'.Valid j ∧ o'.sample = o.sample ∧ ∀ c, o'.reply c → o.reply c ∧ P c := by
  have hv := (CoreClean.clean (ho.good ho.sample)).input
  obtain ⟨δ, hd, passes⟩ := stable Core.toInp o.reply P hv h
  let U := pool j o.sample.toInp δ
  refine ⟨⟨o.sample, fun c => o.reply c ∧ c.toInp ∈ U⟩, ?_, rfl, ?_⟩
  · refine ⟨⟨ho.sample, mem_pool hd hv⟩, ho.zero, fun h => ho.good h.1, ?_⟩
    rintro ι l c ⟨hc, hmem⟩ u hl hu ht
    obtain ⟨d, hev, hd⟩ := ho.perturb hc hl hu ht
    refine ⟨d, ?_, hd⟩
    filter_upwards [hev, ht.pool hmem hu] with i hi hi'
    exact ⟨⟨hi.1, hi.2.symm ▸ hi'⟩, hi.2⟩
  · rintro c ⟨hc, -, ε, he, hb⟩
    exact ⟨hc, passes c hc (hb.mono he.le)⟩

end

/-! ## Readout test on a compact shell -/

def shell : Set (V 3) :=
  {x | rad x ∈ Icc 0.08 0.13}

lemma clock_base {x : V 3} (h : 0.08 ≤ rad x) :
    -75 < World.radClock x := by
  rw [← not_le, World.radClock_le_iff le_rfl, not_le]
  refine lt_of_lt_of_le ?_ h
  rw [World.radiusAt, World.rim, neg_div, Real.exp_neg, ← div_eq_mul_inv,
    div_lt_iff₀ (Real.exp_pos _)]
  linarith only [Real.add_one_le_exp (75 / 100)]

lemma clock_outer {x : V 3} (h : 0.126 ≤ rad x) :
    1 / 4 < World.radClock x := by
  rw [← not_le, World.radClock_le_iff (by norm_num), not_le]
  refine lt_of_lt_of_le ?_ h
  rw [World.radiusAt, World.rim]
  linarith only [Real.exp_bound_div_one_sub_of_interval
    (x := (1 / 4) / 100) (by norm_num) (by norm_num)]

lemma Clean.outer {r : ℕ} {c : Core} (h : Clean r c)
    {x : V 3} (hx : 0.126 ≤ rad x) :
    c.fold =ᶠ[𝓝 x] c.d :=
  (World.continuous_radClock.continuousAt.eventually (lt_mem_nhds (clock_outer hx))).mono
    (fun _ => h.leg)

def band : Set (V 3) :=
  {x | rad x ∈ Icc 0.5 2}

structure Test (r : ℕ) (c₀ c : Core) (ε : ℝ) : Prop where
  margin : c.b = c₀.b
  sec : CBall r band (c.sec - c₀.sec) ε
  fold : CBall r shell (c.fold - c₀.fold) ε

section

variable {ι : Type} {l : Filter ι} {r : ℕ} {c₀ : Core} {c : ι → Core}

lemma Test.mono {d : Core} {ε δ : ℝ} (h : Test r c₀ d ε) (he : ε ≤ δ) :
    Test r c₀ d δ :=
  ⟨h.margin, h.sec.mono he, h.fold.mono he⟩

lemma shrinks_of
    (hb : ∀ᶠ i in l, (c i).b = c₀.b)
    (hs : ∀ x : V 3, x ≠ 0 → TendsCAt r l (fun i => (c i).sec) c₀.sec x)
    (hf : TendsCOn r l (fun i => (c i).fold) c₀.fold shell) :
    Shrinks (Test r c₀) l c := by
  have cmp (r s : ℝ) : IsCompact {x : V 3 | rad x ∈ Icc r s} :=
    (isCompact_rad_le _).inter_left (isClosed_le continuous_const continuous_rad)
  have hs : TendsCOn r l (fun i => (c i).sec) c₀.sec band := by
    intro x hx
    refine hs x ?_
    rintro rfl
    exact absurd hx.1 (by norm_num [rad_zero])
  intro ε he
  filter_upwards [hb, hs.shrinks_cBall_sub le_rfl (cmp _ _) ε he,
    hf.shrinks_cBall_sub le_rfl (cmp _ _) ε he]
    with i hb' hs' hf'
  exact ⟨hb', hs', hf'⟩

lemma readout
    (h : Shrinks (Test r c₀) l c)
    {u : ι → Inp}
    (hu : Inp.Tends l u c₀.toInp)
    (h₀ : Clean r c₀)
    (hc : ∀ᶠ i in l, Clean r (c i) ∧ (c i).toInp = u i) :
    Core.Tends r l c c₀ where
  margin := (h 1 zero_lt_one).mono fun _ hi => hi.margin
  sec {x} hx := by
    have ha : rad (angle x) ∈ Ioo 0.5 2 := by norm_num [rad_angle]
    have hn : angle x ≠ 0 := fun hn => by
      rw [hn, rad_zero] at ha
      norm_num at ha
    have hθ : TendsCAt r l (fun i => (c i).sec) c₀.sec (angle x) := by
      apply tendsCAt_of_shrinks (D := band)
      · exact fun ε he => (h ε he).mono fun _ hi => hi.sec
      · exact continuous_rad.continuousAt (Icc_mem_nhds ha.1 ha.2)
      · exact (h₀.sec_cd hn).of_le (Nat.cast_le.mpr (Nat.le_succ _))
    have hx' : ContDiffAt ℝ r angle x := contDiffAt_angle hx
    simpa only [Core.sec_angle] using hx'.tendsCAt.andThen hθ
  fold {z} hz := by
    by_cases hi : rad z < 0.13
    · apply tendsCAt_of_shrinks (D := shell)
      · exact fun ε he => (h ε he).mono fun _ hi' => hi'.fold
      · exact continuous_rad.continuousAt
          (Icc_mem_nhds ((h₀.section_lb _).trans_le hz.1) hi)
      · exact h₀.regular hz

    · have ho : 0.126 < rad z := lt_of_lt_of_le (by norm_num) (not_lt.mp hi)
      refine ((hu.data z hz.2).of_le (cast_le_infty _)).congr ?_ (h₀.outer ho.le).symm
      filter_upwards [tendsto_fst.eventually hc,
        tendsto_snd.eventually (continuous_rad.continuousAt.eventually (lt_mem_nhds ho))]
        with p hp hp'
      rw [← hp.2]
      exact (hp.1.leg (clock_outer hp'.le)).symm

end

/-! ## Selection from sequential stability -/

/-- Fixed-row stability test around a given core. -/
def Sequential
    (r : ℕ) (reply : Core → Prop) (U : Set Inp) (c₀ : Core) : Prop :=
  ∀ {u : ℕ → Inp}, (∀ i, u i ∈ U) →
    Approach r u c₀.toInp →
    ∃ c : ℕ → Core, (∀ i, reply (c i) ∧ (c i).toInp = u i ∧ (c i).b = c₀.b) ∧
      (∀ x : V 3, x ≠ 0 → TendsCAt r atTop (fun i => (c i).sec) c₀.sec x) ∧
      TendsCOn r atTop (fun i => (c i).fold) c₀.fold shell

section

variable {r : ℕ} {c₀ : Core} {reply : Core → Prop} {U : Set Inp}

lemma test_stable (h : Sequential r reply U c₀) (hv : c₀.toInp.Valid)
    (ε : ℝ) (hp : 0 < ε) :
    ∃ δ > 0, ∀ u ∈ U, Ball r c₀.toInp u δ →
      ∃ c : Core, (reply c ∧ c.toInp = u) ∧ Test r c₀ c ε := by
  apply stable id (· ∈ U) _ hv
  intro u hu ht
  obtain ⟨c, hc, hs, ht⟩ := h hu ht
  have shrink := shrinks_of (.of_forall fun i => (hc i).2.2) hs ht
  exact (shrink ε hp).mono fun i hi => ⟨_, ⟨(hc i).1, (hc i).2.1⟩, hi⟩

variable {ι : Type} {l : Filter ι}

lemma improve
    (hl : ∃ f : ι → ℕ, Tendsto f l atTop)
    {P : ι → Core → Prop}
    (h : ∀ ε > 0, ∀ᶠ i in l, ∃ c, P i c ∧ Test r c₀ c ε) :
    ∃ c : ι → Core, (∀ᶠ i in l, P i (c i)) ∧ Shrinks (Test r c₀) l c := by
  classical
  obtain ⟨b, dec, hb, ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  obtain ⟨f, hf⟩ := hl
  let goal i n := ∃ c, P i c ∧ Test r c₀ c (b n)
  let j i := Nat.findGreatest (goal i) (f i)
  let c i := Classical.epsilon fun d => P i d ∧ Test r c₀ d (b (j i))
  have hc n : ∀ᶠ i in l, P i (c i) ∧ Test r c₀ (c i) (b n) := by
    filter_upwards [hf.eventually (eventually_ge_atTop n), h _ (hb n)] with i hfi hi
    have hi : goal i n := hi
    have hji : goal i (j i) := Nat.findGreatest_spec hfi hi
    have hn : n ≤ j i := Nat.le_findGreatest hfi hi
    obtain ⟨hc, htest⟩ := Classical.epsilon_spec hji
    exact ⟨hc, htest.mono (dec.antitone hn)⟩
  refine ⟨c, (hc 0).mono (fun _ => And.left), fun ε he => ?_⟩
  obtain ⟨n, hn⟩ := (ht.eventually (ge_mem_nhds he)).exists
  exact (hc n).mono fun _ hi => hi.2.mono hn

/-- Lift the fixed-row stability test. -/
lemma Sequential.perturb (h : Sequential r reply U c₀)
    (h₀ : Clean r c₀) (hc : ∀ d, reply d → Clean r d)
    {u : ι → Inp} (hl : ∃ f : ι → ℕ, Tendsto f l atTop)
    (hu : ∀ᶠ i in l, u i ∈ U)
    (ht : Inp.Tends l u c₀.toInp) :
    ∃ c : ι → Core,
      (∀ᶠ i in l, reply (c i) ∧ (c i).toInp = u i) ∧
      Core.Tends r l c c₀ := by
  have hev ε (he : 0 < ε) :
      ∀ᶠ i in l, ∃ c : Core, (reply c ∧ c.toInp = u i) ∧ Test r c₀ c ε := by
    obtain ⟨δ, hp, hall⟩ := test_stable h h₀.input ε he
    filter_upwards [hu, ht.shrinks r δ hp] with i hi hb
    exact hall (u i) hi hb
  obtain ⟨c, hev, hs⟩ := improve hl hev
  exact ⟨c, hev, readout hs ht h₀ (hev.mono fun i hi => ⟨hc _ hi.1, hi.2⟩)⟩

end

/-! ## Certificates on a run -/

/-- All certificates needed for reinserting a singular core,
apart from the program-dependent `Performs`. -/
@[instance_reducible, expose] public def coreKit : CoreKit where
  good r c := Clean r c ∧ Build.Cert r c ∧ Bloom c

section

attribute [local instance] coreKit

public theorem coreClean : @CoreClean coreKit := ⟨fun h => h.1⟩
public theorem coreBuild : @Build.FromKit coreKit := ⟨fun h => h.2.1⟩
public theorem coreBloom : @CoreBloom coreKit := ⟨fun h => h.2.2⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Star.coreKit SmoothBranching.ADS.Star.coreClean SmoothBranching.ADS.Star.coreBuild SmoothBranching.ADS.Star.coreBloom

end

section
open World World.Panel

/-- The offer retains fold data through a fixed margin of
the section. `z` is in launch/mark coordinates here;
compare this margin to the repair guarantee in chamber coordinates. -/
lemma section_est {c : Core} {a : ℝ} {k : ℕ∞ω}
    (hb : c.b = min (a / 1000) 0.001) (ha : 0 < a)
    (h : c.h.Basic k (Iic 0)) (z : V 3) :
    0.08 < c.sec z - c.b ∧
      (c.sec z - c.b ≤ rad z →
        rad (invert z) < c.h.r (0, angle (invert z)) + a) := by
  let t := c.h.r (0, angle z)
  have ht : 0 < t := h.reg.pos (mem_Iic.mpr le_rfl) (rad_angle z)
  have htu : t < 3 / 16 := h.upper (mem_Iic.mpr le_rfl) (rad_angle z)
  -- The section itself has radius bigger than 1/12.
  have h₁ : 0.081 < c.sec z := by
    refine (lt_div_iff₀ (show 0 < 64 * t from mul_pos (by norm_num) ht)).mpr ?_
    linarith only [htu]
  have h₂ : 0.08 < c.sec z - c.b := by
    have h₃ : c.b ≤ 0.001 := hb ▸ min_le_right _ _
    linarith only [h₁, h₃]
  refine ⟨h₂, fun hz => ?_⟩
  have hr := h₂.trans_le hz
  rw [Attach.rad_invert (clock_base hr.le).le, Attach.angle_invert]
  refine (div_lt_iff₀ (by linarith only [hr])).mpr ?_
  change 1 < (t + a) * _
  have e : 64 * t * c.sec z = 1 :=
    mul_one_div_cancel (mul_pos (by norm_num) ht).ne'
  have hb' : c.b ≤ a / 1000 := hb ▸ min_le_left _ _
  have hs : c.sec z - a / 1000 ≤ rad z := (sub_le_sub_left hb' _).trans hz
  linarith only [e, mul_le_mul_of_nonneg_left hs ht.le,
    mul_lt_mul_of_pos_left hr ha, mul_lt_mul_of_pos_right htu ha, ha]

variable [SurfaceAPI] [SecondAPI] [Lor.PathTheory] [CurvatureAPI]

public lemma clean_of_stamp {c : Core} {r : ℕ} {a : ℝ} {y : Repair.Data} {s : Trim}
    (hb : c.b = min (a / 1000) 0.001) (ha : 0 < a)
    (h : c.h.Basic ((r + 1 : ℕ) : ℕ∞ω) (Iic 0))
    (hv : c.toInp.Valid)
    (hs : Stamp r a c.lam c.d c.gi c.repaired c.h y s)
    (hf : c.fold = foldData c.d c.gi (terminal y)) :
    Clean r c := by
  have est := section_est hb ha h
  have ready {z} (hz : z ∈ c.ann) : Ready c.lam ((r + 9900 : ℕ) : ℕ∞ω) c.fold z := by
    rw [hf]
    apply hs.ready (clock_base ((est z).1.trans_le hz.1).le) (fun _ => (est z).2 hz.1)
    filter_upwards [hv.smooth hz.2, hv.vac hz.2] with x cd vac
    exact ⟨cd.of_le (cast_le_infty _), vac⟩
  exact {
    input := hv
    horizon := h
    b_pos := by rw [hb]; positivity
    section_lb z := (est z).1
    regular hz := (ready hz).self_of_nhds.1.of_le (Nat.cast_le.mpr (Nat.le_add_right ..))
    vacuum hz := (ready hz).mono fun _ => And.right
    leg hz := by rw [hf]; exact foldData_leg hz
  }
end

open scoped Assembly.Merger

public class LocalInput [Run] : Prop where
  ev : ∀ᶠ n in atTop, Inp.Valid ⟨Run.lambda n, Run.d n⟩

section
open Chambers Closed World World.Panel

attribute [local instance] coreKit

/-- Eventually on the run the actual cores have all the requisite
properties. The passage certificate here authorizes *smooth* passage
on regular horizon generators as well as the high-order, uniform-margin
data we take off the fold. -/
public theorem actualGood
    [SurfaceAPI] [SecondAPI] [Lor.PathTheory] [CurvatureAPI]
    [ECore] [Run] [BaseStation] [BaseOK] [Stride] [BiGauge]
    [IField] [EField] [EmitterStart] [Helpers] [Passage] [Folds] [WideTrims]
    [LocalInput] [Merger.ETracks] [PassageOK] [Stamps]
    [EmitterGO true] [Tip.Ready] [Chatters] :
    ActualGood := by
  constructor
  have sub : Iic 0 ⊆ Iio Chambers.o :=
    fun _ hx => lt_of_le_of_lt hx o_pos
  have before {p} (hp : p ∈ eCoords) : p 0 < Chambers.o / 2 :=
    hp.1.trans_lt (half_pos o_pos)

  filter_upwards [LocalInput.ev, Merger.ETracks.reg, PassageOK.graph.valid, PassageOK.smooth,
    PassageOK.repair.vac, PassageOK.smooth_repaired, Stamps.late, EmitterGO.engine (wind := true),
    Tip.Ready.ready, Chatters.chatter] with n hv hr hg hs hrep hs' stamp he ht hc

  have hb := (hg.basic.mono sub).of_le
    (j := ((Run.r + 1 : ℕ) : ℕ∞ω)) (Nat.cast_le.mpr (by unfold Run.seamOrder; omega))
  refine ⟨clean_of_stamp rfl PassageOK.repair.pos hb hv stamp (Stamps.eq _), ?_, ⟨he, ht, hc⟩⟩

  refine {
    fills := ⟨_, _, ?_, Stamps.eq _, stamp.wider⟩
    graph := hs.mono sub
    null_ge := hg.null.mono sub
    reg_ge p _ := ⟨hr.1.contDiffAt.of_le (by
      exact_mod_cast (show 1 ≤ Merger.order Run.r by unfold Merger.order; omega)),
      .of_forall hr.2⟩
    brief := hg.brief.mono sub
    agrees := fun p hp hgap => hrep.eq (before hp) (by
      rw [Repair.Setup.depth_eq]; exact (min_le_left ..).trans hgap)
    smooth := fun _ hp => hs' _ (before hp) hp.2.1
  }

  -- Lower the panel regularity to the one used in the certificate.
  refine { stamp.fills with region := fun p hp => ?_ }
  have le : (Run.r : ℕ∞ω) + 1 ≤ ((Run.r + 9900 : ℕ) : ℕ∞ω) := by
    exact_mod_cast (show Run.r + 1 ≤ Run.r + 9900 by omega)
  exact (stamp.fills.region p hp).mono fun _ h => ⟨h.1.of_le le, h.2⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.A] attribute [instance] SmoothBranching.ADS.Star.actualGood
end

/-! ## Molding a singular core: pre-launch formulas -/

open Merger Interior World.Panel

section
variable [BaseStation] [BiGauge] [BiSeries] [Service]

def Inp.request (n : ℕ) (u : Inp) : Interior.Request :=
  Launch.request n u.d u.lam

def inside (n : ℕ) (u : Inp) : Solution :=
  Service.run n (u.request n)

def eRequest (n : ℕ) (u : Inp) : ERequest :=
  ⟨n, u.lam, (inside n u).u, (inside n u).c⟩

variable [EWorker] [AWorker] [EmitterStart] [Stride] [ECore]

/-- All fields of a core determined at launch `n`, given just the
input and repair output. In particular we don't use a launch *sequence*
to define these fields; this matters when varying the input. -/
def mold (n : ℕ) (u : Inp) (f : Repair.FoldValue) : Core where
  toInp := u
  gi := (inside n u).phys
  ge := EWorker.phys (eRequest n u)
  repaired := f.repaired
  h := AWorker.h (eRequest n u)
  fold := foldData u.d (inside n u).phys (terminal f.fold)
  b := margin
  T := Stride.T
  x := EmitterStart.x
  decay := EmitterStart.d

def reply (n : ℕ) (U : Set Inp) (c : Core) : Prop :=
  ∃ u ∈ U, ∃ f, AWorker.allows (eRequest n u) f ∧ mold n u f = c

end

lemma disk_lt {x} (hx : x ∈ inputDisk) : rad x < 0.14 :=
  lt_trans (show rad x < 0.1306 from hx) (by norm_num)

section
variable [Target] [BaseStation] [BiGauge] [BiSeries] [Service] [IZone]

/-- Dependence as the input varies, fixing launch number.
The interior solution, hence also the E request, depends continuously
on launched inputs. -/
def Responsive [Interior.Scene] (n : ℕ) : Prop :=
  ∀ {u : ℕ → Inp} {v : Inp},
    Launch.Fits n v.d v.lam → (∀ i, Launch.Fits n (u i).d (u i).lam) →
    Approach Target.r u v →
    EVary (fun i => eRequest n (u i)) (eRequest n v)

lemma responsive [Interior.Scene] [Interior.RunContinuity] [Launch.GaugeLaw] [IMargin] :
    ∀ᶠ n in atTop, Responsive n := by
  filter_upwards [Interior.RunContinuity.continuity] with n hn
  rintro u v hv hu ⟨hl, ht⟩
  have ha : (1 : ℕ∞ω) ≤ Target.r := by
    exact_mod_cast (show 1 ≤ Target.r from le_trans (by decide) Target.hr)
  have hp := fun {x} hx => Launch.GaugeLaw.request_tendsto
    (Λ' := fun i => (u i).lam) hv hx ((ht x (disk_lt hx)).of_le ha)
  obtain ⟨hi, hc⟩ := hn atTop (fun i => (u i).request n) (v.request n)
    hv.ready (.of_forall fun i => (hu i).ready) hl (fun _ hx => (hp hx).1) (fun _ hx => (hp hx).2)
  refine ⟨.of_forall (fun _ => rfl), hl, ?_, hc⟩
  exact fun {p} hp hsp => hi _ ⟨(neg_le_neg IMargin.le).trans_lt hp,
    hsp.trans (by norm_num : (0.1302 : ℝ) < 0.1304)⟩

lemma varies_gi {n : ℕ} {u : ℕ → Inp} {v : Inp}
    (h : EVary (fun i => eRequest n (u i)) (eRequest n v))
    {p : V 4} (hp : 0 ≤ p 0) (hx : rad (sp p) < 0.1302) :
    TendsCAt (Target.r + 1 : ℕ) atTop
      (fun i => (inside n (u i)).phys) (inside n v).phys p := by
  have ht : ContDiffAt ℝ (reserve Target.r) (fun q : V 4 => q 0) p := by fun_prop
  have hc := ht.tendsCAt.andThen (h.c (p 0))
  have hi := h.i ((neg_neg_of_pos IZone.pos).trans_le hp) hx
  have he := (ht.tendsCAt.neg.add hc).post (g := fun z => Real.exp (2 * z)) (by fun_prop)
  exact (he.smul hi).of_le (Nat.cast_le.mpr (by unfold reserve; omega))
end

lemma varies_sec [Target] {c : ℕ → Core} {c₀ : Core}
    (h : HVaries (fun i => (c i).h) c₀.h)
    (h₀ : Clean Target.r c₀)
    {x : V 3} (hx : x ≠ 0) :
    TendsCAt Target.r atTop (fun i => (c i).sec) c₀.sec x := by
  have ha : ContDiffAt ℝ Target.r angle x := contDiffAt_angle hx
  have hh := h.tends (rad_angle x)
  have ht : TendsCAt Target.r atTop
      (fun i y => (c i).h.r (0, angle y)) (fun y => c₀.h.r (0, angle y)) x := by
    simpa only [angle_angle] using ha.tendsCAt.andThen (hh.of_le (Nat.cast_le.mpr (by omega)))
  have hp := h₀.horizon.reg.pos (mem_Iic.mpr le_rfl) (rad_angle x)
  exact ht.post (g := fun t => 1 / (64 * t))
    (contDiffAt_const.div (contDiffAt_const.mul contDiffAt_id)
      (mul_pos (by norm_num) hp).ne')

/-! ## Carrying additional properties -/

/-- Extra properties to carry through the extraction, launch by launch.
They may depend on the launch number, but not on the probing choices.
For reflecting we will use the recording assertions here. -/
public class Payload where
  holds : ℕ → Core → Prop

section
variable [ECore] [Run] [Chambers] [EmitterStart] [Closed.Passage] [Folds]

public class ActualPayload [Payload] : Prop where
  ev : ∀ᶠ n in atTop, Payload.holds n (actual n)

/-- Also retaining the relation of horizon data to the worker:
perturbing row inputs results in continuously varied requests. -/
@[expose] public def Offer.Linked [Target] [IZone] [AWorker] (o : Offer) : Prop :=
  ∃ f : Core → ERequest,
    (∀ c, o.reply c → AWorker.good (f c) ∧ c.h = AWorker.h (f c)) ∧
    ∀ c : ℕ → Core, (∀ i, o.reply (c i)) →
      Approach Target.r (fun i => (c i).toInp) o.sample.toInp →
      EVary (f ∘ c) (f o.sample)

open scoped Assembly.Target in
/-- Persistent offers, carrying the payload. -/
public class Offers [Payload] [CoreKit] [IZone] [AWorker] : Prop where
  ev : ∀ᶠ n in atTop, ∃ o : Offer,
    o.sample = actual n ∧ o.Valid Run.r ∧ o.Linked ∧ ∀ c, o.reply c → Payload.holds n c

variable [EngineConfig] [Obs.Control]

@[instance_reducible, expose] public def performsPayload : Payload :=
  ⟨fun _ => Performs EngineConfig.fw EngineConfig.script Obs.Control.dials⟩

attribute [local instance] performsPayload
public theorem performsActualPayload [Obs.Kits] : ActualPayload :=
  ⟨Obs.Kits.have_kit⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Probe] attribute [instance] SmoothBranching.ADS.Star.performsPayload SmoothBranching.ADS.Star.performsActualPayload
end

/-! ## Sequential stability of a row -/

section

variable [Target] [CoreKit] [Interior.Scene] [BaseStation] [BiGauge] [BiSeries] [Service]
  [EWorker] [AWorker] [EmitterStart] [Stride] [ECore] [Payload]

public def Success (n : ℕ) (u : Inp) (f : Repair.FoldValue) : Prop :=
  Launch.Fits n u.d u.lam ∧
  AWorker.good (eRequest n u) ∧
  (AWorker.allows (eRequest n u) f →
    good Target.r (mold n u f) ∧
    Payload.holds n (mold n u f) ∧
    Echo Target.r u.d (inside n u).phys f.fold)

lemma sequential
    [SurfaceAPI] [SecondAPI] [Lor.PathTheory] [PDE.Ein.CauchyAPI]
    [IZone] [AWorkerOK] [CoreClean]
    {n : ℕ} {U : Set Inp} (hr : Responsive n)
    (hw : ∀ v ∈ U, ∀ f, Success n v f)
    {c₀ : Core} (h₀ : reply n U c₀) :
    Sequential Target.r (reply n U) U c₀ := by
  obtain ⟨v, hv, f, hf, rfl⟩ := h₀
  intro u hu ht
  have h := hw v hv f
  have h' i := hw _ (hu i) f
  have hav := hr h.1 (fun i => (h' i).1) ht
  have a i := (h' i).2.1
  obtain ⟨F, ha, ht'⟩ := AWorkerOK.lower h.2.1 a hav hf

  refine ⟨fun i => mold n (u i) (F i), fun i => ⟨⟨_, hu i, _, ha i, rfl⟩, rfl, rfl⟩, ?_, ?_⟩
  · exact fun _ hx =>
      varies_sec (AWorkerOK.continuous h.2.1 a hav)
        (CoreClean.clean (h.2.2 hf).1) hx
  · intro z hz
    exact (h.2.2 hf).2.2.tends
      (.of_forall fun i => ((hw _ (hu i) (F i)).2.2 (ha i)).2.2)
      ht' ht.data (fun _ => varies_gi hav) (hz.2.trans_lt (by norm_num))

end

/-! ## The launch neighborhoods -/

public class Camp where
  center : ℕ → Data
  δ : ℕ → ℝ

lemma ev_choice {α} [Nonempty α] {p : ℕ → α → Prop}
    (h : ∀ᶠ n in atTop, ∃ a, p n a) :
    ∃ f : ℕ → α, ∀ᶠ n in atTop, p n (f n) :=
  ⟨fun n => Classical.epsilon (p n), h.mono fun _ => Classical.epsilon_spec⟩

section
variable [Camp]

public def stake (n : ℕ) : Inp :=
  ⟨0, Camp.center n⟩

public def rangePool [Interior.Scene] (n : ℕ) : Set Inp :=
  pool (Interior.Scene.j0 + 1) (stake n) (Camp.δ n)

public class CampOK [Target] [LaunchBase] [BaseStation] [BiGauge] [BiSeries]
    [Interior.Scene] : Prop where
  premises : Launch.Premises Camp.center
  mem : ∀ᶠ n in atTop, stake n ∈ rangePool n
  fits : ∀ᶠ n in atTop, ∀ u ∈ rangePool n, Launch.Fits n u.d u.lam
end

section
variable [Target] [LaunchBase] [BaseStation] [BiGauge] [BiSeries]
  [Interior.Scene] [Launch.Matches] [Launch.ReadyToSplice]

public theorem camp_exists : ∃ _ : Camp, CampOK := by
  obtain ⟨c, hc, witness, h⟩ := Launch.ReadyToSplice.centers
  have hp : Launch.Premises c := ⟨hc, witness, h⟩
  obtain ⟨δ, h⟩ := ev_choice h
  let : Camp := ⟨c, δ⟩
  refine ⟨inferInstance, hp, ?_, ?_⟩
  · filter_upwards [h, hc.tail] with n hn hs
    refine mem_pool hn.1 ⟨?_, ?_⟩
    · exact fun _ => .of_forall fun _ => hs.1.cd.contDiffAt
    · exact fun _ => .of_forall fun _ => Data.vacAtΛ_zero.mpr (hs.1.vac _)

  · filter_upwards [h] with n hn u hu
    obtain ⟨hv, ε, he, hb⟩ := hu
    have hb := hb.mono he.le
    have hsub : inputDisk ⊆ launchDisk := fun _ hx => (disk_lt hx).le
    refine hn.2 (fun _ hx => (hv.smooth (hsub hx)).self_of_nhds.contDiffWithinAt)
      (fun _ hx => (hv.vac (hsub hx)).self_of_nhds) ?_ (hb.data.restrict hsub)
    change |u.lam| ≤ Camp.δ n
    simpa only [stake, sub_zero] using hb.lam

@[instance_reducible, expose] public def camp : Camp := camp_exists.choose

attribute [local instance] camp
public theorem campOK : CampOK := camp_exists.choose_spec

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Probe] attribute [instance] SmoothBranching.ADS.Star.camp SmoothBranching.ADS.Star.campOK
end

/-! ## Probing a sequence of rows

A probe selects inputs and proposes a repair for each row. The run follows
the selected inputs when they are within range, and the selected repairs
when also allowed. Thus we get all the success guarantees in post-run
certificates, e.g. `ActualGood`, whenever the choices are within bounds.
This will imply `Success`, even when *all* (approvable)
choices at the row are considered.

In the resting probe we work exactly with the centers, and can use additional
ingredients of the asymptotically flat argument.
-/

public class Probe where
  select : ℕ → Option (Inp × Repair.FoldValue)

@[instance_reducible, expose] public def rest : Probe :=
  ⟨fun _ => none⟩

public class High [Target] : Prop where
  high : 50100 ≤ Target.r

section
variable [Camp] [Interior.Scene] [Target]

open Classical in
public def drive [Probe] (n : ℕ) : Inp :=
  match Probe.select n with
  | none => stake n
  | some (u, _) => if u ∈ rangePool n then u else stake n

@[instance_reducible, expose] public def run [Probe] : Run :=
  ⟨Target.r, Target.hr, fun n => (drive n).d, fun n => (drive n).lam⟩

attribute [local instance] run

section
variable [LaunchBase] [BaseStation] [BiGauge] [BiSeries] [CampOK]

lemma drive_mem [Probe] : ∀ᶠ n in atTop, drive n ∈ rangePool n := by
  filter_upwards [CampOK.mem] with n hn
  unfold drive
  split
  · exact hn
  · split <;> assumption

public theorem localInput [Probe] : LocalInput :=
  ⟨drive_mem.mono fun _ h => h.1⟩

attribute [local instance] rest

public theorem centered [High] : Centered :=
  ⟨High.high, CampOK.premises.1⟩
end

attribute [local instance] rest

public theorem flatRun : FlatRun := ⟨fun _ => rfl⟩
end

open scoped Assembly.Target in
public theorem convergence [Run] [LaunchBase] [Centered] [RestMass] [RestTail] [WideAPI] :
    LaunchConvergence := by
  have hc := Centered.centers
  exact ⟨hc.wide ⟨_, RestTail.tail⟩ _, WideAPI.equal_tail hc.tends
    (hc.tail.mono fun _ hn => hn.2), hc.tends⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Probe] attribute [instance] SmoothBranching.ADS.Star.rest SmoothBranching.ADS.Star.run
  SmoothBranching.ADS.Star.localInput SmoothBranching.ADS.Star.centered SmoothBranching.ADS.Star.flatRun SmoothBranching.ADS.Star.convergence

variable [Interior.Scene] [Camp] [Target] [BaseStation] [BiGauge] [BiSeries] [Service]
attribute [local instance] run

public def ask [Probe] (n : ℕ) : Interior.Request := (drive n).request n

@[instance_reducible, expose] public def waveRequest [Probe] : WaveRequest :=
  ⟨ask⟩

attribute [local instance] waveRequest

omit [Service] in
public theorem waveLaunch [LaunchBase] [CampOK] [Probe] : WaveLaunch := by
  constructor
  filter_upwards [CampOK.fits, drive_mem] with n hn hm
  exact hn _ hm

lemma request_eq [Probe] [IField] [IPerformance] (n : ℕ) :
    Merger.request n = eRequest n (drive n) := by
  rw [Merger.request, IPerformance.iEq, IPerformance.cEq]
  rfl

variable [AWorker]

open Classical in
public def pick [Probe] (n : ℕ) : Repair.FoldValue :=
  let allows := AWorker.allows (eRequest n (drive n))
  match Probe.select n with
  | none => Classical.epsilon allows
  | some (_, f) => if allows f then f else Classical.epsilon allows

@[instance_reducible, expose] public def choices [Probe] : Merger.Choices :=
  ⟨pick⟩

attribute [local instance] choices

public theorem allowed [Probe] [IField] [IPerformance] [IZone] [EWorker] [AWorkerOK] [AReady] :
    Merger.Allowed := by
  constructor
  filter_upwards [AReady.often] with n hn
  rw [request_eq] at hn ⊢
  have hf := Classical.epsilon_spec (AWorkerOK.nonempty hn)
  change AWorker.allows _ (pick n)
  dsimp only [pick]
  split
  · exact hf
  · split <;> assumption

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Probe] attribute [instance] SmoothBranching.ADS.Star.waveRequest SmoothBranching.ADS.Star.waveLaunch
  SmoothBranching.ADS.Star.choices SmoothBranching.ADS.Star.allowed

open scoped Assembly.Worker

variable [EWorker] [EmitterStart] [Stride] [ECore]

section
variable [Probe] [IField] [IPerformance] [BaseOK]

omit [AWorker] [EmitterStart] [ECore] in
lemma actual_gi (n : ℕ) : Chambers.gi n = (inside n (drive n)).phys := by
  change IField.phys _ = _
  rw [IField.phys, IPerformance.iEq, IPerformance.cEq]
  rfl

variable [Folds] [WideTrims] [Stamps]

lemma actual_eq (n : ℕ) : actual n = mold n (drive n) (pick n) := by
  have hh : Closed.Passage.h n = AWorker.h (eRequest n (drive n)) := by
    rw [← request_eq]; rfl
  have he : Chambers.ge n = EWorker.phys (eRequest n (drive n)) := by
    rw [← request_eq]; rfl
  rw [actual, hh, he, Stamps.eq, actual_gi]
  rfl

lemma picked_reply [Allowed] [LaunchBase] [CampOK] :
    ∀ᶠ n in atTop, reply n (rangePool n) (actual n) := by
  filter_upwards [Allowed.often, drive_mem] with n hn hm
  rw [request_eq] at hn
  exact ⟨_, hm, _, hn, (actual_eq n).symm⟩
end

variable [CoreKit]

section
variable [Payload]

/-- What we take back from each probe: legal choices in that probe succeed. -/
public class Post [Probe] : Prop where
  ev : ∀ᶠ n in atTop, ∀ u f, Probe.select n = some (u, f) →
    u ∈ rangePool n → Success n u f

public theorem post [Probe] [IField] [IPerformance] [BaseOK]
    [Folds] [WideTrims] [Stamps] [AReady] [WaveLaunch] [ActualGood] [ActualPayload] :
    Post := by
  constructor
  filter_upwards [WaveLaunch.ok, AReady.often, ActualGood.ev, ActualPayload.ev, Stamps.late]
    with n hw ha hg hk hs u f sel mem
  have he : drive n = u := by simp [drive, sel, mem]
  subst u
  rw [request_eq] at ha
  refine ⟨hw, ha, fun hf => ?_⟩
  have hp : pick n = f := by simp [pick, sel, hf]
  subst f
  rw [← actual_eq, ← actual_gi]
  exact ⟨hg, hk, hs.echo⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Probe] attribute [instance] SmoothBranching.ADS.Star.post

/-- Achieve success for all legal choices.
This does not assert that late launches with different choices
can be realized simultaneously on any one run.
It asserts success as a predicate of an individual launch result,
which is defined independently of other launches. -/
lemma success [all : ∀ [Probe], Post] [LaunchBase] [CampOK] :
    ∀ᶠ n in atTop, ∀ u ∈ rangePool n, ∀ f, Success n u f := by
  let : Nonempty Inp := ⟨⟨0, 0⟩⟩
  let U n : Set (Inp × Repair.FoldValue) := {p | p.1 ∈ rangePool n}
  have ev : ∀ᶠ n in atTop, ∀ p ∈ U n, Success n p.1 p.2 := by
    apply Launch.all_eventually_mem
    · exact CampOK.mem.mono fun n h => ⟨(stake n, default), h⟩

    · intro z hz
      let : Probe := ⟨fun n => some (z n)⟩
      have : Post := all
      filter_upwards [hz, Post.ev] with n mem h
      exact h _ _ rfl mem
  exact ev.mono fun _ h u hu f => h (u, f) hu

/-! ## Extraction -/

attribute [local instance] rest

public theorem offers
    [SurfaceAPI] [SecondAPI] [Lor.PathTheory] [PDE.Ein.CauchyAPI]
    [LaunchBase] [CampOK]
    [IZone] [IMargin] [Launch.GaugeLaw] [Interior.RunContinuity]
    [AWorkerOK] [CoreClean]
    [all : ∀ [Probe], Post]
    [BaseOK] [IField] [IPerformance] [Folds] [WideTrims] [Stamps] [Allowed] :
    Offers := by
  constructor
  filter_upwards [success (all := @all), responsive, picked_reply] with n ok cont sample

  let o : Offer := ⟨actual n, reply n (rangePool n)⟩
  have gd {c} (h : o.reply c) : good Target.r c := by
    obtain ⟨u, hu, f, hf, rfl⟩ := h
    exact ((ok u hu f).2.2 hf).1
  have mem {c} (h : o.reply c) : c.toInp ∈ rangePool n := by
    obtain ⟨v, hv, f, hf, rfl⟩ := h
    exact hv
  have out : o.Valid Target.r := {
    sample := sample
    zero := rfl
    good := gd
    perturb := by
      intro ι l c h u hl hu ht
      exact Sequential.perturb (sequential cont ok h)
        (CoreClean.clean (gd h)) (fun _ h => CoreClean.clean (gd h))
        hl (ht.pool (mem h) hu) ht
  }

  have linked : o.Linked := by
    refine ⟨fun c => eRequest n c.toInp, ?_, ?_⟩
    · rintro _ ⟨v, hv, f, hf, rfl⟩
      exact ⟨(ok v hv f).2.1, rfl⟩
    · intro c hc ht
      have fits {d} (hd : o.reply d) := (ok _ (mem hd) default).1
      exact cont (fits out.sample) (fun i => fits (hc i)) ht
  refine ⟨o, rfl, out, linked, ?_⟩
  intro c h
  obtain ⟨u, hu, f, hf, rfl⟩ := h
  exact ((ok u hu f).2.2 hf).2.1

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Probe] attribute [instance] SmoothBranching.ADS.Star.offers
end

variable [EngineConfig] [Obs.Control]

public class Victory : Prop where
  exists_row : ∃ (row : Row) (w : Obs.Dials),
    row.Valid (Target.r - 50000) ∧ row.leg.HasCut ∧
    (∃ d, Last.Diary Target.r EngineConfig.fw EngineConfig.script w d ∧ row.leg.Transposes d) ∧
    ∀ c, row.reply c → Performs EngineConfig.fw EngineConfig.script w c

attribute [local instance] rest performsPayload

omit [Service] [EWorker] [Stride] in
/-- After calibration, take a single late launch number. Its pool
of successful choices allows perturbation from any valid reply;
one choice, at the central launch data, gives a sample with the
additional guarantees for an actual asymptotically flat example. -/
public theorem victory
    [High] [LaunchBase] [CampOK]
    [Last.Agenda]
    [Chambers] [Closed.Passage] [Folds] [IZone] [Offers] [Issuer] :
    Victory := by
  have hr := Last.Agenda.diaries _ CampOK.premises
  obtain ⟨n, ⟨⟨o, sample, ok, -, hp⟩, issue⟩, diary⟩ := ((Offers.ev.and Issuer.ev).and hr).exists
  obtain ⟨leg, mass, hv, hm, cut, transposed⟩ := issue
  rw [← sample] at hm
  exact ⟨⟨o, leg, mass⟩, Obs.Control.dials, ⟨by
    rwa [Nat.sub_add_cancel (le_trans (by decide) High.high)], hv, hm⟩,
    cut, ⟨_, diary, transposed⟩, hp⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Probe] attribute [instance] SmoothBranching.ADS.Star.victory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Star
