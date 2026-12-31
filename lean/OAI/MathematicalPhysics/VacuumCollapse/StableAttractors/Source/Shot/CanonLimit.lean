module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Shot.CanonShot
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Cv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthVariationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTapeJets
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEPeriodLimits

/-!
# Limit and secant arguments for normalized periodic slots

First, for nearby metrics and nearby marks we identify the canonical
slots by solving the aim equation locally and recovering nearby marks,
then using local uniqueness for marks and uniqueness of normalized
slots. Thus we get continuity by ordinary smooth dependence of the
shooting map.

Second, we do this at nonzero variation parameter on a fixed metric
line, using the secant theorem for recovered marks to identify the rate
variation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Shot

set_option autoImplicit false
open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

open scoped EO

open Cyl ER Ode Filter Topology Shot.Data ER.Data

lemma lift_curve {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : E → E} {x : E}
    (hf : CAt 1 f x) (hi : (fderiv ℝ f x).IsInvertible)
    {y : ℝ → E} {dy} (hy : Run 0 y (f x) dy) :
    ∃ z, Run 0 z x ((fderiv ℝ f x).inverse dy) ∧
      ∀ᶠ t in 𝓝 0, f (z t) = y t := by
  obtain ⟨A, hA⟩ := hi
  have d : HasStrictFDerivAt f (A : _ →L[ℝ] _) x := by
    rw [hA]; exact hf.hasStrictFDerivAt (by decide)
  rw [← hA, ContinuousLinearMap.inverse_equiv]
  refine ⟨fun t => d.localInverse _ _ _ (y t), ?_, hy.tend.eventually d.eventually_right_inverse⟩
  have di := d.to_localInverse.hasFDerivAt
  have run := hy.map di.differentiableAt
  rw [di.fderiv, d.localInverse_apply_image] at run
  exact run

abbrev TubeCv {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (n : ℕ∞)
    (g : ℋ (X 4 → F)) (f : X 4 → F) :=
  ∀ y ∈ tube 0.35, ∀ x : ℋ (X 4), Ev (x ∈ tube 0.35) →
    Cv x y → CvJet n g x f y

lemma tube_cv {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ∞} {f : X 4 → F} (h : COn n f (tube 0.35)) :
    TubeCv n f f :=
  fun _ hy _ _ hx => CvJet.fixed (h _ hy) hx

/-- A converging family of metrics, variation directions and frozen data.
No assumption yet about convergence of the marks themselves. -/
structure Family (c : Config) (k : ℕ) (b : ℋ Data) (L : ℝ) (m : ℋ Mark)
    (b₀ : Data) (m₀ : Mark) : Prop where
  ev : Ev (SetUp c b L m)
  set : SetUp c b₀ L m₀
  g : TubeCv (c.arity+3+k) b.g b₀.g
  d : TubeCv (c.arity+3+k) b.d b₀.d
  data : TubeCv (c.arity+3+k) b.f.data b₀.f.data

variable {c : Config} {k : ℕ} {b : ℋ Data} {L : ℝ} {m : ℋ Mark} {b₀ : Data} {m₀ : Mark}

abbrev Loc (c : Config) := ℝ × Xs c

def site (p : Loc c) := p.2.2.pose.event p.1

lemma SetUp.tape_metric (h : SetUp c b₀ L m₀) {p : Loc c} (hp : p.2.2.Valid) :
    (fun q => tape c.arity (b₀.metric q.2.1.1) (site q)) =ᶠ[𝓝 p]
      (fun q => tape c.arity b₀.g (site q) + q.2.1.1 • tape c.arity b₀.d (site q)) := by
  have he : ∀ᶠ q in 𝓝 p, q.2.2.Valid :=
    (show ContinuousAt (fun q => q.2.2.1.1) p by fun_prop).eventually
      (Pose.Valid.eventually hp)
  filter_upwards [he] with q hq
  have le : c.arity ≤ (c.arity : ℕ∞)+3 := by enat_omega
  have loc : site q ∈ tube 0.35 := pose_inside hq q.1
  have d := (h.reg _ loc).lower le
  exact (tape_add ((h.base.medium.reg _ loc).lower le)
    ((contDiffAt_const (c := q.2.1.1)).smul d)).trans
    (congrArg (_ + ·) (tape_clm (q.2.1.1 • ContinuousLinearMap.id ℝ _) d))

namespace Family
open scoped Est

local notation "B" => Data.base (c := c) b₀ L m₀
local notation "N" => ((k : ℕ∞)+1)

variable (h : Family c k b L m b₀ m₀)
include h

lemma rhs {t} {p : ℋ (Loc c)} (hp : Cv p (t, B t)) :
    CvJet N (Function.uncurry b.rhs) p (Function.uncurry b₀.rhs) (t, B t) := by
  have u := h.set.usable t
  have ev := Cv.ev hp.snd_nhds.snd_nhds.fst_nhds.fst_nhds
    (Pose.Valid.eventually u.valid)
  have em : Ev (site p ∈ tube 0.35) := ev.mono fun v => pose_inside v p.1
  have em₀ : site (t, B t) ∈ tube 0.35 := pose_inside u.valid _
  have r : CAt N site (t, B t) :=
    FJ.event (show CAt N (fun q => q.2.2.1.1) (t, B t) by est) u.valid contDiffAt_fst
  have s := CvJet.fixed r hp
  have i := CvJet.id (k := N) hp
  have le : N+c.arity ≤ (c.arity : ℕ∞)+3+k := by enat_omega
  have g := (s.thenPost ((h.g _ em₀ _ em s.val).tape_jet le)).add
    (i.snd.fst.fst.smul (s.thenPost ((h.d _ em₀ _ em s.val).tape_jet le)))
  have gm : CvJet N (fun q => tape c.arity (b.metric q.2.1.1) (site q)) p
      (fun q => tape c.arity (b₀.metric q.2.1.1) (site q)) (t, B t) :=
    g.congr (by evt [h.ev, ev] with eq v; exact eq.tape_metric v)
      (h.set.tape_metric u.valid)
  have data := s.thenPost ((h.data _ em₀ _ em s.val).tape_jet le)
  have z := data.prodMk (gm.prodMk (i.snd.fst.snd.prodMk i.snd.snd))
  exact (CvJet.const cv_const).prodMk (z.smooth ((smooth_velocityTape _ u.good
    (b := tape c.arity (b₀.metric (B t).1.1) (site (t, B t))) u.temporal u.valid).lower le_top))

lemma path {x : ℋ (Xs c)} (hx : Cv x (B 0)) {t : ℋ ℝ} {a} (ht : Cv t a) :
    Ev (Flows b.rhs 0 t x) ∧
    CvJet N (Function.uncurry b.path) (x, t) (Function.uncurry b₀.path) (B 0, a) := by
  obtain ⟨he, hr⟩ := cvJet_flow_of_family (v := b.rhs) (k := N)
    (by enat_omega) (h.set.orbit.flows a) cv_const ht hx (by
      intro r _ u _ hr z
      rw [h.set.orbit.eq]
      intro hz; exact h.rhs (hr.prodMk_nhds hz))
  have i := CvJet.id (k := N) (hx.prodMk_nhds ht)
  exact ⟨he, ((CvJet.const cv_const).prodMk (i.snd.prodMk i.fst)).thenPost hr⟩

lemma on {x : ℋ (Xs c)} (hx : Cv x (B 0)) {t : ℋ ℝ} {a} (ht : Cv t a) :
    Cv (b.path x t) (B a) := by
  rw [← h.set.orbit.eq]; exact (h.path hx ht).2.val

lemma aim (x : ℋ (Xs c)) (hx : Cv x (B 0)) :
    CvJet 1 (b.aim L) x (b₀.aim L) (B 0) := by
  have i := CvJet.id (k := N) hx
  have j := (i.prodMk (CvJet.const cv_const)).thenPost
    (h.path hx (a := L) cv_const).2
  exact ((i.fst.fst.prodMk (i.snd.fst.clm Frame.pinL)).prodMk
    (j.snd.sub i.snd)).lower (by enat_omega)

lemma variation {x : ℋ (Xs c)} (hx : Cv x (B 0)) {t : ℋ ℝ} {a} (ht : Cv t a)
    {w : ℋ (Xs c)} {z} (hw : Cv w z) :
    CvJet k (b.dpath x w) t (b₀.dpath (B 0) z) a := by
  have i := (CvJet.const hx).prodMk (CvJet.id (k := (k : ℕ∞)) ht)
  exact (i.thenPost ((h.path hx ht).2.fderivL le_rfl)).eval (CvJet.const hw)

variable {e : ℋ ℝ}

lemma metric (he : Cv e 0) :
    TubeCv (c.arity+3+k) (b.metric e) b₀.g := by
  intro y hy x hx c
  have := (h.g _ hy _ hx c).add ((CvJet.const he).smul (h.d _ hy _ hx c))
  simpa using! this

lemma mark (he : Cv e 0) : MarkCv 3 (tensor (b.metric e)) (tensor b₀.g) := by
  intro x y cv hx
  have hy := (tube_closed _).mem_of_tendsto cv hx
  exact ((h.metric he y (smaller hy) x (hx.mono fun h => smaller h) cv).lower
    (by enat_omega : 3 ≤ (c.arity : ℕ∞)+3+k)).smooth (RootCalc.un contDiffAt_id)

lemma medium (he : Cv e 0) :
    Ev (Medium (c.arity+3) b.f (b.metric e) L) := by
  have temp : Ev (∀ x ∈ tube 0.35, Temporal (tensor (b.metric e) x)) := by
    refine Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => ?_
    have med := h.set.base.medium
    obtain ⟨y, hy, cv⟩ := (PeriodCompact.tube med.pos _).jet_limit
      (h.ev.mono fun s => s.metric_per e) (fun _ px _ py => h.metric he _ py _ px) hx
    exact cv.val.ev (temporal_eventually (med.temporal y hy.1))
  evt [h.ev, temp] with s hp
  exact
    { s.base.medium with
      periodic := s.metric_per e
      reg := fun x hx => (s.base.medium.reg x hx).add (contDiffAt_const.smul (s.reg x hx))
      temporal := hp }

/-- Recover a nearby mark from **any** sufficiently near shooter hitting
the target. This is at the shifted metric (parameter e). -/
lemma recover (he : Cv e 0) {x : ℋ (Xs c)} (hx : Cv x (B 0))
    (hit : Ev (b.aim L x = goal e)) :
    Ev (Hit b L x e) ∧
    ∃ n : ℋ Mark, MarkNear L (tensor (b.metric e)) n (tensor b₀.g) m₀ ∧
      Ev (Tracks n (fun t => (b.path x t).2.1) ∧ n.v = x.1.2) := by
  have val : Ev (∀ t ∈ Set.Icc 0 L, (b.path x t).2.Valid) := by
    refine Ev.forall_iff.mpr fun t => Ev.imp_iff.mpr fun ht => ?_
    obtain ⟨a, _, cv⟩ := exists_cv_mem isCompact_Icc ht
    exact Cv.ev (h.on hx cv).snd_nhds.fst_nhds.fst_nhds
      (Pose.Valid.eventually (h.set.base.valid a))
  have hv : Cv x.1.2 m₀.v := hx.fst_nhds.snd_nhds
  have hg : Ev (Good c x.1.2) := hv.ev ((isOpen_good c).mem_nhds h.set.base.good)
  have hs : Ev (Hit b L x e) := by
    evt [h.ev, h.medium he, hit, hg, (h.path hx (a := L) cv_const).1, val] with s med eq g f v
    exact s.hit med eq g f v
  have bse := h.set.base
  exact ⟨hs, recover_near bse.full.frame.tracks bse.mark (bse.medium.domain le_rfl bse.good)
    h.set.framed (hs.mono (fun s => s.med.domain le_rfl s.good)) (hs.mono Hit.framed)
    (h.mark he) hv (fun _ _ ht => (h.on hx ht).snd_nhds.fst_nhds)⟩

/-- Now assume the marks near. At e=0 get a nearby shot by C¹ persistence.
Mark uniqueness gives back the very mark of the family, thus also its
normalized slots. Hence convergence at the initial time. -/
lemma init (hm : Cv m.init m₀.init) :
    Cv (b.base L m 0) (B 0) := by
  obtain ⟨x, hx, hit⟩ := CvJet.exists_cv_preimage h.aim h.set.invertible.surjective
    (y := goal 0) (by rw [h.set.aim]; exact cv_const)
  obtain ⟨hs, n, hn, hr⟩ := h.recover cv_const hx hit
  have mark : Ev (IsMark (tensor (b.metric 0)) L m) := by
    evt [h.ev] with s
    rw [center]; exact s.base.mark
  apply hx.congr_ev
  evt [h.ev, hs, hr, hn.unique mark hm] with s hs hr eq
  rw [eq] at hr
  exact s.hit_base hs hr.1 hr.2

lemma slots (hm : Cv m.init m₀.init) {t : ℋ ℝ} {a} (ht : Cv t a) :
    CvJet k (canonicalSlots c b.f b.g L m) t (canonicalSlots c b₀.f b₀.g L m₀) a := by
  have xcv := h.init hm
  have cv := ((CvJet.const xcv).prodMk (CvJet.id ht)).thenPost (h.path xcv ht).2
  have eq {b : Data} {m} (s : SetUp c b L m) (u) :
      canonicalSlots c b.f b.g L m u = (b.path (b.base L m 0) u).2 :=
    congrArg (fun x : Xs c => x.2) (s.orbit.eq u).symm
  refine (cv.snd.lower (by enat_omega)).congr
    (h.ev.mono fun s => Eventually.of_forall (eq s))
    (Eventually.of_forall (eq h.set))

lemma dslots (hm : Cv m.init m₀.init) {t : ℋ ℝ} {a} (ht : Cv t a) :
    CvJet k (dSlots c b.f b.g L m b.d) t (dSlots c b₀.f b₀.g L m₀ b₀.d) a := by
  have xi := h.init hm
  have d : Cv (b.lin (c := c) L m) (b₀.lin L m₀) := (h.aim _ xi).fderiv_cv le_rfl
  have cv : Cv (b.start (c := c) L m) (b₀.start L m₀) :=
    (d.post (h.set.invertible.contDiffAt_map_inverse (n := 0)).continuousAt).clm_apply cv_const
  rw [h.set.d_slots]
  exact (h.variation xi ht cv).snd.congr
    (h.ev.mono fun s => Eventually.of_forall (congrFun s.d_slots)) EventuallyEq.rfl

end Family

namespace SetUp
variable (h : SetUp c b₀ L m₀)
include h

lemma stationary (med : Medium (c.arity+3+k) b₀.f b₀.g L)
    (hd : COn (c.arity+3+k) b₀.d (tube 0.35)) :
    Family c k b₀ L m₀ b₀ m₀ :=
  ⟨Ev.all h, h, tube_cv med.reg, tube_cv hd, tube_cv med.data_reg⟩

local notation "init₀" => Data.base (c := c) b₀ L m₀ 0

lemma curve :
    ∃ x, Run 0 x init₀ (b₀.start L m₀) ∧
      ∀ᶠ e in 𝓝 0, b₀.aim L (x e) = goal e := by
  refine lift_curve h.aim_reg h.invertible (dy := ((1, 0), 0)) ?_
  rw [h.aim]
  exact ((Run.here (hasDerivAt_id' (0 : ℝ))).pair (Run.const _)).pair (Run.const _)

/-- Fix a single base setup. Compare the mark at the base and a mark
recovered along the inverse aim curve; pass to the limit in rate differences
divided by e. This identifies the rate component of the shooting response. -/
lemma rate :
    (b₀.start (c := c) L m₀).1.2 = linRates (tensor b₀.g) L m₀ (tensor b₀.d) := by
  obtain ⟨x, hx, hit⟩ := h.curve
  obtain ⟨e, he, hn⟩ := exists_follows (l := 𝓝[≠] (0 : ℝ))
    (p := fun e => e ≠ 0) (Eventually.frequently (by exact self_mem_nhdsWithin))
  have cv : Cv e 0 := he.mono_right nhdsWithin_le_nhds
  have fam := h.stationary (k := 0) (by simpa using h.base.medium) (by simpa using h.reg)
  have cvx : Cv (x e) init₀ := hx.tend.comp cv
  obtain ⟨_, n, near, hr⟩ := fam.recover cv cvx (cv.eventually hit)
  have dm : MarkCv 2 (tensor b₀.d) (tensor b₀.d) := by
    intro y z yz mbr
    have zm := (tube_closed _).mem_of_tendsto yz mbr
    exact CvJet.fixed (RootCalc.un ((h.reg z (smaller zm)).lower (by enat_omega))) yz
  have baseNear : MarkNear L (tensor b₀.g) m₀ (tensor b₀.g) m₀ := by
    refine ⟨near.domain₀, Ev.all near.domain₀, ?_, near.mark₀, Ev.all near.mark₀, cv_const⟩
    intro y z yz mbr
    have zm := (tube_closed _).mem_of_tendsto yz mbr
    exact CvJet.fixed (near.domain₀.good z zm).smooth yz
  have sec := near.secant baseNear cv hn (Ev.all (by
    intro inst
    rw [show tensor (b₀.metric e) = tensor b₀.g + e • tensor b₀.d from rfl,
      add_sub_cancel_left]; exact fun _ _ => rfl)) dm
  refine tendsto_nhds_unique ?_ sec
  have q : Cv (slope x 0 e).1.2 (b₀.start (c := c) L m₀).1.2 :=
    (hx.der.tendsto_slope.comp he).fst_nhds.snd_nhds
  apply q.congr_ev
  evt [hr] with hrate
  rw [hrate.2, slope_def_module, hx.eq, sub_zero]; rfl

end SetUp

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Shot
