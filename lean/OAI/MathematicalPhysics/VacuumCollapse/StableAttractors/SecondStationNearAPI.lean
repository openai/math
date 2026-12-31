module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondStationGood
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondNear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Branch
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.Crop
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.LinOrbit
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Step -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.BasicReal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRCKAPI -- internal
import Mathlib.Analysis.Calculus.LineDeriv.Basic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.TraceAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.ChartAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSourceChartJets -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.BranchAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.ShortAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.StateAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondStationCommit -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobCBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.HCones -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEPeriodTape -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugSpectral -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugInputAPI -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Station and Play convergence

Relating augmentation's path topology to ordinary jets and to station
convergence. In particular can commit force-free plays whenever `Aug.Near`.
Includes convenience variants for pure profile adjustments around stable
stations and differentiation in pure profile directions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

open scoped Accelerate FastAdditive

noncomputable section

set_option autoImplicit false

open Set Filter Topology Cyl

variable {c : Source.Config}

open Aug

/-- On solutions, path convergence is equivalent to jet convergence along converging
points in the closed domain. -/
public theorem Aug.Play.path_iff (p : Play c) (q : ℋ (Play c))
    (hv : p.Valid) (h : p.Solves) (hq : Ev q.Solves)
    (he : Ev (q.toStage = p.toStage)) :
    Cv (p.delta q) 0 ↔
      (∀ (x : ℋ (X 4)) y, Cv x y → Ev (x ∈ p.D) →
        CvJet (watch c) q.G x p.G y) ∧
      (∀ (t : ℋ ℝ) u, Cv t u → CvJet (watch c) q.slots t p.slots u) := /-impl-/ by
  constructor
  · intro hc
    have k := Nat.cast_le (α := ℕ∞) |>.mpr (watch_le_mid (c := c))
    constructor
    · intro _ _ hx hD
      refine CvJet.of_tape_dist hv.closed (h.G_reg.lower k) ?_ ?_ hx hD
      · evt [hq, he]
        rw [← he]; exact hq.G_reg.lower k
      · intro ε hε
        evt [hq, he, hc.ev (ge_mem_nhds hε)] with hq he hd
        exact fun x hx => (tape_dist_le_iff hε.le).mpr fun w hw =>
          ((h.delta_le_iff hv hq he hε.le).mp hd).1 w hw x hx
    · intro _ _ ht
      refine CvJet.of_tape_dist isClosed_univ (h.reg.slots.lower k)
        (hq.mono fun hq => hq.reg.slots.lower k) ?_ ht (.all (mem_univ _))
      intro ε hε
      evt [hq, he, hc.ev (ge_mem_nhds hε)] with hq he hd
      exact fun t _ => (tape_dist_le_iff hε.le).mpr fun w hw =>
        ((h.delta_le_iff hv hq he hε.le).mp hd).2 w hw t
  · rintro ⟨hg, hs⟩
    refine Metric.nhds_basis_closedBall.tendsto_right_iff.mpr fun ε hε => ?_
    have hpg : Ev (Cyl.Periodic q.G p.L) := by
      evt [hq, he]; rw [← he]; exact hq.G_periodic
    have hps : Ev (Function.Periodic q.slots p.L) := by
      evt [hq, he]; rw [← he]; exact hq.periodic.slots
    have hk : PeriodCompact p.L p.D := ⟨hv.pos, hv.periodic_D, hv.compact_slab isCompact_Icc⟩
    have h₁ := hk.uniform_tape hε h.G_periodic hpg fun x he y _ hx => hg x y hx he
    have h₂ := uniform_time_tape hv.pos hε h.periodic.slots hps hs
    change Ev (p.delta q ∈ Metric.closedBall 0 ε)
    evt [hq, he, h₁, h₂]
    rw [mem_closedBall_zero_iff, Real.norm_of_nonneg (show 0 ≤ p.delta q from dist_nonneg)]
    exact (h.delta_le_iff hv hq he hε.le).mpr
      ⟨fun w hw x hx => (tape_dist_le_iff hε.le).mp (h₁ x hx) w hw,
        fun w hw t => (tape_dist_le_iff hε.le).mp (h₂ t) w hw⟩

/-- The alignment charts vary continuously, in the jets topology. -/
public theorem Aug.Play.cv_charts (p : Play c) (q : ℋ (Play c)) (h : p.Solves)
    {k : ℕ∞} (hs : ∀ (t : ℋ ℝ) u, Cv t u → CvJet k q.slots t p.slots u)
    {x : ℋ (X 4)} {y : X 4} (hx : Cv x y) :
    CvJet k q.phi x p.phi y ∧ CvJet k q.psi x p.psi y := /-impl-/
  Source.chart_cv (hs _ _ (tendsto_pi_nhds.mp hx 0)).fst.fst hx (h.charts.pose_valid _)

/-- Transfer aligned jet convergence back to lab points by inverse chart composition. -/
public theorem Aug.Play.cv_lab (p : Play c) (q : ℋ (Play c)) (h : p.Solves) (hq : Ev q.Solves)
    {k : ℕ∞} (hs : ∀ (t : ℋ ℝ) u, Cv t u → CvJet k q.slots t p.slots u)
    {x : ℋ (X 4)} {y : X 4} (hx : Cv x y)
    (hg : Cv (q.psi x) (p.psi y) → CvJet k q.G (q.psi x) p.G (p.psi y)) :
    CvJet k q.g x p.g y := /-impl-/ by
  have hm := (Aug.Play.cv_charts p q h hs hx).2
  have e (p : Play c) (h : p.Solves) (z) : p.g z = (p.G ∘ p.psi) z :=
    congrArg p.g (h.charts.phi_psi z).symm
  exact ((hg hm.val).comp hm).congr (hq.mono fun h => Eventually.of_forall (e _ h))
    (Eventually.of_forall (e _ h))

section

variable {S : Station c} {T : ℋ (Station c)}

public theorem Station.Cvg.stage_crop (hc : Station.Cvg T S) (D : Set (X 4)) :
    Ev ((T.orbit.crop D).toStage = (S.orbit.crop D).toStage) := /-impl-/ by
  evt [hc.period, hc.par] with hl hp
  change Aug.Stage.mk _ T.L (T.par .inner) = Aug.Stage.mk _ S.L (S.par .inner)
  rw [hl, hp]

/-- Convergence of stations implies path convergence (forward chart composition),
also on valid subdomains such as wedge decks. -/
public theorem Station.Cvg.delta_crop (hc : Station.Cvg T S) (hs : S.Good) (ht : Ev T.Good)
    {D : Set (X 4)} (hd : D ⊆ tube 1) (hv : (S.orbit.crop D).Valid) :
    Cv ((S.orbit.crop D).delta (T.orbit.crop D)) 0 := /-impl-/ by
  refine (Aug.Play.path_iff _ _ hv (Play.Crop.solves hd hs.solves)
    (ht.mono fun ht => Play.Crop.solves (p := T.orbit) hd ht.solves)
    (hc.stage_crop D)).mpr ⟨?_, hc.slots⟩
  intro x y hx he
  obtain ⟨ha, hb⟩ := hc.lab hs ht hx (he.mono fun hx => hd hx)
  exact hb.comp ha

end

section

variable [c.Ready] {S : Station c} (h : S.Good)
include h

public theorem Station.Cvg.delta {T : ℋ (Station c)} (ht : Ev T.Good) (hc : Station.Cvg T S) :
    Cv (S.orbit.delta T.orbit) 0 := /-impl-/
  hc.delta_crop h ht Subset.rfl h.host.stage

/-- Nearby plays give nearby stations. For the interior convergence in the hypotheses
of `Good.commit`, use inverse chart composition. -/
public theorem Station.Good.commit_near (p : ℋ (Play c))
    (hn : Aug.Near S.orbit p) (hz : Ev (p.force = 0)) :
    ∃ T : ℋ (Station c), Station.Cvg T S ∧
      Ev (T.Good ∧ T.orbit = p ∧ (S.Enhanced → T.Enhanced)) := /-impl-/ by
  have hh := hn.host h.host
  have hs : Ev p.Solves := hh.mono fun hh => hh.solves
  obtain ⟨hg, hs'⟩ := (Aug.Play.path_iff S.orbit p h.host.stage h.solves hs hn.stage).mp hn.path
  refine h.commit p (hn.stage.and hz) ?_ ?_ hs' ?_
  · exact hh.mono fun hh => ⟨hh.feed.profile, hh.solves,
      (hh.data_high _).lower (by unfold work high; omega)⟩
  · obtain ⟨_, r, _, hr, hb⟩ := hn.feed
    refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hr)
    change Ev (dist p.rates _ ≤ _)
    evt [hb]
    rw [dist_eq_norm]
    exact hb.speed
  intro x y hx he
  refine Play.cv_lab _ _ h.solves hs hs' hx fun hΨ => hg _ _ hΨ ?_
  evt [hs, he]
  exact (hs.charts.psi_tube (by norm_num)).mpr he

end

-- begin internal

section Entry

variable {B : Set (X 3)}

/-- Express pure profile perturbations in branch parameters. -/
def entry (p : Play c) (B : Set (X 3)) (φ : Source.Profile) : Param p 0 B :=
  ((0, Psy.pack c B φ, 0), 0)

lemma norm_entry (p : Play c) {φ : Source.Profile} {r : ℝ}
    (hφ : Source.Valid φ) (hb : tsupport φ ⊆ B) (hc : CBd (profileReg c) φ r) :
    ‖entry p B φ‖ ≤ r := by
  have hz (E : Type) [SeminormedAddCommGroup E] : ‖(0 : E)‖ ≤ r :=
    norm_zero.le.trans hc.nonneg
  exact max_le (max_le (hz _) (max_le (Psy.norm_pack hφ hb hc) (hz _))) (hz _)

lemma send_entry (p : Play c) {φ : Source.Profile}
    (hφ : Source.Valid φ) (hb : tsupport φ ⊆ B) :
    (entry p B φ).1.send false = Feed.ofProfile φ :=
  Prod.ext rfl (Prod.ext (Psy.fun_pack hφ hb c) rfl)

lemma trial_entry (p q : Play c) {φ : Source.Profile}
    (hφ : Source.Valid φ) (hb : tsupport φ ⊆ B) (z : X 0) :
    (Grid.empty c).Trial p ((entry p B φ).1.send false) (entry p B φ).2 z q ↔
      q.toStage = p.toStage ∧ q.feed = p.feed + .ofProfile φ ∧ q.Candidate := by
  have hg : (Grid.empty c).control z = 0 := rfl
  rw [send_entry p hφ hb]
  constructor
  · intro h
    exact ⟨h.stage, h.feed.trans (by rw [hg, add_zero]), h.candidate⟩
  · rintro ⟨hst, hf, hc⟩
    exact ⟨hst, by rw [hg, add_zero]; exact hf, hc, Subsingleton.elim _ _⟩

end Entry

-- end internal

section Adjust

variable [c.Ready] {p : Play c} {B : Set (X 3)}

/-- Local uniqueness (up to twinning) for pure profile perturbations. -/
public theorem Aug.Play.Host.uniq_change (hp : p.Host) (hs : p.Stable) (hB : Box B) :
    ∃ r : ℝ, 0 < r ∧ ∀ φ : Source.Profile, Source.Valid φ →
      tsupport φ ⊆ B → CBd (profileReg c) φ r →
      ∀ q q' : Play c,
        q.toStage = p.toStage → q.feed = p.feed + .ofProfile φ → q.Candidate →
        q'.toStage = p.toStage → q'.feed = p.feed + .ofProfile φ → q'.Candidate →
        p.delta q ≤ r → p.delta q' ≤ r → q.Twin q' := /-impl-/ by
  have hg := hs.grid hp
  have ho : false = true → p.CanTune := by simp
  obtain ⟨b⟩ := hp.branch hg ho hB
  obtain ⟨δ, hδ, he⟩ := b.uniq hp hg ho hB
  obtain ⟨r, hr, hu⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨min r δ / 2, by positivity, ?_⟩
  intro φ hφ hb hc q q' hq hqf hqc hq' hqf' hqc' hd hd'
  have hn := half_lt_self (lt_min hr hδ)
  have ht : dist (entry p B φ) 0 < r := by
    rw [dist_zero_right]
    exact (norm_entry p hφ hb hc).trans_lt (hn.trans_le (min_le_left _ _))
  have hz : ‖(0 : X 0)‖ < δ := by rwa [norm_zero]
  have hl := hn.trans_le (min_le_right _ _)
  have tq := (trial_entry p q hφ hb 0).mpr ⟨hq, hqf, hqc⟩
  have tq' := (trial_entry p q' hφ hb 0).mpr ⟨hq', hqf', hqc'⟩
  exact (hu ht 0 q tq hz (hd.trans_lt hl)).2.trans
    (hu ht 0 q' tq' hz (hd'.trans_lt hl)).2.symm

-- begin internal

lemma commitProfile {S : Station c} (h : S.Good) (hs : S.Stable) (hB : Box B)
    (b : Branch S.orbit (Grid.empty c) false B)
    {d : ℋ (Param S.orbit 0 B)} (hd : Cv d 0)
    {φ : ℋ Source.Profile} (he : Ev (d.1.send false = Feed.ofProfile φ)) :
    ∃ T : ℋ (Station c), Station.Cvg T S ∧ Ev (T.orbit = b.play d) ∧
      Ev (T.Good ∧ T.Stable ∧ T.v = S.v ∧ T.profile = S.profile + φ ∧
        (S.Enhanced → T.Enhanced)) := by
  have hn := b.near h.host (hs.grid h.host) (by simp) hB hd
  have hf : Ev ((b.play d).feed = S.orbit.feed + .ofProfile φ) := by
    evt [hd.ev b.trial, he] with ht he
    rw [ht.feed, ← he]
    exact add_zero _
  have hz : Ev ((b.play d).force = 0) :=
    hf.mono fun hf => (congrArg Feed.force hf).trans (add_zero _)
  obtain ⟨T, hc, ht⟩ := Station.Good.commit_near h _ hn hz
  refine ⟨T, hc, ?_⟩
  refine ⟨ht.mono (·.2.1), ?_⟩
  evt [ht, hn.stable h.host hs, hf] with ht ht' hf
  rewrite [← ht.2.1] at ht' hf
  exact ⟨ht.1, ht',
    (congrArg Feed.rates hf).trans (add_zero _), congrArg Feed.profile hf, ht.2.2⟩

-- end internal

/-- Adjust the profile via branch and commit.

Input tends to zero in high norm in a fixed box; output stations converge to
the original station, retaining stability and (if present) enhancement. -/
public theorem Station.Good.adjust {S : Station c} (h : S.Good) (hs : S.Stable) (hB : Box B)
    {φ : ℋ Source.Profile} {r : ℋ ℝ} (hr : Cv r 0)
    (hφ : Ev (Source.Valid φ ∧ tsupport φ ⊆ B ∧ CBd (profileReg c) φ r)) :
    ∃ T : ℋ (Station c), Station.Cvg T S ∧
      Ev (T.Good ∧ T.Stable ∧ T.v = S.v ∧ T.profile = S.profile + φ ∧
        (S.Enhanced → T.Enhanced)) := /-impl-/ by
  have hg := hs.grid h.host
  have ho : false = true → S.orbit.CanTune := by simp
  obtain ⟨b⟩ := h.host.branch hg ho hB
  let d : ℋ (Param S.orbit 0 B) := entry S.orbit B φ
  have hd : Cv d 0 := squeeze_zero_norm'
    (hφ.mono fun hφ => norm_entry S.orbit hφ.1 hφ.2.1 hφ.2.2) hr
  obtain ⟨T, hc, -, ht⟩ := commitProfile h hs hB b hd (φ := φ)
    (hφ.mono fun hφ => send_entry _ hφ.1 hφ.2.1)
  exact ⟨T, hc, ht⟩

/-- Local existence for pure profile perturbations. -/
public theorem Aug.Play.Host.exists_change (hp : p.Host) (hs : p.Stable) (hB : Box B)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ φ : Source.Profile, Source.Valid φ →
      tsupport φ ⊆ B → CBd (profileReg c) φ r →
      ∃ q : Play c, q.toStage = p.toStage ∧ q.feed = p.feed + .ofProfile φ ∧
        q.Candidate ∧ p.delta q < ε := /-impl-/ by
  obtain ⟨b⟩ := hp.branch (hs.grid hp) (by simp : false = true → p.CanTune) hB
  have hc : ∀ᶠ d in 𝓝 0, p.delta (b.play d) < ε := by
    refine (continuousAt_const.dist b.cont).eventually (gt_mem_nhds ?_)
    dsimp only
    rw [b.origin.2, dist_self]
    exact hε
  obtain ⟨r, hr, hb⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp (b.trial.and hc)
  refine ⟨r, hr, fun φ hv hs hk => ?_⟩
  obtain ⟨ht, hd⟩ := hb (mem_closedBall_zero_iff.mpr (norm_entry p hv hs hk))
  obtain ⟨hst, hf, hq⟩ := (trial_entry _ _ hv hs _).mp ht
  exact ⟨_, hst, hf, hq, hd⟩

end Adjust

/-! ## Differentiating in a profile direction -/

variable {t : ℋ ℝ}

-- begin internal

namespace Secant

section

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

def Slope (t : ℋ ℝ) (x : F) (X : ℋ F) (dx : F) :=
  Cv (t⁻¹ • (X - x)) dx

lemma small (ht : Tendsto @t curU (𝓝[≠] 0)) (e : E) : Cv (t • e) 0 := by
  simpa only [zero_smul] using
    (ht.mono_right nhdsWithin_le_nhds).smul (tendsto_const_nhds (x := e))

lemma along {f : E → F} (df : DifferentiableAt ℝ f 0) (e : E)
    (ht : Tendsto @t curU (𝓝[≠] 0)) :
    Slope t (f 0) (f (t • e)) (fderiv ℝ f 0 e) := by
  have hd := (df.hasFDerivAt.hasLineDerivAt e).tendsto_slope_zero
  simp only [zero_add] at hd
  exact hd.comp ht

lemma Slope.read {x dx : F} {X : ℋ F} (h : Slope t x X dx) (L : F →L[ℝ] G)
    {y dy : G} {Y : ℋ G} (e : L x = y) (ed : L dx = dy) (hY : Ev (L X = Y)) :
    Cv (t⁻¹ • (Y - y)) dy := by
  rw [← ed]
  refine Cv.congr_ev (L.continuous.continuousAt.tendsto.comp h) ?_
  evt [hY]
  change L _ = _
  rw [L.map_smul, L.map_sub, e, hY]

end

lemma Slope.reports {s : Aug.Stage} {k : ℕ} {a da : Record c ℝ s univ k}
    {A : ℋ (Record c ℝ s univ k)} (h : Slope t a A da)
    {g dg : Aug.Tensor ℝ} {z dz : ℝ → Desk c ℝ}
    {G : ℋ (Aug.Tensor ℝ)} {Z : ℋ (ℝ → Desk c ℝ)}
    (ha : Reports a g z) (hd : Reports da dg dz) (hA : Ev (Reports A G Z)) :
    (∀ x ∈ s.slab univ, Cv (t⁻¹ • (G x - g x)) (dg x)) ∧
    (∀ r, Cv (t⁻¹ • (Z r - z r)) (dz r)) :=
  ⟨fun x hx => h.read ((CKSpace.eval [] x).comp (.fst ..)) (ha.field.val hx)
      (hd.field.val hx) (hA.mono fun ha => ha.field.val hx),
   fun r => h.read ((CKSpace.eval [] r).comp (.snd ..)) (ha.slots.val (mem_univ r))
      (hd.slots.val (mem_univ r)) (hA.mono fun ha => ha.slots.val (mem_univ r))⟩

end Secant

open Secant

-- end internal

namespace Station
open scoped Source.Config

variable {S : Station c} {φ : Source.Profile} {x : Run c ℝ} [c.Ready]

/-- Secant station. -/
public structure ProfileStep (S : Station c) (φ : Source.Profile) (x : Run c ℝ)
    (t : ℋ ℝ) (U : ℋ (Station c)) : Prop where
  cvg : Station.Cvg U S
  good : Ev (U.Good ∧ U.v = S.v)
  profile : Ev (U.profile = S.profile + t • φ)
  G : ∀ z ∈ tube 1, Cv (t⁻¹ • (U.orbit.G z - S.orbit.G z)) (S.orbit.linG x z)
  slots (s) : Cv (t⁻¹ • (U.slots s - S.slots s)) (x.slots s)

/-- Integrating a profile variation at a stable station. Take a step of infinitesimal
size `t`, changing the profile by exactly `t • φ`. Measure first-order changes in
aligned variables and slots: secant slopes converge to the given linearized response.
That's enough for identities of responses by differentiating nonlinear identities
(`Foundry.Remote`). -/
public theorem Good.profileStep (hs : S.Good) (hs' : S.Stable)
    (hφ : Source.Valid φ) (hx : S.orbit.LinOrbit (.ofProfile φ) x)
    (ht : Tendsto @t curU (𝓝[≠] 0)) : ∃ U, ProfileStep S φ x t U := /-impl-/ by
  have hb := Box.tsupp hφ
  have hg := hs'.grid hs.host
  obtain ⟨b⟩ := hs.host.branch hg (by simp : false = true → _) hb
  let e := entry S.orbit (tsupport φ) φ
  have he := send_entry S.orbit hφ Subset.rfl
  have hd := small ht e
  obtain ⟨U, cvg, eU, hgU⟩ := commitProfile hs hs' hb b hd (φ := t • φ)
    (Ev.all (by
      intro
      change Dose.send false (t • e.1) = _
      rw [Dose.send_smul, he]
      exact Prod.ext (smul_zero _) (Prod.ext rfl (smul_zero _))))
  obtain ⟨y, hy, -, -, ey⟩ := b.deriv hs.host hg (by simp) hb e
  change S.orbit.LinOrbit (e.1.send false + 0) y at hy
  rw [he, add_zero] at hy
  have same := hs'.unique hs.host (.ofProfile hφ) hx hy
  have l : 2*c.W ≤ mid c := by budget c []
  have diff := (b.smooth_trace hs.host hg (by simp) hb).diff (by decide)
  -- Read the branch derivative by evaluating secant slopes.
  obtain ⟨h₁, h₂⟩ := (along diff e ht).reports
    (g := S.orbit.G) (z := S.slots)
    (by rw [b.origin.2]; exact hs.solves.trace hs.host.stage l)
    ey (G := U.orbit.G) (Z := U.slots) (by
      evt [eU, hd.ev b.trial] with eU hr
      change Reports _ _ U.orbit.slots
      have v := hr.stage.symm ▸ hs.host.stage
      have ha := hr.candidate.solves.trace v l
      rw [hr.stage] at ha
      rw [eU]; exact ha)
  refine ⟨U, cvg, hgU.mono (fun a => ⟨a.1, a.2.2.1⟩), hgU.mono (·.2.2.2.1), ?_, ?_⟩
  · intro z hz
    rw [hs.host.linG_congr hx.lin.reg ⟨hz, trivial⟩ hy.lin.reg same]
    exact h₁ z ⟨hz, trivial⟩
  · intro r
    rw [same.slots (mem_univ r)]
    exact h₂ r

end Station

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
