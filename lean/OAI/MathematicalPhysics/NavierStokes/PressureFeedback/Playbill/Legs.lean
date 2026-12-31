module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Playbill.Pieces
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Tension
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.ProbeBudget
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.StaticDataCompatibility
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.DeepLedger
import OAI.Analysis.AsymptoticField.Pushforward
import OAI.Analysis.AsymptoticField.MovingDomain.CompositionBounds
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Geo.DepthNormalization
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Atlas.Split
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PolarPhaseSchedule
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-!
# Earlier legs in EP

Establishing LegService. We use a single deck for EP. Play on the pair bands;
price upgrades including the earlier emissions. Replay the **nominal**
journey (Plate) at cut zero, giving settlement of the nominal shortfall.
For dynamics and frames we compare via the **pure** motion of each leg.
-/

open OAI.Analysis.AsymptoticField AnalyticDisc
open SeparatedParameters OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.PotentialTheory.BiotSavart
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace PressureFeedback.Playbill

open Analysis.AsymptoticField Set MovingDomain PressureFeedback NonlinearStack
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PolarPhase (pr)
open SupplementaryPaths Cadence
open HarmonicTransfer (FarApart)
open Return (Baseline)
open Material (Farm)
open BufferedCylinder (Day Hall Signal)
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ReferenceMotion (Plate)
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LaunchLabels (Address)
open scoped FastCol Matrix Matrix.Norms.Elementwise

open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.CoupledStages (HasStageBounds)
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LayerMatching (Studio)
open Filter

/-! ## Opening the deck -/

section

variable [Scale] [p : Params]
wvariable Backdrop CoupledStages.HasStageBounds FarApart

theorem tests : deck.Tests where
  station := le_rfl
  depth := Backdrop.deep
  lower := by tfast
  upper := by tfast
  pays := by unfold Studio.Pays; tfast
  sub := HasStageBounds.W.subset
  core := core
  horiz i h := by
    change ‖CoupledStages.banner.dx i‖ = H
    rw [HasStageBounds.surface.dx]
    exact (PolarPhase.norm_spatial 407 412 i).trans (ite_eq_right h)
  vert := by
    change ‖CoupledStages.banner.dx 2‖ ≤ D ^ 2
    rw [HasStageBounds.surface.dx]
    exact ((PolarPhase.norm_spatial 407 412 2).trans (ite_eq_left rfl)).trans_le (by tfast)
  warrant := HasStageBounds.facts.warrant (by tfast)
    (Real.exp_le_exp.mp (by tfast)) (Real.exp_le_exp.mp (by tfast)) HasStageBounds.license
  ticket := HasStageBounds.facts.reach (by tfast) ⟨le_rfl, by tfast⟩

end

section

variable [Scale] [p : Params] [FarApart]

/-! ## Slow launch -/

/-- Depth parameter for common launch widths. -/
abbrev gentle := Real.sqrt (PolarPhase.pr 412)

theorem gentle_cap :
    WaveMatch.widths gentle H ⊆ {v | ‖StressInverse.cap H (PolarPhase.pr 412) v‖ ≤ 1} := by
  intro v hv
  have pos : 0 < H := Real.exp_pos _
  have le : H ≤ PolarPhase.pr 412 := by tfast
  have rate : gentle ^ 2 = PolarPhase.pr 412 := Real.sq_sqrt (by tfast)
  have f := widths_ball pos le_rfl (le.trans rate.ge) hv
  rw [Metric.mem_closedBall, dist_zero_right] at f
  exact (StressInverse.cap_le pos le).mpr ⟨f, rate ▸ hv.2⟩

wvariable Reference.Laws

abbrev Slow := Ground PortEnvironment.shelf gentle H (PolarPhase.pr 414)

theorem ref_slow : Slow Reference.potential :=
  Reference.Laws.ground.mono (Real.exp_pos _) (Real.exp_pos _) subset_rfl
    (Real.le_sqrt (Real.exp_pos _).le (Real.exp_pos _).le |>.mpr (by tfast))
    (by tfast) (by tfast)

wvariable OnSet CoupledStages.StageGeometry

theorem clear {s k x m} (h : (camera s).Money x 1)
    (loud : CoupledStages.banner.Loud m k (PolarPhase.pr 404)) : Cleared s k (script x m) := by
  have hx : Slow x.p := by
    have l : MovingDomain.LineExtensionBound (StressInverse.space H (PolarPhase.pr 412)) x.p
      (PolarPhase.pr 413 * 1) := h.height.loan
    have lin := StressInverse.cap_linear H (PolarPhase.pr 412)
    have ok := MovingDomain.plate_ok_cap lin (fun _ _ _ _ => mem_univ _)
    exact ⟨l.reg ok, h.height.support,
      fun y => ((l.cjet_cap ok lin (mem_univ y)).mono_set gentle_cap).mono (by tfast)⟩
  have curl : SupplementaryPaths.Holds (mark s) x.p := (OnSet.fibreK s) ▸ h.height.curl
  have r := ref_slow
  refine ⟨?_, ?_, loud⟩
  · exact ⟨r.reg.add hx.reg, (Function.support_add ..).trans (union_subset r.supp hx.supp),
      fun y => ((r.jet y).add (hx.jet y)).mono (max_le le_rfl le_rfl)⟩
  · exact (Reference.Laws.holds.mono (back_row _)).add curl r.reg hx.reg

end

/-!
## Nominal replay

Although the nominal journey wasn't assumed to come from this deck,
we can replay it at cut zero. We'll use the resulting leg equality
and the split of bills; we don't need to know whether the deployment
was unique.
-/

section

variable [Scale] [p : Params]

section

wvariable CoupledStages.StageGeometry ReferenceMotion.Plate

lemma launch (m) : pulse 0 (script 0 m) 0 = Reference.potential := by
  funext x
  simp [pulse, script, LayerMatching.potential, Banner.total, Banner.chord_zero,
    show (0 : StressInverse.Pose).p = 0 from rfl]

end

wvariable Reference.Laws FarApart OnSet CoupledStages.StageGeometry

lemma playable (m) : deck.Issue 0 (script 0 m) :=
  (clear ((OnSet.office sg).pose.toLaws.zero' zero_le_one) (loud_zero m)).issue

wvariable Backdrop Warranty NearlyInternal.ColKernelTheory HarmFrame
variable (b : deck.Open)
include b

lemma replay (m) :
    deck.Air 0 (script 0 m) 0 (Plate.y nodeN)
      (yard 1) Plate.y 0 0 := by
  have j := matinee
  rw [← launch m] at j
  exact b.replay (playable m) j (fun _ _ => rfl)

/-- We can read the nominal motion through this deck's offerings. -/
def Reprise : Prop :=
  ∀ i, i < nodeN → ∃ c, deck.Issue 0 c ∧
    EqOn (view (deck.action i 0 c) 0) (Plate.y i)
      (LaunchDepth.Track.pairBand t1 i ×ˢ house)

lemma reprise [CoupledStages.HasStageBounds] : Reprise :=
  fun _ hi => ⟨_, playable 0, by rw [motion]; exact ((replay b 0).leg hi).symm⟩

variable [Slot.Stress]

/-- With this replay the *entire* supplement needed is the
baseline shortfall, negated. -/
lemma anchor (m) : supplement 0 (script 0 m) = -Reference.leakage := by
  have base : Repinning.emit (deployed light₁ house Plate.y) =
      charge house (Plate.y nodeN)
        (light₁ nodeN) + deck.fees 0 (script 0 m) := (replay b m).bill
  rw [Reference.leakage, base, supplement]
  rw [sub_sub, neg_sub, ← add_sub_assoc, ← add_assoc]
  rw [add_comm (deck.fees _ _) (charge ..)]

wvariable Reference.Shortfall Tension.SetUp Repinning.Purses

lemma pay (m) : Repinning.Cash (camera sg).dial (supplement 0 (script 0 m)) rg := by
  rw [anchor b]
  have hd := (OnSet.climate sg).timing.dial
  have u := Repinning.Purses.cash hd
  apply u.neg
  refine u.mono (Reference.Shortfall.cash hd) ?_
  rw [Tension.SetUp.tau, norm_div, norm_pow, norm_cpowN, norm_cpowN]
  tfast

end

/-!
## Kinematics

Leg recitals through arbitrary frozen angles, including
comparisons through insertion cuts.

Here stage analyticity has temporal radius much better than
the final dial widths. Thus value differences on the stage
pay for position **and velocity** differences through the lens.
Likewise for frames.

As reference use the pure motion on each leg. In particular
this allows comparison with the through-journey at any offset.
-/

open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.RP (now now_eq)
open Deck.Lens (price)

section

variable [Scale] [p : Params]
variable {i : ℕ} {t : 𝓡} {x : AsymptoticVector3}

abbrev purse := Real.exp (10 ^ 70 * p.B 414)

section Costs

wvariable Backdrop

lemma ceiling (hi : i < nodeN) (t) : d₁ i t ≤ R₁ i :=
  Backdrop.depth.ceiling (Backdrop.leg_lt hi).le _

wvariable FarApart

/-- Changing scale from leg depth to dynamic depth. -/
lemma bar_price (hi : i < nodeN) (ht : t ∈ slot i) {F G}
    (h : ‖Geo.bar (R₁ i) F - Geo.bar (R₁ i) G‖ ≤ price (purse / R₁ i)) :
    ‖Geo.bar (d₁ i t) (F - G)‖ ≤ PolarPhase.pr 419 / d₁ i t := by
  have a := zero_lt_one.trans_le (Backdrop.one hi.le t)
  have b := ceiling hi t
  have k : ‖Geo.bar (R₁ i) (F - G)‖ ≤ price (purse / R₁ i) := by simpa [Geo.bar, sub_mul] using h
  rw [Atlas.norm_bar (a.trans_le b)] at k
  rw [Atlas.norm_bar a]
  trop [k, a, b, Backdrop.pair hi t ht]

abbrev seat (i) := purse / R₁ i ^ 2

lemma seat_price (hi : i < nodeN) (t) :
    price (seat i) ≤ (PolarPhase.pr 400)⁻¹ / d₁ i t := by
  trop [Backdrop.one hi.le t, ceiling hi t, Backdrop.lower hi.le]

end Costs

/-! ## Watching a film -/

wvariable BufferedCylinder.Day BufferedCylinder.Hall Material.Farm CoupledStages.HasStageBounds

abbrev liftCap (i) (t) := Z * d₁ i t ^ 3

lemma paging (L i) : row L i = deck.book L i (liftCap i) := by
  change Ledger.turn _ PolarPhase.EP.plan.da = _
  rw [← HasStageBounds.surface.da]
  rfl

wvariable ReferenceMotion.Plate LaunchLabels.Address

abbrev seatAt (ξ : Ang) (t : 𝓡) (x : AsymptoticVector3) : Pt := (t, x, PolarPhase.EP.plan.theta x + ξ)

/-- Motion and leg-normalized frame, priced in the free angles. -/
structure Lit (i) (Y : Film) (F : Pt → AsymptoticMatrix3) : Prop where
  y : (deck.stage i).Nice Y
  f : (deck.stage i).Nice F
  move (ξ) : MovingDomain.Move (deck.salon i).dom (view Y ξ)
  frame (ξ) : EqOn (sample PolarPhase.EP.plan.theta ξ F) (Geo.fb (view Y ξ) (R₁ i)) (deck.salon i).dom

abbrev Earned (i k c) := LayerMatching.Earned
    (deck.salon i) CoupledStages.banner k c (deck.actor i k c)
variable {k : Cut} {c : Script}

lemma Earned.lit (h : Playbill.Earned i k c) :
    Lit i (deck.action i k c) (deck.actor i k c).F := by
  refine ⟨h.playedY.toNice, h.playedF.toNice, fun ξ => ?_, fun ξ => ?_⟩
  · have u := (h.pose ξ).euler.move
    rw [HasStageBounds.surface.theta] at u
    exact u
  · have u := h.frame ξ
    rw [HasStageBounds.surface.theta] at u
    exact u

wvariable Return.Baseline BufferedCylinder.Signal
variable (r : deck.Open)
include r

omit [CoupledStages.HasStageBounds] in
lemma lit_pure (hi : i < nodeN) :
    Lit i (aside (deck.salon i).S)
      (aside ((deck.salon i).bar (deck.salon i).S)) :=
  have b := r.blue hi
  have m := b.ok.move
  ⟨LayerMatching.Estate.Jet.nice_aside b.ok.jet m.reg,
    b.frame.nice_aside (Geo.reg_fb m.reg m.isOpen _),
    fun _ => m, fun _ _ _ => rfl⟩

wvariable Backdrop

namespace Lit

variable {Y : Film} {F : Pt → AsymptoticMatrix3} (h : Lit i Y F)
include h

omit [CoupledStages.HasStageBounds]

lemma reads (hi : i < nodeN) : ReadsNow (slot i) Y (RP.now Y) :=
  fun ξ _ _ ht hx => RP.now_eq (h.y.reg.regAt ((r.stage_ok hi).open_S.mem_nhds
    ⟨ht, Backdrop.disk hx, trivial⟩)) ((h.move ξ).regAt ⟨ht, Backdrop.disk hx⟩)
    (Eventually.of_forall fun _ => rfl)

/-- Reading both frame components (also on velocity) at this offset. -/
lemma reel (hi : i < nodeN) (ξ) (ht : t ∈ slot i) (hx : x ∈ house) :
    RP.now F (seatAt ξ t x) = Geo.bar₂ (R₁ i) (Geo.reel (view Y ξ) (t, x)) := by
  have m := h.move ξ
  have a : (t, x) ∈ (deck.salon i).dom := ⟨ht, Backdrop.disk hx⟩
  refine (now_eq (h.f.reg.regAt ((r.stage_ok hi).open_S.mem_nhds
    ⟨ht, Backdrop.disk hx, trivial⟩))
    ((Geo.reg_fb m.reg m.isOpen (R₁ i)).regAt (m.nhds a)) ?_).trans
      (Prod.ext rfl (Geo.dirDerivWithin_fb (m.regAt a) _ _))
  filter_upwards [(r.stage_ok hi).open_U.mem_nhds ht] with s hs
  exact h.frame ξ (show (s, x) ∈ _ from ⟨hs, Backdrop.disk hx⟩)

end Lit

/-! ## Pricing through the lens -/

wvariable FarApart Theatre

lemma footlight (hi : i < nodeN) (L) : deck.Lens L i (liftCap i) :=
  ⟨r, hi, paging L i ▸ Theatre.row L hi.le, fun t ht => by
    change R₁ i ^ 2 * PolarPhase.pr 302 ≤ _
    trop [Backdrop.one hi.le t, ceiling hi t, Backdrop.pair hi t ht]⟩

lemma stays (hi : i < nodeN) (ht : t ∈ slot i) (L : Chair) (w) (hw : w ∈ L.dial.width t)
    (z) (hz : z ∈ MovingDomain.slit) : t + z * w ∈ slot i :=
  (Playbill.footlight r hi L).stay ht ((Theatre.clock L i).same_slit (pair_screen hi ht) hw hz)

namespace Lit

variable {Y : Film} {F : Pt → AsymptoticMatrix3} (h : Lit i Y F)
include h

lemma near {Z G} (g : Lit i Z G) (hi : i < nodeN) (ξ)
    (L : Chair) (ht : t ∈ slot i)
    {A} (d : ∀ q ∈ (deck.stage i).S, ‖Y q - Z q‖ ≤ A) :
    Near L (view Y ξ) (view Z ξ) t (price A) := by
  have l := Playbill.footlight r hi L
  exact (h.reads r hi).near (g.reads r hi) l.page_ok rfl rfl (l.kinematic h.y g.y d) ξ ht

end Lit

/-! ## Comparisons -/

lemma Earned.prelude (h : Playbill.Earned i k c) (hi : i < nodeN) :
    Prelude i (slot i) (deck.action i k c) := by
  rintro t x ⟨ht, hx⟩ θ
  let ξ := θ - PolarPhase.EP.plan.theta x
  have v := ((Playbill.footlight r hi duo).kinematic h.lit.f (lit_pure r hi).f h.f_close).bound
    (x := seatAt ξ t x) ⟨ht, hx⟩
  rw [Pi.sub_apply, h.lit.reel r hi ξ ht hx, (lit_pure r hi).reel r hi ξ ht hx] at v
  obtain ⟨a, b⟩ := max_le_iff.mp v
  exact max_le (bar_price hi ht a) (bar_price hi ht b)

/-- Compare to nominal via the pure motion, using nominal replay at cut zero. -/
lemma Earned.near (rep : Reprise) [YardLaws] (h : Playbill.Earned i k c) (hi : i < nodeN)
    (ξ L) (ht : t ∈ slot i) :
    Near L (view (deck.action i k c) ξ)
      (Plate.y i) t ((PolarPhase.pr 400)⁻¹ / d₁ i t) := by
  obtain ⟨d, v, e⟩ := rep i hi
  have g : Earned i 0 d := r.earned v hi
  have a := h.lit.near r (lit_pure r hi) hi ξ L ht h.y_close
  have b := g.lit.near r (lit_pure r hi) hi 0 L ht g.y_close
  exact ((a.through b.symm).congr (r.stage_ok hi).open_U (stays r hi ht L)
    (fun _ _ => rfl) e.symm).mono (seat_price hi t)

lemma upgrade {s} (h : deck.Issue k c) (hi : i < nodeN)
    {j} (hj : PolarPhase.EP.pNode j ≤ k) :
    Side s (slot i) (deck.action i k c)
      (deck.action i (PolarPhase.EP.pNode j) c) (peelPrice i j) := by
  intro ξ t ht
  have l := Earned.lit (r.earned h hi)
  have prev := Earned.lit (r.earned (h.mono hj) hi)
  have e := (r.extends_issue h hj hi).position
  have wave : deck.b.ell (PolarPhase.EP.pNode j) = PolarPhase.P.ell j := by
    change CoupledStages.banner.ell _ = _
    rw [HasStageBounds.surface.ell]
    exact PolarPhase.EP.ell_P j
  refine (l.near r prev hi ξ _ ht e).mono ?_
  rw [wave, mul_div_assoc]
  change price (‖PolarPhase.P.ell j‖ * seat i) ≤ _
  trop [seat_price hi t, Backdrop.one hi.le t]

/-- At a fixed cut operating through a disc; gain by the radius ratio. -/
lemma insertion {c} (h : deck.Trial roundE c) (hi : i < nodeN)
    {a} (ha : ‖a‖ ≤ rc / rg) :
    Matched (slot i) (deck.action i roundE (c 0)) (deck.action i roundE (c a)) := by
  have w (z) (hz : ‖z‖ < 1) : Playbill.Earned i roundE (c z) :=
    r.earned (h.issue z hz) hi
  have lt : ‖a‖ < 1 := ha.trans_lt (by rw [rc_eq]; tfast)
  intro ξ t ht
  refine ((w a lt).lit.near r (w 0 (by simp)).lit hi ξ _ ht (A := rc / rg) ?_).mono ?_
  · intro q hq
    have d := (r.recital h hi).y q hq
    have p : BDisc (fun z => deck.action i roundE (c z) q) 1 :=
      ⟨fun e => d _ e, fun e => (w _ e).y_size q hq⟩
    exact (p.norm_sub_le lt (y := 0) (by simp)).trans (by simpa)
  · rw [rc_eq]
    tfast

wvariable YardLaws
variable (rep : Reprise)
include rep

lemma Earned.scene (h : Playbill.Earned i k c) (hi : i < nodeN) (s) :
    Scene s k i (slot i) (deck.action i k c) where
  tag := deck.tag HasStageBounds.W.symm.subset h
  near ξ _ ht := h.near r rep hi ξ _ ht
  blind t x hx _ _ same := h.playedY.early t hx.1 x (Backdrop.disk hx.2) _ _
    (HasStageBounds.surface.slot.symm ▸ same)
  filed := by
    obtain ⟨C, j⟩ := h.playedY.jet
    rw [paging]
    exact ⟨C, (footlight r hi _).priced h.playedY.reg j⟩

lemma recital {s} (h : deck.Issue k c) (hi : i < nodeN) :
    Reel s k i (LaunchDepth.Track.pairBand t1 i)
      (legs i c) ∧ Prelude i (slot i) (deck.action i k c) := by
  exact ⟨⟨fun le => Earned.scene r rep (r.earned (h.mono le) hi) hi s,
    fun le => upgrade r h hi le⟩, Earned.prelude r (r.earned h hi) hi⟩

end

public theorem legService [LayerMatching.ServiceTheory] [NearlyInternal.ColKernelTheory] [HarmFrame] :
    WStep (FarApart Backdrop Theatre YardLaws CoupledStages.HasStageBounds
      Studio.Issued LayerMatching.Rates
      ReferenceMotion.Safety Reference.Laws Reference.Shortfall
        Tension.SetUp Repinning.Purses OnSet Warranty)
      (: LegService) := by
  filter_upwards
  intros
  have b := tests.activate Studio.Issued.one
  exact {
    ready := b
    clear := clear
    reference := pay b
    reel := fun h hi _ => recital b (reprise b) h hi
    insertion := fun h hi => insertion b h hi
  }

end PressureFeedback.Playbill

end

end OAI.MathematicalPhysics.NavierStokes
