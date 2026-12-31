module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Story
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Transfer.Proof
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Origins
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Material.Basics
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.Addendum
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Layout
public import OAI.Analysis.AsymptoticField.Flow.FlowDerivativeBounds
import OAI.Analysis.AsymptoticField.Flow.Peano
import OAI.Analysis.AsymptoticField.Derivative
import OAI.Analysis.AsymptoticField.Matrix
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.HyperfiniteJoining.Scope
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChamberSolution.Hours
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.Deep.DeepFilm
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Material.Tight
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.Analysis.AsymptoticField.Regular

/-!
# The harvest

Paper II A19. Along stable seed routes we can transport
the seam torus (flash), plant in straight labels at parking,
and then keep using those labels throughout. This doesn't require
any flow on the exterior of the seeds.

We obtain the straight material motion with bands (`Farm`), and
also the addenda in the two-way transfer conclusion on the actual
solution, notably the torus description and tension profits.
These latter parts do not require the full straight-label setup
with an anchor at parking. The profits are read from a particular
part of the (earlier than seam) winding motion.
-/

open OAI.Analysis.AsymptoticField.Flow OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.Stress
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.StandardScale
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace HarmonicTransfer

open Analysis.AsymptoticField Set Function
open scoped FastCol

/-! ## Transporting the bands -/

section
variable [Scale] {L : Vortex} {v : 𝓡 → AsymptoticVector3 → AsymptoticVector3}
variable {I : Set 𝓡} {s t : 𝓡} {x : AsymptoticVector3} {Y : AsymptoticVector3 → AsymptoticVector3}

namespace Vortex.Passage

variable (p : L.Passage v I) (hs : s ∈ I) (ht : t ∈ I)
include p hs ht

lemma inj : InjOn (L.sail v s t) {x | L.Seed s x} :=
  LeftInvOn.injOn (fun _ hx => p.back hs ht hx)

lemma spark {S} (h : {x | L.Spark s x} ⊆ Y '' S) :
    {x | L.Spark t x} ⊆ (L.sail v s t ∘ Y) '' S := by
  intro x (hx : L.Spark t x)
  obtain ⟨q, hq, e⟩ := h ((p.arrival ht hs hx.seed).spark hx)
  exact ⟨q, hq, by rw [comp_apply, e, p.back ht hs hx.seed]⟩

lemma vort {S} (h : support (L.base s).ω ⊆ Y '' S) :
    support (L.base t).ω ⊆ (L.sail v s t ∘ Y) '' S := by
  intro x hx
  obtain ⟨q, hq, e⟩ := h (p.persists_vort ht hs hx)
  exact ⟨q, hq, by rw [comp_apply, e, p.back ht hs (spark_of_vort hx).seed]⟩

lemma carry (ry : RegularAt Y x) (hx : L.Seed s (Y x)) {w}
    (e : (L.base s).W (Y x) = dirDerivWithin univ w Y x) :
    (L.base t).W (L.sail v s t (Y x)) = dirDerivWithin univ w (L.sail v s t ∘ Y) x := by
  rw [(p.arrival hs ht hx).tangent, e]
  exact ((p.smooth hs ht hx).cdr.dirDerivWithin_comp ry.cdr (mapsTo_univ ..) _).symm

end Vortex.Passage

namespace Material

open Vortex

/-- The bands transport with a passage. -/
public lemma Planted.carry (p : L.Passage v I) (hs : s ∈ I) (ht : t ∈ I)
    {G} (h : Planted G L s Y) (y : ∀ x ∈ G.band 9, RegularAt Y x) :
    Planted G L t (L.sail v s t ∘ Y) := by
  have j {x} (hx : x ∈ G.band 9) := seed_of_W (h.live x hx)
  have k {x} (hx : x ∈ G.band 9) := p.arrival hs ht (j hx)
  exact {
    inj := (p.inj hs ht).comp h.inj (fun _ hx => j hx)
    det _ hx := det_jacobianWithin_comp_one (k hx).det (h.det _ hx)
    live _ hx := p.persists_W hs ht (h.live _ hx)
    tangent _ hx := p.carry hs ht (y _ hx) (j hx) (h.tangent _ hx)
    weight _ hx := (k hx).weight.trans (h.weight _ hx)
    vort _ hx := by rw [comp_apply, (k hx).vort, h.vort _ hx, dirDerivWithin_smul_dir, (k hx).tangent]
    spark := p.spark hs ht h.spark
    vort_support := p.vort hs ht h.vort_support
  }

variable {A B : ℝ} {d : Thread}

lemma Flash.seed (h : Flash A d Y L s) {q} (hq : q ∈ d.slab) : L.Seed s (Y q) := by
  apply seed_of_W
  rw [h.tangent q hq]
  exact h.toWrap.live hq

lemma Flash.raise (h : Flash A d Y L s) (cost : A ≤ B) :
    Flash B d Y L s :=
  { h with toWrap := h.toWrap.raise cost }

end Material
end

/-! ## Buying a motion -/

namespace JoinedLayer

open Metric Vortex Material

section
variable [Scale] [Params] [Page]

def ride (s : 𝓡) (Y : AsymptoticVector3 → AsymptoticVector3) (t : 𝓡) := Page.layer.sail Page.v s t ∘ Y

/-- A chart of material labels on one slice, ready for carrying:
the range consists of seeds. -/
structure Root (A : ℝ) (s : 𝓡) (S : Set AsymptoticVector3)
    (Y : AsymptoticVector3 → AsymptoticVector3) : Prop where
  date : s ∈ Page.day
  region : IsOpen S
  seeds : ∀ x ∈ S, Page.layer.Seed s (Y x)
  reg : RegularOn Y S
  price : ∀ x ∈ S, Soft A Y x

variable {A : ℝ} {s t : 𝓡} {S : Set AsymptoticVector3} {Y : AsymptoticVector3 → AsymptoticVector3}

variable [BufferedCylinder.Day] [Story]

lemma Root.regular (h : Root A s S Y) :
    RegularOn (uncurry (ride s Y)) (Page.day ×ˢ S) :=
  (Story.passage.travels h.date).comp
    (RegularOn.id.fst.prod (h.reg.comp RegularOn.id.snd fun _ hx => hx.2))
    fun _ hx => ⟨hx.1, h.seeds _ hx.2⟩

lemma Root.speed (h : Root A s S Y) (ht : t ∈ Page.day) {x} (hx : x ∈ S) :
    dirDerivWithin univ (1, 0) (uncurry (ride s Y)) (t, x) =
      Page.layer.current Page.v t (ride s Y t x) :=
  (hasDerivAt_dirDerivWithin_left (h.regular.regAt
    ((Story.full.openI.prod h.region).mem_nhds ⟨ht, hx⟩)).diff).unique
      (Story.passage.speed h.date ht (h.seeds _ hx))

namespace Chronicle

variable {C : ℝ} {I : Set 𝓡}
variable (f : Chronicle C C I)
include f

omit [Story] [BufferedCylinder.Day] in
lemma current (ht : t ∈ I) {x} (hx : Page.layer.Seed t x) :
    JetBound (priceBaseDirs (C ^ 30) (spanWidth t))
      (uncurry (Page.layer.current Page.v)) (t, x) (C ^ 30) := by
  have w := f.write _ ht
  have j := (w.ambient _ hx).jet.add (w.b x).jet
  rw [max_self] at j
  exact j.congr (Filter.Eventually.of_forall fun y => by
    simp only [uncurry, Vortex.current, Raw.vel, one_smul])

/-- Given stability along the seed trajectory, velocity jets along
it and a joint jet at destination, buy a joint flow jet. -/
lemma operate (hs : s ∈ I) (ht : t ∈ I) {x} (hx : Page.layer.Seed s x) :
    PositiveOrderJetBound (priceBaseDirs (C ^ 121) (spanWidth t))
      (uncurry (Page.layer.sail Page.v s)) (t, x)
      (closedBall 0 (C ^ 91)⁻¹) := by
  have sub := f.ord.uIcc_subset hs ht
  obtain ⟨y, hy, rfl, stable⟩ := f.carries sub hx
  have p := Story.passage
  have a := f.large
  have d := spanWidth_pos t
  have field r (hr : r ∈ uIcc s t) := f.current (sub hr) (x := y r) (by
    rw [(p.good (f.sub hs) (f.sub ht) hx).eq hy rfl hr]
    exact (p.arrival (f.sub hs) (f.sub (sub hr)) hx).seed)
  refine CFlowJetTheory.flow Story.full.openI p.interval p.reg (f.sub hs) (f.sub ht) hy stable
    (by trop [a]) (by trop [a]) (by trop [a]) (by trop [a, d])
    (fun r hr => fix_date (field r hr) (by trop [a]) (spanWidth_pos r).le)
    ((field t right_mem_uIcc).mono_set ?_)
    (by trop [a]) (by trop [a, Story.duration _ (f.sub hs) _ (f.sub ht)])
    (by trop [a, d, spanWidth_le t])
  exact prod_mono (closedBall_subset_closedBall (by trop [a, d]))
    (closedBall_subset_closedBall (by trop [a]))

/-- Composition: from the flow to the motion rooted on the chart. -/
lemma bill {B} (big : C ^ 121 ≤ A) (cost : A ^ 3 ≤ B) (hs : s ∈ I)
    (h : Root A s S Y) ⦃t⦄ (ht : t ∈ I) {x} (hx : x ∈ S) :
    Bill B (spanWidth t) (uncurry (ride s Y)) t x ∧
      Bill B (spanWidth t) (uncurry Page.v) t (ride s Y t x) := by
  have c := f.large
  have a : 1 ≤ A := by trop [c, big]
  have b : 0 < B := by trop [a, cost]
  have d := spanWidth_pos t
  have seed := h.seeds _ hx
  have endseed : Page.layer.Seed t (ride s Y t x) :=
    (Story.passage.arrival h.date (f.sub ht) seed).seed
  have pay : C ^ 30 ≤ B := by trop [c, big, cost]
  refine ⟨?_, ((f.write _ ht).ambient _ endseed).weaken (by trop [c]) d.le pay⟩
  have op := f.operate hs ht seed
  replace op := op.mono (Q' := {v | ‖v‖ ≤ (C ^ 30)⁻¹})
    (fun _ hv => (mem_closedBall_zero_iff.mp hv).trans (by trop [c]))
  have j : PositiveOrderJetBound (priceBaseDirs B (spanWidth t)) (uncurry (ride s Y)) (t, x)
      {v | ‖v‖ ≤ (C ^ 30)⁻¹} := by
    refine op.comp (f := fun z => (z.1, Y z.2)) (x := (t, x)) (PositiveOrderJetBound.prod ?_ ?_)
      (fun _ hu _ hv => um_add hu hv)
    · exact positiveOrderJetBound_fst (mem_closedBall_self (by trop [c, d]))
        fun _ hz => closedBall_subset_closedBall (by trop [c, d, big, cost]) hz.1
    · exact ((h.price _ hx).fine a (one_le_pow₀ c)).comp_snd
        fun _ hz => closedBall_subset_closedBall (by trop [c, big, cost]) hz.2
  constructor
  · exact (j.mono (fun _ hv => (show ‖_‖ ≤ (C ^ 30)⁻¹ from hv).trans (by trop [c, pay]))).cjet
      ((Story.bounds _ (f.sub ht) _ endseed).trans (by trop [c, pay]))
  · have cur := fix_date (f.current ht endseed) (by trop [c]) d.le
    rw [um_box_eq] at j
    -- For one time derivative we can use the endpoint
    -- spatial velocity jet; no time compression penalty.
    have lip := cur.comp (f := uncurry (ride s Y)) (x := (t, x)) j
    refine ((fix_date lip b d.le).mono pay).congr ?_
    exact (h.region.eventually_mem hx).mono fun _ hy => h.speed (f.sub ht) hy

/-- Transport a seam flash. Transport and buy the torus itself on the
whole day. The same lemma starting the budget at parking will also
give a cheap flash at parking to recover straight coordinates. -/
lemma migrate {d B} (big : C ^ 121 ≤ A) (cost : A ^ 3 ≤ B) (hs : s ∈ I)
    (h : Flash A d Y Page.layer s) :
    Transfer.Flock B d I Page.layer.base Page.layer.omega1 Page.v (ride s Y) ∧
    ∀ t ∈ I, Flash B d (ride s Y t) Page.layer t := by
  have s₀ := f.sub hs
  have root : Root A s d.slab Y :=
    ⟨s₀, d.isOpen_slab, fun _ hq => h.seed hq, h.regular, h.price⟩
  have reg := root.regular.mono (prod_mono f.sub Subset.rfl)
  have bills := f.bill big cost hs root
  have p := Story.passage
  have y {q} (hq : q ∈ d.slab) := (h.price q hq).reg
  have det {t q} (ht : t ∈ I) (hq : q ∈ d.slab) :
      (jacobianWithin univ (ride s Y t) q).det = (jacobianWithin univ Y q).det :=
    det_jacobianWithin_comp_left (p.arrival s₀ (f.sub ht) (h.seed hq)).det (y hq).diff
  have w {t q} (ht : t ∈ I) (hq : q ∈ d.slab) :=
    (p.arrival s₀ (f.sub ht) (h.seed hq)).weight
  have stripes {t u q r} (ht : t ∈ I) (hu : u ∈ I) (hq : q ∈ d.slab) (hr : r ∈ d.slab)
      (e : q 2 = r 2) :=
    (w ht hq).trans ((h.stripes q hq r hr e).trans (w hu hr).symm)
  have flashes (t) (ht : t ∈ I) : Flash B d (ride s Y t) Page.layer t := by
    have t₀ := f.sub ht
    have high := h.raise (show A ≤ B by trop [h.large, cost])
    exact {
      toGraded := high.toGraded
      regular := reg.holdLeft ht
      price _ hq := (bills ht hq).1.freeze (by trop [high.large]) (spanWidth_pos t).le
      det _ hq := by rw [det ht hq]; exact high.det _ hq
      embedded _ hq _ hr :=
        ((p.inj s₀ t₀).eq_iff (h.seed hq) (h.seed hr)).trans (h.embedded _ hq _ hr)
      tangent _ hq := p.carry s₀ t₀ (y hq) (h.seed hq) (h.tangent _ hq)
      core _ hq := (w ht hq.1).trans (h.core _ hq)
      a_range x := by
        by_cases hz : (Page.layer.base t).a x = 0
        · rw [hz]; exact ⟨le_rfl, zero_le_one⟩
        rw [← (p.arrival t₀ s₀ (spark_of_a hz).seed).weight]
        exact h.a_range _
      stripes _ hq _ hr := stripes ht ht hq hr
      spark := p.spark s₀ t₀ h.spark
      vorticity := p.vort s₀ t₀ h.vorticity
    }
  refine ⟨?_, flashes⟩
  exact {
    regular := reg
    speed _ ht _ hq := root.speed (f.sub ht) hq
    bird t ht :=
      have g := flashes t ht
      ⟨g.toWrap, g.tangent, g.core, g.a_range,
        fun _ hx => g.spark (spark_of_a hx),
        fun _ hx => g.spark (spark_of_omega1 hx), g.vorticity⟩
    stripes _ ht _ hu _ hq _ hr := stripes ht hu hq hr
    jac _ ht _ hu _ hq := (det ht hq).trans (det hu hq).symm
    cost _ ht _ hq := (bills ht hq).1
    local_fee _ ht _ hq := (bills ht hq).2
  }

end Chronicle
end

/-! ## Ignition at the seam -/

open ChamberSolution

section
variable [p : Params]
wvariable FarApart PromptSet FromArchive Launch.Ready

lemma ignite :
    Flash (Real.exp (p.B 264)) Launch.palette (Launch.chart Final.prompt) Page.layer seam := by
  have f := Launch.Ready.flash PromptSet.ok
  have e := FromArchive.shows.agrees (first_hours seam_first)
  exact ⟨f.toWrap, e.base ▸ f.tangent, e.base ▸ f.core, e.base ▸ f.a_range,
    e.base ▸ f.stripes, fun _ hx => f.spark (Spark.congr hx e), e.base ▸ f.vorticity⟩

end

open BufferedCylinder Day Transfer

/-! ## Physical material torus for two-way transfer -/

public theorem fields :
    WStep (FarApart Story Tock Recorded
      PromptSet FromArchive Launch.Ready
      DayOK Dates AppointmentOK BufferedCylinder.Pieces SeasonSet FromRT)
      (: Fields) := by
  filter_upwards
  intros
  refine ⟨?_, ?_, ?_⟩
  · have s := Tock.archive (first_hours seam_first)
    rw [Recorded.domain, Recorded.body, Recorded.omega1, Recorded.ambient]
    exact ⟨_, _, (Story.full.migrate le_rfl (by tfast) s (ignite.raise (by tfast))).1⟩
  · rw [Recorded.domain]
    refine ⟨dayRate ^ 30, ⟨by tfast, by tfast⟩, ?_⟩
    unfold Eulerian
    rw [Recorded.body, Recorded.omega1, Recorded.b1]
    exact fun s hs => (Story.full.write s hs).toStatements
  · -- Cold start: at launch we can read directly from
    -- the first winding stage.
    intro x
    rw [Recorded.body, ← Recorded.launch, Tock.launch, AppointmentOK.launch]
    have lp := (Dates.launch_lt (Nat.zero_le _)).le
    have h := (Pieces.whole SeasonSet.valid).first.curl _
      (HyperfiniteJoining.left_mem_stage lp) x
    have mem : Day.launch ∈ rtStage := by
      rw [rtStage, AppointmentOK.launch]
      exact HyperfiniteJoining.left_mem_stage ((Dates.launch_lt le_rfl).le.trans Dates.park_lt.le)
    rw [(FromRT.shows.agrees mem).base]
    exact (h.trans (Deep.size_le _)).trans (by tfast)

end JoinedLayer

/-! ## Straight material carriers -/

namespace Material
open JoinedLayer ChamberSolution

wvariable PromptSet

/-- Thread identification at the seam (used to relate other seam
features to bands). -/
public class Graft [Farm] [Launch] : Prop where
  palette : Farm.thread = Launch.palette
  seamChart : ∀ q ∈ Farm.thread.below 9, Farm.Y (seam, Farm.chart q) = Launch.chart Final.prompt q

end Material

namespace JoinedLayer
open Material ChamberSolution Ground BufferedCylinder Day

public theorem farm :
    WStep (FarApart Story Tock PromptSet FromArchive Launch.Ready Dates Tick Evolving GroundLaw)
      (Farm FarmLaw : Graft) := by
  filter_upwards with p
  intros
  have s : seam ∈ lateDay :=
    ⟨Tock.archive (first_hours seam_first), .inl
      ((Dates.park_lt.le.trans (Tick.tip.trans Tick.fold).le).trans entry_seam.le)⟩
  have k := Story.parked
  have m := Story.late
  have w := m.write park k
  have a := GroundLaw.straight
  -- Recover the bands: transport from the seam back
  -- to parking, then reconcile with the straight labels.
  let toll := Real.exp (p.B 270)
  have n : Noon toll Launch.palette (ride seam (Launch.chart Final.prompt) park)
      Page.layer park Ground.S Y₀ :=
    ⟨(m.migrate le_rfl (by tfast) s (ignite.raise (by tfast))).2 _ k,
      a, Evolving.evolving.reg.holdLeft (HyperfiniteJoining.zero_mem_scope k.1),
      fun x => Soft.raise ((w.raw x).freeze (by tfast) (spanWidth_pos park).le)
        (by tfast) (by tfast)⟩
  obtain ⟨G, Z, g, layout, span, planted, aligned⟩ := n.plant (C := fieldCost) (by tfast)
  -- Carrying these labels: whole-day motion with
  -- cheap bills from parking on.
  have root : Root toll park (G.band 9) Y₀ :=
    ⟨k.1, (g.open_band _).isOpen, fun _ hx => Vortex.seed_of_W (planted.live _ hx),
      a.regular.mono span, fun _ hx => (a.price _ (span hx) (planted.live _ hx)).2⟩
  let harvest : Farm := ⟨G, Launch.palette, Z, uncurry (ride park Y₀)⟩
  refine ⟨harvest, ⟨g, layout, ?_, fun _ hx => ⟨span hx, cflow_self⟩, ?_⟩, rfl, ?_⟩
  · exact ⟨root.regular, fun _ ht _ hx => root.speed ht hx,
      fun _ ht => planted.carry Story.passage k.1 ht fun _ hx => (root.price _ hx).reg⟩
  · intro t ht
    have w := (m.write t ht).toStatements
    have b {x} (hx : x ∈ G.band 9) := m.bill (B := fieldCost) (by tfast) (by tfast) k root ht hx
    exact ⟨w.weaken (by tfast) (spanWidth_pos t).le (by tfast),
      fun _ hx => (b hx).2, fun _ hx => (b hx).1⟩
  · -- Identification at seam. Carry down, then up,
    -- agrees with identity there.
    intro q hq
    have e : Y₀ (Z q) = Page.layer.sail Page.v seam park (Launch.chart Final.prompt q) :=
      aligned hq.1
    change Page.layer.sail Page.v park seam (Y₀ (Z q)) = _
    rw [e, Story.passage.back s.1 k.1 (ignite.seed hq.1)]

end JoinedLayer

/-! ## Tension profits -/

public section
namespace Transfer

open Program JoinedLayer BufferedCylinder

theorem dipLaw :
    WStep (Reference SignalOK Excursions PaidOK) (: DipLaw) := by
  filter_upwards
  intros
  constructor <;> rw [Reference.dip]
  · exact SignalOK.dip_regular
  · exact SignalOK.dip_jet
  · exact fun h => SignalOK.dip_supp h
  · exact SignalOK.dip_bound
  · exact PaidOK.peak
  · exact Excursions.gamma

theorem work :
    WStep (FarApart Dates AppointmentOK PaidOK Payout
      Reference SeasonSet FromRT Recorded)
      (: Work) := by
  filter_upwards
  intros
  constructor
  intro y hy live t _
  let I := Icc Day.park tEnd
  have sp : Signal.launch ≤ Day.park := AppointmentOK.launch.trans_le (Dates.launch_lt le_rfl).le
  have lp : Nominal.launch ≤ Day.park := Reference.launch.trans_le sp
  have sub : I ⊆ Icc Nominal.launch Slot.last :=
    Icc_subset_Icc lp ((show tEnd ≤ 1 by norm_num [tEnd]).trans Slot.one_lt_last.le)
  have rt : I ⊆ rtStage :=
    (Icc_subset_Icc sp le_rfl).trans HyperfiniteJoining.Icc_subset_stage
  let L := Tale.layer Final.season
  have base {s} (hs : s ∈ I) : Event.body s = L.base s := by
    rw [Recorded.body]
    exact (FromRT.shows.agrees (rt hs)).base
  rw [Recorded.body, Recorded.ambient] at hy
  have field : CTraj (L.current command) y I :=
    (hy.mono sub).congr_field fun _ hs => congrFun (FromRT.shows.flow (rt hs)).symm _
  have g := earn SeasonSet.valid y (fun s => clen ((Event.body s).W (y s))) field
    (fun s hs => (base hs) ▸ live s (sub hs))
    (fun s hs => by rw [base hs]) lp t
  rw [profit, Reference.dip]
  refine ⟨g.1, fun ht => lt_of_lt_of_le (by tfast) (g.2 ?_)⟩
  exact (PaidOK.cut.trans PaidOK.before).le.trans
    ((show tEnd ≤ 0.4 by norm_num [tEnd]).trans ht)

end Transfer
end
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
