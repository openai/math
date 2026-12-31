module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ApertureScript.Press
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ApertureScript.PitchP
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ApertureScript.PitchQ
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Datebook
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Reception
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Agenda
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.RoomLaw
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.EnergyPaymentForClockProbe
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Orr.Schedule
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Tread
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Stroke.Energy

/-!
# Open the four presses

Physical units, density bills, and banner widths at the four
tilted islands, at their actual slots. Quantities fixed here once
for all sales. In Q print using the dark-mode gate for the dial
regardless of whether the desk itself has the extra color.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ApertureScript

open Analysis.AsymptoticField Set Orr LeadingFrame NonlinearStack MovingDomain StressInverse Press
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

section

open Material Cadence

variable [Params]

section

wvariable CoupledStages.Harp CoupledStages.StageGeometry Badge

abbrev EPdesk := CoupledStages.desk .duo

def early : Press CoupledStages.world 16 1 :=
  ⟨scoreI, pad angI, CoupledStages.banner, CoupledStages.focus.isle, 11, 12,
    fun _ => landI, fun _ => hotI, fun _ => seatI EPdesk, fun _ => id⟩

wvariable RP.Harp RP.BannerID Farm

def focus : Press RP.world 5 1 :=
  ⟨scoreI, angI, RP.banner, RP.focus.isle, 0, 1,
    fun _ => landI, fun _ => hotI, fun _ => seatI RP.desk, fun _ => id⟩

def steady : Press RP.world 5 3 :=
  ⟨scoreO, angO, RP.banner, RP.halo.isle, 4, 5, fun _ => landO, fun _ => hotO, seatO, sendO⟩

class BourseP : Prop where
  early : early.Open EPdesk (fun _ => speedEP)
  focus : focus.Open RP.desk speedRP
  steady : steady.Open RP.desk speedRP

end

section

open FinalInsertion

wvariable Radio InsertionBounds FinalInsertion.Room Stage Gates Badge
  Farm LaunchLabels.Address BufferedCylinder.Day Act Collars

def pressQ : Press Room.world 16 6 :=
  ⟨tuneQ, angQ, flag true, Radio.isle, 0, 1, landQ, hotQ, seatQ, fun _ => id⟩

class BourseQ : Prop where
  active (dark) : pressQ.Open (desk dark) (fun _ => fee)

end

section

variable {I : Type} [Fintype I] [DecidableEq I] {n J : ℕ}
  {w : World I} {p : Press w J n}
variable [Isle.Theory]

private theorem opening (p : Press w J n) {d : ProbeBudget} {fee : Slot J → ℝ}
    {l l' : Pantry w} {r t N}
    (hm : Motor.Matches d (p.B.score w 1) l)
    (hb : p.B.Heading l)
    (hr : p.isle.Ready p.B l' t r N)
    (hs : p.isle.start ≤ p.slot.castSucc) (hn : p.slot.succ ≤ N)
    (play : p.c.Plays p.a p.B p.isle p.clock p.slot)
    (pay : Returns p.isle p.slot (p.c.heard p.a) p.c p.land p.seat p.send)
    (land : ∀ i, p.land i ⊆ p.B.W)
    (market : ∀ i, Market (p.land i) (p.hot i) (p.lane i).room)
    (width : p.B.xdirs ⊆ deskCaps d)
    (speed : ‖p.c.ε‖⁻¹ * tab d / ‖p.ell‖ ^ 2 ≤ fee p.slot) :
    p.Open d fee where
  world := hb.world
  W := hb.W.symm
  op := hm.patch.theater.op
  inset := hm.inset
  ell := hb.ell _
  plays := play
  subset i := (land i).trans hb.W.symm.subset
  market := market
  facts := ⟨_, _, hr.slot hs hn⟩
  book _ := hr.book hs hn
  returns := pay
  time := hm.patch.theater.dom.symm
  caps := width
  speed := speed

end

private theorem caps {I : Type} {J : ℕ} {b : Banner I J}
    {d : ProbeBudget}
      (h : ∀ i, ‖(if i = 2 then Geo.rod d.tier.payZ else Geo.rod d.tier.H)‖ ≤ ‖b.dx i‖) :
    b.xdirs ⊆ deskCaps d :=
  fun v hv => (Banner.dx_le h v).trans hv

section

wvariable RP.Ink RP.Hosted

private theorem capsRP : RP.banner.xdirs ⊆ deskCaps RP.desk := by
  intro v hv
  change ‖cap _ _ _‖ ≤ _
  rw [RP.Hosted.tier]
  exact (congrArg norm (RP.dx_cap v).symm).trans_le hv

wvariable Lamp HarmonicTransfer.FarApart

private theorem speed_RP (i : Slot 5) :
    ‖εP‖⁻¹ * tab RP.desk / ‖RP.banner.ell i.castSucc‖ ^ 2 ≤ speedRP i := by
  rw [RP.Ink.surface.uses.ell]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  rw [Lamp.epsP.2, tab, RP.Hosted.tier]
  trop

end

omit [Scale] [Params] in
theorem openP [Isle.Theory] :
    WStep (HarmonicTransfer.FarApart Lamp RoomsP
      CoupledStages.HasStageBounds CoupledStages.CastTicket
        CoupledStages.Concert CoupledStages.Hosted CoupledStages.Shape
      RP.Ink RP.CastTicket RP.Concert RP.Hosted RP.Shape
      PlaybackP ReturnsP) (: BourseP) := by
  filter_upwards with p
  intros
  have li := Lamp.landI.trans <| sdiff_subset.trans (yard_mono (by norm_num : (6.23 : ℝ) ≤ 8))
  constructor
  · refine opening early (CoupledStages.Shape.matched .duo) (CoupledStages.Shape.heading .duo)
      CoupledStages.Concert.focus.ready ?_ (by exact le_rfl)
      PlaybackP.ie ReturnsP.ep
      (fun _ => li.trans CoupledStages.HasStageBounds.W.symm.subset) (fun _ => RoomsP.marketI) ?_ ?_
    · change CoupledStages.focus.start ≤ 12
      rw [CoupledStages.CastTicket.f_start]; decide
    · apply caps
      intro i
      change _ ≤ ‖CoupledStages.banner.dx i‖
      rw [CoupledStages.HasStageBounds.surface.uses.dx, CoupledStages.Hosted.tier]
      change _ ≤ ‖PolarPhase.spatial _ _ i‖
      fin_cases i <;> simp [PolarPhase.spatial, Geo.norm_rod (Real.exp_pos _), -Real.exp_le_exp]
      trop
    · change ‖εP‖⁻¹ * tab (CoupledStages.desk .duo) / ‖CoupledStages.banner.ell 12‖ ^ 2 ≤ _
      rw [CoupledStages.HasStageBounds.surface.uses.ell]
      change _ / ‖PolarPhase.EP.terms.ell (PolarPhase.EP.pNode 1)‖ ^ 2 ≤ _
      rw [PolarPhase.EP.ell_P]
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      rw [Lamp.epsP.2, tab, CoupledStages.Hosted.tier]
      trop
  · refine opening focus RP.Shape.matched RP.Shape.heading
      RP.Concert.focus.ready ?_ (by exact le_rfl)
      PlaybackP.ir ReturnsP.rp
      (fun _ => li.trans RP.Ink.W.symm.subset) (fun _ => RoomsP.marketI) capsRP (speed_RP _)
    change RP.focus.start ≤ 1
    rw [RP.CastTicket.f_start]; decide
  · have lo : landO ⊆ yard 8 := yard_mono (by norm_num)
    refine opening steady RP.Shape.matched RP.Shape.heading
      RP.Concert.halo.ready ?_ (by exact le_rfl)
      PlaybackP.ore ReturnsP.halo
      (fun _ => lo.trans RP.Ink.W.symm.subset) (fun _ => RoomsP.marketO) capsRP (speed_RP _)
    change RP.halo.start ≤ 5
    rw [RP.CastTicket.h_start]; decide

open FinalInsertion

omit [Scale] [Params] in
theorem openQ [Isle.Theory] :
    WStep (HarmonicTransfer.FarApart GridOK StationLaw
      Lamp RoomsQ Location FinalInsertion.Settled Tuned
      Master.Law Receives Heard PlaybackQ ReturnsQ) (: BourseQ) := by
  filter_upwards with p
  intros
  suffices h : pressQ.Open (desk true) (fun _ => fee) from
    ⟨fun _ => ⟨h.toGood, h.time, h.caps, h.speed⟩⟩
  have e : pressQ.isle = relay.isle := Heard.isle
  refine opening pressQ (Tuned.both true) (Tuned.heading true) (Receives.ready true)
    ?_ (by exact le_rfl) (e.symm ▸ PlaybackQ.plays true) (e.symm ▸ ReturnsQ.q)
    landQ_world RoomsQ.market ?_ ?_
  · change Radio.isle.start ≤ 1
    rw [Receives.start]; decide
  · apply caps
    intro i
    change _ ≤ ‖Room.dxStatic i‖
    rw [desk_tier]
    split <;> rw [Geo.norm_rod (Real.exp_pos _)]
    · subst i
      exact le_trans (by trop) Location.dx_z
    · exact (Location.rates i).1
  · change ‖εQ‖⁻¹ * tab (desk true) / ‖Master.ell 1‖ ^ 2 ≤ _
    rw [Master.Law.order.norm_ell, Lamp.epsQ.2, tab, desk_tier, fee]
    trop

end

/-!
## Lane batching for O

There is one island (`steady`) where we have to transmit invoices
through doubly retarded clearances, and combine deliveries from
all lanes before getting a good error. Here we isolate the slightly
delicate operation this entails: passing a double sum with a free
slope variable through each clearance and its tangent ODE solver.

* The clearance operator at a fixed label not only preserves sums
  with jointly near-internal terms; it preserves the entire
  "presentation as sum" predicate (`Parts`).
* Hence one doesn't have to establish joint bounds on passed terms
  where there is no activation of those clearances — nor prove that
  the realized stresses as functions of (slot, beat, slope) are
  consistently specified off the aperture tags.
-/

open Stroke

private structure Ferry (D : Set 𝓡) (g : Route) : Prop where
  parts {a b f p} :
    Parts D a b f p → Parts D a b (g f) (fun i => g (p i))
  reg {f} : RegularOn f D → RegularOn (g f) D
  scale {c : 𝓡} {f F} : RegularOn f D → EqOn F (c • f) D → EqOn (g F) (c • g f) D

namespace Ferry

variable {D : Set 𝓡} {g : Route}

private lemma comp {g' : Route} (hg : Ferry D g) (hg' : Ferry D g') :
    Ferry D (g ∘ g') :=
  ⟨fun h => hg.parts (hg'.parts h),
    fun h => hg.reg (hg'.reg h), fun h e => hg.scale (hg'.reg h) (hg'.scale h e)⟩

private lemma add (hg : Ferry D g) {f f'} (hf : NearlyInternalOn f D) (hf' : NearlyInternalOn f' D) :
    EqOn (g (f + f')) (g f + g f') D := by
  let p (j : 𝓡) := if j = 0 then f else f'
  have h : NearlyInternalOn (fun z : 𝓡 × 𝓡 => p z.2 z.1) (D ×ˢ irange 0 1) :=
    (NearlyInternalOn.id.snd.ite_int_eq (.const 0) (fun _ hz => hz.2.1) (fun _ _ => cInt.zero_mem)
      (hf.comp NearlyInternalOn.id.fst (fun _ hz => hz.1.1))
      (hf'.comp NearlyInternalOn.id.fst (fun _ hz => hz.1.1))).congr
      fun _ _ => ite_apply ..
  have u : Parts D 0 1 (f + f') p := by
    refine ⟨h, fun t ht => ?_⟩
    rw [isum_head cInt.zero_mem zero_le_one
      (h.comp ((NearlyInternalOn.const t).prod NearlyInternalOn.id)
      (fun _ hj => ⟨ht, hj⟩)), zero_add, isum_singleton cInt.one_mem]
    simp [p]
  intro t ht
  have v := hg.parts u
  rw [v.eq t ht, isum_head cInt.zero_mem zero_le_one
    (v.slice ht), zero_add, isum_singleton cInt.one_mem]
  simp [p]

variable {I : Type} [Fintype I] [DecidableEq I] {n J : ℕ}
  {w : World I} {p : Press w J n}

/-- Passing through both sums. -/
private lemma haul {x : AsymptoticVector3} {i : Fin n} {f : Liquid}
    (hg : Ferry D (p.send x))
    (hf : NearlyInternalOn (Function.uncurry (f x)) ((p.lane i).keys ×ˢ univ))
    (hr : NearlyInternalOn (fun b => (p.lane i).rate b x) (p.lane i).keys)
    (hs : (p.seat i x).Good D) :
    let F := (p.seat i x).deliver p.c.mesh ((p.lane i).beats x) (f x)
    NearlyInternalOn F D ∧ EqOn (p.send x F)
      (p.trail x i (fun b j => f x b (p.c.mesh.slope j))) D := by
  intro F
  let m := p.c.mesh
  let q b j := (m.width j * f x b (m.slope j)) • p.tone x i b j
  let s b t := isum (-m.J) m.J fun j => q b j t
  let X := D ×ˢ (p.lane i).keys
  have h : NearlyInternalOn (fun z : (𝓡 × 𝓡) × 𝓡 => q z.1.2 z.2 z.1.1) (X ×ˢ m.keys) := by
    have slope : NearlyInternalOn (fun z => m.slope z.2) (X ×ˢ m.keys) :=
      m.ni_slope.comp NearlyInternalOn.id.snd (fun _ hz => hz.2)
    have r : NearlyInternalOn (fun z => (p.lane i).rate z.1.2 x) (X ×ˢ m.keys) :=
      hr.comp NearlyInternalOn.id.fst.snd fun _ hz => hz.1.2
    have a := hs.probe.ni.comp (NearlyInternalOn.id.fst.fst.prod (r.prod slope))
      (fun _ hz => ⟨hz.1.1, trivial⟩)
    have b := hf.comp (NearlyInternalOn.id.fst.snd.prod slope) (fun _ hz => ⟨hz.1.2, trivial⟩)
    have c := ((m.ni_width.comp NearlyInternalOn.id.snd (fun _ hz => hz.2)).mul b).smul a
    exact c
  have outer : Parts D 0 (p.lane i).top F s := ⟨h.isum, fun _ _ => rfl⟩
  refine ⟨outer.ni, fun t ht => ((hg.parts outer).eq t ht).trans (isum_congr ?_)⟩
  intro b hb
  have map : MapsTo (fun z : 𝓡 × 𝓡 => ((z.1, b), z.2)) (D ×ˢ m.keys) (X ×ˢ m.keys) :=
    fun _ hz => ⟨⟨hz.1, hb⟩, hz.2⟩
  have h' := h.comp ((NearlyInternalOn.id.fst.prod (.const b)).prod NearlyInternalOn.id.snd) map
  have inner : Parts D (-m.J) m.J (s b) (q b) := ⟨h', fun _ _ => rfl⟩
  refine ((hg.parts inner).eq t ht).trans (isum_congr fun j _ => ?_)
  have tone : RegularOn (p.tone x i b j) D :=
    let h' := hs.probe.comp (RegularOn.id.prod (.const ((p.lane i).rate b x, m.slope j)))
      (fun _ (hu : _ ∈ D) => ⟨hu, trivial⟩)
    h'
  exact hg.scale tone (c := m.width j * f x b (m.slope j)) (F := q b j) (fun _ _ => rfl) ht

private lemma cup
    (hw : w.OK) (u : SingleAngleGeometry w) {x : Venue I} (hx : x.1 ∈ w.W)
    {s : Stroke} {ν} (hs : s.Good w.U)
    (hp : s.Solver w.U w.start ν (u.pathSolve x)) :
    Ferry w.U (s.via (u.pathSolve x) w.start) where
  parts h := h.via hw u hx hs hw.start
  reg := hp.via_reg hs hw.start
  scale hf he _ ht := hp.via_smul hs hw.start hf ht he

end Ferry

variable [Params]

wvariable BourseP StampsP

private lemma ferry {x} (hx : x ∈ landO) : Ferry RP.world.U (steady.send x) := by
  have h := BourseP.steady
  have hg := StampsP.stamp
  rw [← h.time] at hg
  have hw : (x, (0 : PolarPhase.KP → 𝓡)).1 ∈ RP.world.W := h.subset 0 hx
  exact (Ferry.cup h.world _ hw (hg.first.good x hx) (hg.first.solver x hx)).comp
    (Ferry.cup h.world _ hw (hg.next.good x hx) (hg.next.solver x hx))

private def sent (f : Fin 3 → Liquid) (x : AsymptoticVector3) (i : Fin 3) :=
  (pierO.seat i x).deliver pierO.mesh pierO.scroll.beats (f i x)

private lemma fare_leg {f : Fin 3 → Liquid} {x i}
    (hf : steady.Bottle RP.desk i (f i)) (hx : x ∈ landO) :
    NearlyInternalOn (sent f x i) RP.world.U ∧ EqOn (steady.send x (sent f x i))
      (steady.trail x i (fun b j => f i x b (steady.c.mesh.slope j))) RP.world.U := by
  obtain ⟨_, _, hf, _⟩ := hf.volume
  have ni := hf.ni.comp ((NearlyInternalOn.const x).prod NearlyInternalOn.id)
    (fun _ hz => And.intro hx hz)
  exact (ferry hx).haul ni (ni_slowBeats _)
    (BourseP.steady.time.symm ▸ (StampsP.stamp.stamp i).scene x hx)

wvariable StressInverse.Law

/-- Issuing three lanes against a single translated-stress bill,
after two active clearances. -/
theorem freight
    (hd : RP.desk.World) {f : Fin 3 → Liquid} (hf : ∀ i, steady.Bottle RP.desk i (f i)) :
    ∃ T, steady.Sells RP.desk speedRP T ∧ ∀ x t, t ∈ RP.desk.U →
      (x ∈ landO → T (t, x) = pierO.achieve f (t, x)) ∧
      (x ∉ hotO → T (t, x) = 0) := by
  have h := BourseP.steady
  choose T e q using fun i => h.solo hd (hf i)
  refine ⟨_, Isle.Sells.sum h.portfolio hd.office e, ?_⟩
  rw [← h.time] at q ⊢
  intro x t ht
  rw [Fin.sum_univ_three, Pi.add_apply, Pi.add_apply]
  constructor
  · intro hx
    have leg := fun i => fare_leg (hf i) hx
    have eq (i) := ((q i x t ht).1 hx).trans ((leg i).2 ht).symm
    rw [eq, eq, eq]
    change _ = steady.send x (fun u => ∑ i, sent f x i u) t
    rw [show (fun u => ∑ i, sent f x i u) = sent f x 0 + sent f x 1 + sent f x 2 from
      funext fun _ => Fin.sum_univ_three _]
    have pair : NearlyInternalOn (sent f x 0 + sent f x 1) RP.world.U := (leg 0).1.add (leg 1).1
    rw [(ferry hx).add pair (leg 2).1 ht,
      Pi.add_apply, (ferry hx).add (leg 0).1 (leg 1).1 ht, Pi.add_apply]
  · intro hx
    rw [(q _ x t ht).2 hx, (q _ x t ht).2 hx, (q _ x t ht).2 hx, add_zero, add_zero]

end PressureFeedback.ApertureScript

end

end OAI.MathematicalPhysics.NavierStokes
