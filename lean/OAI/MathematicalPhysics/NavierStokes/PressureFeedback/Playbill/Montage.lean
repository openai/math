module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Playbill.Pieces
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PortEnvironment.Year
import OAI.Analysis.AsymptoticField.MovingDomain.CompositionBounds
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Emulsion
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Geo.Premium
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-!
# Editing the shows

On station we know the actual piece through all offsets.
A released station pays its bill. We stitch and use the reach
splitting rules, thereby paying against the actual deployment.

Price estimates need no uniqueness for shorter-cut films:
take any patch containing the time at hand. This puts us on
one piece for the deployment, and we have local agreement with it,
including through the day for temporal fares. Thus we may compare
by way of shorter-cut films *on that piece*, with no requirement
to stitch those films.
-/

open OAI.Analysis.AsymptoticField SeparatedParameters
open SmoothRepresentative OAI.Analysis.Harmonic.SolidHarmonic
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
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.CoupledStages (Stage Tray)
open HarmonicTransfer (FarApart)
open JoinedLayer (Page)
open Return (Baseline)
open Material (Farm)
open BufferedCylinder (Day Hall Signal Appointment)
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ReferenceMotion (Plate)
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LaunchLabels (Address)
open scoped FastCol Matrix Matrix.Norms.Elementwise

open Filter

section

variable [Scale] [p : Params]

variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [Material.Farm]

abbrev patch := stageRoll.patch

section

variable [ReferenceMotion.Plate] [LaunchLabels.Address]
  [CoupledStages.StageGeometry] {i j : ℕ} {a : Take} {s : Stage}

abbrev scene (s : CoupledStages.Stage) (a : Take) (ξ) (i) := view (a.film i s.cut) ξ

omit [Material.Farm] in
lemma leg (hi : i < nodeN) : a.film i = legs i a.c := ite_eq_left hi

omit [Material.Farm] in
lemma last : a.film nodeN = a.station := ite_eq_right (lt_irrefl _)

wvariable BufferedCylinder.Signal Return.Baseline Repinning.Base

/-- A release with its restored deployment and piece agreements. -/
structure Edited (s : CoupledStages.Stage) (a : Take) : Prop extends Released s a where
  reel {i : ℕ} : i ≤ nodeN → Reel s s.cut i (band i) (a.film i)
  prelude {i : ℕ} : i < nodeN → Prelude i (slot i) (deck.action i s.cut a.c)
  agrees (ξ) {i j : ℕ} : i ≤ j → j ≤ nodeN →
    EqOn ((a.play s).y ξ i) (scene s a ξ j) (patch i j ×ˢ house)
  journey (ξ) : Journey stageRoll house (mark s) WindingPlacement.gate₁
      (pulse s.cut a.c ξ) ((a.play s).y ξ) a.x 0
  resident (ξ) : Repinning.Resident s.launch.dial a.x (deployed light₁ house ((a.play s).y ξ))

wvariable SupplementaryPaths.Warranty Repinning.Weather GridOK Calendar Routes BufferedCylinder.Dates
wvariable FarApart Backdrop NearlyInternal.ColKernelTheory HarmFrame

wvariable LegService CoupledStages.HasStageBounds

lemma Released.join (h : Released s a) : Edited s a := by
  have wk : Wake stageRoll a.x := by
    have w := s.launch.forecast (.refl _) h.pin
    cases s <;> exact w
  have finish ξ : scene s a ξ deck.m = view (a.station s.cut) ξ := by
    unfold scene; change view (a.film nodeN _) _ = _; rw [last]
  have early ξ i (hi : i < deck.m) : scene s a ξ i = deck.motion i s.cut a.c ξ := by
    unfold scene
    rw [leg hi]
    exact motion ..
  have di := h.cleared.issue
  have holds (ξ) : Holds house (pulse s.cut a.c ξ) :=
    (LegService.ready.clear di ξ).holds core (fun _ p => house_mark s (h.cleared.holds p))
  have air ξ := LegService.ready.join di wk (.zero ..) (holds ξ) (h.tour ξ) (finish ξ) (early ξ)
  refine ⟨h, ?_, fun hi => (LegService.reel di hi s).2,
    fun ξ => (air ξ).agrees LegService.ready (finish ξ) (early ξ),
    fun ξ => (air ξ).journey, ?_⟩
  · intro i hi
    unfold band
    rcases hi.eq_or_lt with rfl | hi
    · rw [Roll.station, last]
      exact h.screened.reel
    · rw [leg hi, Roll.leg hi]
      exact (LegService.reel di hi s).1
  intro ξ
  refine ⟨h.cheap, h.pinned, (air ξ).journey.visible Backdrop.roll Backdrop.light, h.pin, ?_⟩
  rw [h.paid ξ]
  exact congrArg (· - _) (air ξ).bill.symm

end

/-! ## Prices and patch geometry -/

section

variable {i j : ℕ} {t : 𝓡}

abbrev alcovePatch (i j) := alcove (patch i j)

lemma patch_open [YardLaws] (i j) : OpenRep (alcovePatch i j) := by
  have e : alcovePatch i j = patch i j ×ˢ house ×ˢ univ := by
    ext
    simp [alcovePatch, alcove]
  rw [e]
  exact (stageRoll.open_patch i j).prod ((YardLaws.region _).prod .univ)

abbrev PairOn (i j) (X Y : SupplementaryPaths.Motion) := EqOn X Y (patch i j ×ˢ house)

lemma PairOn.reel [YardLaws] {Y Z} (e : PairOn i j Y Z) :
    EqOn (Geo.reel Y) (Geo.reel Z) (patch i j ×ˢ house) :=
  have o := (stageRoll.open_patch i j).isOpen.prod (YardLaws.region 8).isOpen
  fun _ m => Geo.reel_congr (e.eventuallyEq_of_mem (o.mem_nhds m))

wvariable Backdrop

/-- On a patch we can read from the piece's ledger:
cap agrees by depth synchronization. -/
lemma patch_subset (L : Chair) (hij : i ≤ j) (hj : j ≤ nodeN) :
    Sheet.Sub ((row L i).restrict (alcovePatch i j)).sheet
      ((row L j).restrict (alcove (band j))).sheet := by
  let D k interval := (shutter L k H (fun t => Z * d₁ k t ^ 3)).restrict (interval ×ˢ house)
  refine VorticityClearance.turn_sub (L := D i (patch i j)) (M := D j (band j))
    (fun _ h => ⟨Roll.patch_piece h.1, h.2⟩) (fun _ _ => Subset.rfl) ?_ _
  intro p hp v h
  change ‖StressInverse.cap H (Z * d₁ j p.1 ^ 3) v‖ < 1
  rw [← (Pane.mk le_rfl hij hj hp.1).parallel]
  exact h

variable [YardLaws]

/-- Filed if filed on patches: glue the NIOn; fares need
no gluing as every ledger ray stays on its patch. -/
lemma glue [FarApart] [Theatre] {L} (hi : i ≤ nodeN) {F : Film}
    (hf : ∀ j, i ≤ j → j ≤ nodeN → MovingDomain.HasLineExtensionBound
      ((row L i).restrict (alcovePatch i j)) F) :
    MovingDomain.HasLineExtensionBound (row L i) F := by
  choose C h using fun j : Icc i nodeN => hf j j.2.1 j.2.2
  obtain ⟨M, hM⟩ := Finite.bddAbove_range C
  refine ⟨max M 0, LineExtensionBound.mk' (le_max_right ..) ?_ ?_⟩
  · apply (niOn_iUnion (fun j : Icc i nodeN => patch_open i j) (fun j => (h j).ni)).mono
    intro q hq
    obtain ⟨j, w⟩ := cover le_rfl hi hq.1
    exact mem_iUnion.mpr ⟨⟨j, w.le, w.end_⟩, w.at_, hq.2⟩
  intro q v r
  obtain ⟨j, w⟩ := cover le_rfl hi r.mem.1
  have o := Theatre.row L hi
  apply ((h ⟨j, w.le, w.end_⟩).mono
    (le_max_of_le_left (hM (mem_range_self _)))).fare
  refine ⟨r.dir, fun z hz => ?_⟩
  have s := o.same_dir r.mem (r.mem_dir o.sheet) hz
  exact ⟨(w.stay L s.1).at_, (r.stays z hz).2⟩

lemma Near.patch [FarApart] [Theatre] (w : Pane nodeN i j t)
    {L X Y A} (h : Near L X Y t A)
    {X' Y'} (e : PairOn i j X' X) (f : PairOn i j Y' Y) :
    Near L X' Y' t A :=
  h.congr (stageRoll.open_patch i j).isOpen (fun _ hv _ hz =>
    (w.stay L ((Theatre.clock L i).same_slit w.screen hv hz)).at_) e f

end

omit [Material.Farm] in
lemma at_last : patch nodeN nodeN = dates :=
  (Roll.self stageRoll _).trans stageRoll.station

variable {s : CoupledStages.Stage} {a : Take} {i j : ℕ} {t : 𝓡}

section

wvariable Backdrop

/-- Through the early gate we may read on a leg, even if
we could already read on the station piece. -/
lemma early_cover (hi : i < nodeN) (ht : t ∈ (LaunchDepth.Track.screen t1) i)
    (early : t ∈ (LaunchDepth.Track.toGate t1) nodeN) :
    ∃ j, j < nodeN ∧ Pane nodeN i j t := by
  obtain ⟨j, w⟩ := cover le_rfl hi.le ht
  rcases w.end_.lt_or_eq with l | rfl
  · exact ⟨j, l, w⟩
  have m := Roll.patch_suffix hi w.at_
  let k := nodeN - 1
  have l : k < nodeN := by dsimp [k]; omega
  have suc : k + 1 = nodeN := by dsimp [k]; omega
  refine ⟨k, l, le_rfl, by omega, l.le, Roll.mem_patch ?_ ?_⟩
  · rw [Roll.leg l, Backdrop.roll.route.pair (Backdrop.leg_lt l), suc]
    exact ⟨Backdrop.roll.enter l.le le_rfl m, early⟩
  · exact Backdrop.roll.route.suffix_anti l.le Backdrop.middle m

abbrev platePure (i) := Function.uncurry (WindingPlacement.S₁ i)

lemma pure_eq (hij : i ≤ j) (hj : j ≤ nodeN) :
    PairOn i j (platePure i) (platePure j) :=
  fun _ h => congrFun (Backdrop.roll.play_patch hij hj h.1).f _

end

/-! ## Free-angle assembly -/

namespace Edited

variable [LaunchLabels.Address] [BufferedCylinder.Signal] [ReferenceMotion.Plate]
  [Return.Baseline] [Repinning.Base] [CoupledStages.StageGeometry]
variable (h : Edited s a)
include h

lemma fullScene (hi : i ≤ nodeN) :
    Scene s s.cut i (band i) (a.film i s.cut) :=
  (h.reel hi).scene le_rfl

/-- Agreement in free angles. -/
lemma free (hij : i ≤ j) (hj : j ≤ nodeN) :
    EqOn ((a.play s).Y i) (a.film j s.cut) (alcovePatch i j) := by
  rintro ⟨t, x, θ⟩ m
  have g := h.agrees (θ - PolarPhase.EP.plan.theta x) hij hj
    (show (t, x) ∈ _ from m)
  simpa [Show.y, scene, view] using g

lemma station :
    EqOn ((a.play s).Y nodeN) (a.station s.cut) (alcove dates) := by
  rw [← at_last, ← last]
  exact h.free le_rfl le_rfl

lemma filmed : MovingDomain.HasLineExtensionBound (front s.launch) ((a.play s).Y nodeN) :=
  h.screened.filed.congr h.station

lemma aligned (w : Pane nodeN i j t) (ξ) :
    PairOn i j ((a.play s).y ξ i) (scene s a ξ j) :=
  h.agrees ξ w.le w.end_

section

wvariable Backdrop FarApart Theatre YardLaws

lemma filed (hi : i ≤ nodeN) : MovingDomain.HasLineExtensionBound (row s.launch i) ((a.play s).Y i) :=
  glue hi (fun _ hij hj =>
    ((h.fullScene hj).filed.restrict (patch_subset _ hij hj)).congr (h.free hij hj))

lemma close (ξ) (ht : t ∈ dates) :
    Near s.launch ((a.play s).y ξ nodeN) (Plate.y nodeN) t (PolarPhase.pr 429)⁻¹ := by
  have w : Pane nodeN nodeN nodeN t := ⟨le_rfl, le_rfl, le_rfl, at_last.symm.subset ht⟩
  apply Near.patch w _ (h.aligned w ξ) (fun _ _ => rfl)
  unfold scene
  rw [last]
  exact h.screened.close ξ t ht

lemma near [Reference.Laws] (hi : i ≤ nodeN) (ξ) (ht : t ∈ (LaunchDepth.Track.screen t1) i) :
    Near s.launch ((a.play s).y ξ i) (Plate.y i) t ((pr 400)⁻¹ / d₁ i t) := by
  obtain ⟨j, w⟩ := cover le_rfl hi ht
  rw [w.parallel]
  exact ((h.fullScene w.end_).near ξ _ w.band).patch w (h.aligned w ξ)
    (Backdrop.roll.patch_eq matinee.sync w.le w.end_)

/-- Change phase: at the peel cut there's exact agreement.
Pay only the upgrade price to compare actual plays. -/
lemma peel (hi : i ≤ nodeN) {k} (le : PolarPhase.EP.pNode k ≤ s.cut)
    {ξ β} (agree : Agree (PolarPhase.EP.pNode k) ξ β) (ht : t ∈ (LaunchDepth.Track.screen t1) i) :
    Near s.launch ((a.play s).y ξ i) ((a.play s).y β i) t (peelPrice i k t) := by
  obtain ⟨j, w⟩ := cover le_rfl hi ht
  unfold peelPrice
  rw [w.parallel]
  have r := h.reel w.end_
  have same : PairOn i j
      (view (a.film j (PolarPhase.EP.pNode k)) ξ) (view (a.film j (PolarPhase.EP.pNode k)) β) := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    apply (r.scene le).blind _ _ ⟨Roll.patch_piece ht, hx⟩
    intro k l
    exact congrArg (_ + ·) (agree k l)
  exact ((r.upgrade le ξ t w.band).patch w (h.aligned w ξ) (fun _ _ => rfl)).through
    ((r.upgrade le β t w.band).patch w (h.aligned w β) same).symm

omit h in
/-- Change stage: candidates compared on pieces at Ghost cut;
again pay an upgrade price. -/
lemma shadow {g f} (G : Edited sg g)
    (F : Edited sp f) (both : Compared g f)
    (hi : i ≤ nodeN) (ξ) (ht : t ∈ (LaunchDepth.Track.screen t1) i) :
    Near duo ((f.play sp).y ξ i) ((g.play sg).y ξ i) t (PolarPhase.pr 460 / PolarPhase.pr 480) := by
  obtain ⟨j, w⟩ := cover le_rfl hi ht
  have m : Matched (band j) (g.film j roundE) (f.film j roundE) := by
    unfold band
    rcases w.end_.eq_or_lt with rfl | l
    · rw [Roll.station, last, last]
      exact both.1
    rw [Roll.leg l, leg l, leg l]
    exact both.2 _ l
  apply Near.patch w _ (F.aligned w ξ) (G.aligned w ξ)
  apply Near.through _ (m ξ t w.band)
  apply ((F.reel w.end_).upgrade (show roundE ≤ sp.cut by decide) ξ t w.band).mono
  unfold peelPrice
  have wave : ‖PolarPhase.P.ell 0‖ = (pr 480)⁻¹ := by rw [PolarPhase.P.norm_ell]; tfast
  rw [wave, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right
    (div_le_self (Real.exp_pos _).le (Backdrop.one w.end_ t)) (Real.exp_pos _).le

end

wvariable Backdrop

lemma cut_at {x} (hi : i ≤ nodeN) (ht : (t, x) ∈ floor i) :
    ∃ j ≤ nodeN, (t, x) ∈ band j ×ˢ house ∧ ∀ θ,
      (a.play s).Y i (t, x, θ) = a.film j s.cut (t, x, θ) := by
  obtain ⟨j, w⟩ := cover le_rfl hi ht.1
  exact ⟨j, w.end_, ⟨w.band, ht.2⟩, fun θ => h.free w.le w.end_ ⟨w.at_, ht.2⟩⟩

lemma tag (hi : i ≤ nodeN) : CoupledStages.banner.Tag (floor i) ((a.play s).Y i) := by
  constructor <;> intro t x hx <;>
    obtain ⟨j, hj, m, e⟩ := h.cut_at hi hx
  · intro θ k
    rw [e, e]
    exact (h.fullScene hj).tag.loops t x m θ k
  · intro θ k β g
    rw [e, e]
    exact (h.fullScene hj).tag.gate t x m θ k β g

lemma blind [CoupledStages.HasStageBounds] (hi : i ≤ nodeN) (t x) (hx : (t, x) ∈ floor i) (θ φ)
    (b : Agree s.cut θ φ ∨ x ∉ mark s) :
    (a.play s).Y i (t, x, θ) = (a.play s).Y i (t, x, φ) := by
  obtain ⟨j, hj, m, e⟩ := h.cut_at hi hx
  rw [e, e]
  have r := h.fullScene hj
  rcases b with l | out
  · exact r.blind _ _ m θ φ l
  -- Off stage core every earlier slot is gated, so we can also
  -- change each of those angles without changing the trajectory.
  let f := fun β => a.film j s.cut (t, x, β)
  suffices ∀ d β, f (β + d) = f β by simpa using this (θ - φ) φ
  intro d
  induction d using Pi.single_induction with
  | zero => simp
  | add d q hd hq => intro β; rw [← add_assoc, hq, hd]
  | single k v =>
    intro β
    by_cases l : (CoupledStages.banner.slot k).castSucc < s.cut
    · apply r.tag.gate t x m β (CoupledStages.banner.slot k)
      by_contra g
      apply out
      apply h.shore _ (Fin.castSucc_lt_iff_succ_le.mp l) (x, β)
        ⟨CoupledStages.HasStageBounds.W.symm ▸ hx.2, trivial⟩
      exact ⟨_, (fun i ne => Pi.single_eq_of_ne (ne_of_apply_ne _ ne) _), g⟩
    · apply r.blind t x m
      rw [CoupledStages.HasStageBounds.surface.slot] at l
      intro i le
      have ne : i ≠ k := fun e => l (e ▸ le)
      simp [ne]

wvariable YardLaws

lemma early (hi : i < nodeN) (t x) (hx : (t, x) ∈ floor i)
    (tm : t ∈ (LaunchDepth.Track.toGate t1) nodeN) (θ) :
    ‖Geo.bar₂ (d₁ i t)
      ((a.play s).F i (t, x, θ) - Geo.reel (platePure i) (t, x))‖ ≤ PolarPhase.pr 419 / d₁ i t := by
  let ξ := θ - PolarPhase.EP.plan.theta x
  obtain ⟨j, hj, w⟩ := early_cover hi hx.1 tm
  have m : (t, x) ∈ patch i j ×ˢ house := ⟨w.at_, hx.2⟩
  change ‖Geo.bar₂ _ (Geo.reel ((a.play s).y ξ i) (t, x) - _)‖ ≤ _
  rw [w.parallel, (h.aligned w ξ).reel m, (pure_eq w.le hj.le).reel m]
  unfold scene
  rw [leg hj]
  have p := w.band
  rw [Roll.leg hj] at p
  exact h.prelude hj _ _ ⟨p, hx.2⟩ θ

wvariable Reference.Laws CoupledStages.HasStageBounds FarApart Theatre

lemma staged : Staged s.launch CoupledStages.banner s.cut (a.play s) where
  journey := h.journey
  resident := h.resident
  ground := h.cleared.ground
  holds := h.cleared.holds
  loud := h.cleared.loud
  filed := h.filed
  station := h.filmed
  tag := h.tag
  blind := h.blind
  near hi ξ _ ht := h.near hi ξ ht
  close ξ _ ht := h.close ξ ht
  early := h.early

omit h in
lemma final {g f} (G : Edited sg g)
    (F : Edited sp f) (both : Compared g f) :
    Final CoupledStages.banner (g.play sg) (f.play sp) where
  toStaged := F.staged
  shadow hi ξ _ ht := shadow G F both hi ξ ht
  peel hi j _ _ agree _ ht := F.peel hi (Fin.le_last (PolarPhase.EP.pNode j)) agree ht

end Edited

end

public theorem montage [NearlyInternal.ColKernelTheory] [HarmFrame] :
    WStep (LegService Reference.Laws Theatre CoupledStages.HasStageBounds
      Backdrop GridOK Calendar Routes BufferedCylinder.Dates
      FarApart YardLaws Repinning.Weather SupplementaryPaths.Warranty)
      (: ConsistentContinuation) := by
  filter_upwards
  intros
  exact ⟨fun h => h.join.staged, fun h => h.join.station, fun g f => g.join.final f.join⟩

end PressureFeedback.Playbill

end

end OAI.MathematicalPhysics.NavierStokes
