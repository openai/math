module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.Deep.Episode
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.ReadingSnapshotsInPlayCoordinates
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-!
# The common film

On the common scope we get exact agreement at each gate,
even though neighboring pieces used different scales and
different winding coordinates. Agreement extends through
the rest collars, so that we can genuinely glue the layer.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.Hyperfinite
open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Stress
open OAI.Analysis.Harmonic.SolidHarmonic OAI.Analysis.PotentialTheory.BiotSavart
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.BufferedCylinder.Deep

open Analysis.AsymptoticField Asymptotic.Wind Excursion Day HyperfiniteJoining Set Metric
open scoped FastCol Matrix Matrix.Norms.Elementwise

section

variable [Scale] [p : Params] [Day] [Hall] [FarApart] [Dates]

omit [Hall] in
private lemma junction {i j a b} {z : 𝓡 × 𝓡}
    (x : z ∈ scope (stage a (gate i))) (y : z ∈ scope (stage (gate j) b))
    (ij : i ≤ j) (hj : j ≤ passes) :
    i = j ∧ z ∈ scope (knot i) := by
  rcases ij.eq_or_lt with rfl | lt
  · exact ⟨rfl, mem_stage_self.mpr (thicken_Icc_seam x.1 y.1), x.2⟩
  have g := thicken_gap x.1 y.1 (Dates.gate_strict lt hj).le
  rw [Dates.gate_norm lt hj] at g
  exact False.elim (g.not_ge (by tfast))

/-! ## Costs on suffixes -/

private def innerCost (i) := oneStep * Day.rest i ^ 6

section

variable [DayOK]

omit [Hall] [Dates]

omit [FarApart] in
private lemma oneStep_ge : 1 ≤ oneStep := one_le_pow₀ (one_le_pow₀ one_lt_turns.le)

omit [FarApart] in
private lemma inner_ge (i) : 1 ≤ innerCost i :=
  one_le_mul_of_one_le_of_one_le oneStep_ge (one_le_pow₀ (one_le_pow₀ one_lt_turns.le))

private lemma inner_sq_le (i) : oneStep * innerCost i ≤ expense i := by
  have step : oneStep ^ 2 ≤ Real.exp (p.B 263) := by
    rw [oneStep, ← pow_mul, ← pow_mul]
    exact (pow_le_pow_left₀ (zero_le_one.trans one_lt_turns.le) DayOK.mesh _).trans (by tfast)
  rw [innerCost, ← mul_assoc, ← sq, expense]
  have ge := one_le_pow₀ (n := passes - i) one_lt_turns.le
  exact mul_le_mul step (pow_le_pow_right₀ ge (by decide))
    (zero_le_one.trans (one_le_pow₀ ge)) (Real.exp_pos _).le

private lemma inner_le (i) : innerCost i ≤ expense i :=
  (le_mul_of_one_le_left (zero_le_one.trans (inner_ge _)) oneStep_ge).trans (inner_sq_le _)

omit p [DayOK] [FarApart] in
private lemma inner_eq {i} (hi : i < passes) :
    oneStep * innerCost (i + 1) = innerCost i := by
  rw [innerCost, innerCost, Day.rest, Day.rest, show passes - i = passes - (i + 1) + 1 by omega,
    pow_succ' loom.turns (passes - (i + 1)), mul_pow, oneStep, ← pow_mul]

end

namespace Film.Ready

variable [DayOK] [HallOK] [Play.Laws] [NearlyInternal.ColKernelTheory] [HarmCol]
  {F : Film} (h : F.Ready)
include h

/-! ### Local cuts with virtual plays on entries, whole play on joins -/

private lemma entryCut {i} (hi : i ≤ passes) :
    Closeup (F.brief i) (dayTrack.short i) (opening i) i :=
  (h.entry hi).results

private lemma linkCut {i} (hi : i < passes) :
    Closeup (F.join i) dayTrack.whole (closing i) (i + 1) :=
  (h.link hi).results.congr isOpen_stage (fun _ _ => rfl) (prog_join hi)

private lemma openCut {i} (hi : i ≤ passes) :
    Cut (F.brief i) dayTrack.whole (knot i) i oneStep :=
  ((h.entryCut hi).2.restrict isOpen_stage
    (stage_subset (track_laws.start_lt hi).le le_rfl)).congr (fun _ _ => rfl) (prog_entry_knot hi)

/-! ### Coherence -/

private lemma left {i} (hi : i < passes) :
    EqOn (F.join i) (F.brief i) (scope (knot i)) := by
  have join := (h.linkCut hi).2.restrict (J := knot i) isOpen_stage
    (stage_subset le_rfl (closing_le hi))
  refine (join.to_left (Nat.le_succ i)).ambient.agree (h.openCut hi.le).ambient
    (expense_le _) (NearlyInternalOn.const _) ?_
  intro σ hs
  have seam := (good_roll.linked (h.fits hs)).enter hi
  have st : elapsed (gate i) (gate i) = 0 := by simp [elapsed]
  change (F.nextShot i σ).raw (elapsed _ (gate i)) =
    (F.start i σ).raw (elapsed _ (gate i))
  rw [st, enter_date]
  exact seam.raw.symm

private lemma right {i} (hi : i < passes) :
    EqOn (F.join i) (F.brief (i + 1)) (scope (knot (i + 1))) := by
  have join := (h.linkCut hi).2.restrict (J := knot (i + 1)) isOpen_stage
    (stage_subset (closing_le hi) le_rfl)
  refine join.ambient.agree (h.openCut hi).ambient (expense_le _) (NearlyInternalOn.const _) ?_
  intro σ hs
  have seam := (good_roll.linked (h.fits hs)).leave hi
  change (F.nextShot i σ).raw (elapsed _ (gate (i + 1))) =
    (F.start (i + 1) σ).raw (elapsed _ (gate (i + 1)))
  rw [leave_date hi, enter_date]
  exact seam.raw.symm

private lemma next {i} (hi : i < passes) :
    EqOn F.layer (F.join i) (scope (closing i)) := by
  have step {j k} (hj : j < passes) (hk : k < passes) {z}
      (x : z ∈ scope (closing j)) (y : z ∈ scope (closing k))
      (jk : j < k) : F.join j z = F.join k z := by
    obtain ⟨rfl, m⟩ := junction x y jk hk.le
    exact (h.right hj m).trans (h.left hk m).symm
  intro z hz
  rw [layer]
  split
  next e =>
    have nz : z ∈ scope (closing e.choose) := ⟨e.choose_spec.2, hz.2⟩
    rcases lt_trichotomy e.choose i with lt | eq | gt
    · exact step e.choose_spec.1 hi nz hz lt
    · rw [eq]
    · exact (step hi e.choose_spec.1 hz nz gt).symm
  next e => exact (e ⟨i, hi, hz.1⟩).elim

private lemma first : EqOn F.layer (F.brief 0) (scope (opening 0)) := by
  intro z hz
  rw [layer]
  split
  next e =>
    have nz : z ∈ scope (closing e.choose) := ⟨e.choose_spec.2, hz.2⟩
    obtain ⟨eq, m⟩ := junction hz nz (Nat.zero_le _) e.choose_spec.1.le
    rw [← eq]
    exact h.left (eq.symm ▸ e.choose_spec.1) m
  next => rfl

private lemma knot_eq {i} (hi : i ≤ passes) :
    EqOn F.layer (F.brief i) (scope (knot i)) := by
  cases i with
  | zero =>
    exact h.first.mono (scope_mono (stage_subset (track_laws.start_lt hi).le le_rfl))
  | succ i =>
    have sub : knot (i + 1) ⊆ closing i := stage_subset (closing_le hi) le_rfl
    exact ((h.next hi).mono (scope_mono sub)).trans (h.right hi)

/-! ### Global layer -/

private lemma link_here {i} (hi : i < passes) :
    Closeup F.layer dayTrack.whole (closing i) (i + 1) :=
  (h.linkCut hi).congr isOpen_stage (h.next hi).symm (fun _ _ => rfl)

private lemma entry_here :
    Closeup F.layer dayTrack.whole (stage launch (gate 0)) 0 := by
  have e : stage launch (gate 0) = opening 0 := by
    rw [opening, track_laws.start_zero]
  rw [e]
  exact (h.entryCut (Nat.zero_le _)).congr isOpen_stage h.first.symm prog_entry_zero

private lemma tail {i} (hi : i ≤ passes) :
    Cut F.layer dayTrack.whole (stage (gate i) park) i (innerCost i) := by
  induction hi using Nat.decreasingInduction with
  | self =>
    simp only [innerCost, rest_passes, one_pow, mul_one]
    exact (h.openCut le_rfl).congr (h.knot_eq le_rfl).symm (fun _ _ => rfl)
  | of_succ i lt ih =>
    have short : ‖park - gate i‖ ≤ 1 :=
      (Dates.gate_norm lt le_rfl).trans_le (by tfast)
    exact ((h.link_here lt).2.to_left (Nat.le_succ _)).union
      (ih.to_left (Nat.le_succ _)) track_laws.whole (closing_le lt)
      (Dates.gate_le lt) short oneStep_ge (inner_ge _) (inner_eq lt).le (inner_le _)

private lemma runs : F.Runs where
  ready := h
  whole := ⟨h.entry_here.1, fun hi => (h.link_here hi).1⟩
  after hi := (h.tail hi).ambient
  full := by
    have short : ‖park - launch‖ ≤ 1 :=
      (Dates.launch_norm le_rfl).trans_le (by tfast)
    have hi := Nat.zero_le passes
    exact (h.entry_here.2.union (h.tail hi) track_laws.whole (Dates.launch_lt hi).le
      (Dates.gate_le hi) short oneStep_ge (inner_ge _) le_rfl (inner_sq_le _)).ambient
  first := h.first
  next hi := h.next hi
  gate hi := h.knot_eq hi
  fits := h.fits

end Film.Ready

end

/-!
## Reconciliation with the shallow booking

Two comparisons on a launch loop, not to be confused. Tiny clock
gives twist independence of the endpoint for *general* wires;
actual clock matches the film at parking by physical uniqueness for
*specific* wires. There is no tiny clock assumption on
the actual match, only a tension disc condition.
-/

section

private lemma castlePre_prog [Scale] (w) (P : Play) :
    (castlePre w P).prog = P.prog := rfl

variable [Scale] [p : Params] [Day] [Hall]

/-- Launch loop in root notation. -/
private def loop (u d : 𝓡) (a : LaunchDepth.Cassette) : LaunchDepth.Shot :=
  ⟨theater.playback Hall.r d Day.short, rootEval, u, a⟩

private lemma loop_eq (u d a) :
    (series u).loop passes d a = loop u d a := by
  erw [LaunchDepth.Series.loop, (series u).base_top]
  change LaunchDepth.Shot.mk _ (ladder passes) _ _ = _
  rw [ladder_top]
  rfl

private lemma hub_eq (u : 𝓡) : (series u).hub passes = hub := by
  funext b x
  erw [LaunchDepth.Series.hub, (series u).base_top]
  rfl

private lemma e_eq (u : 𝓡) : (series u).e passes = rootEval := ladder_top

variable [DayOK] [HallOK] [Dates] [FarApart] [NearlyInternal.ColKernelTheory]

private lemma deploy {u : 𝓡} (hu : ‖u‖ ≤ 1) {τ a}
    (ok : LaunchDepth.Cassette.OK rootEval τ a)
    (small : ‖u‖ ≤ rootEval.R⁻¹ ^ 6 ∨ a.w.SmallCurl rootEval) (d) :
    (loop u d a).Ready aperture legWidth τ ∧
      (loop u d a).raw 0 = a.read hub ∧ a.Photo rootEval hub := by
  have h := (good hu).loop_ready (i := passes) le_rfl (τ := τ) (a := a)
  simp only [loop_eq, hub_eq, e_eq] at h
  exact h ok small d

lemma photo {τ a} (ok : LaunchDepth.Cassette.OK rootEval τ a) : a.Photo rootEval hub := by
  have hu : ‖(0 : 𝓡)‖ ≤ rootEval.R⁻¹ ^ 6 := by rw [rootEval_R]; tfast
  exact (deploy (by simp) ok (.inl hu) 0).2.2

variable [HarmCol]

private lemma display {u : 𝓡} (hu : ‖u‖ ≤ 1) {τ a}
    (ok : LaunchDepth.Cassette.OK rootEval τ a)
    (small : ‖u‖ ≤ rootEval.R⁻¹ ^ 6 ∨ a.w.SmallCurl rootEval)
    {w} (bd : kit.Boundary w (a.read hub)) (d) :
    let s := loop u d a
    kit.Shows w d u τ rootEval.price (s.showtime legWidth) s.raw ∧
    Raw.Tight (s.showtime legWidth) (fun t => (s.raw t).vel ((kit.loop d).prog t) u)
      (rootEval.L ^ 2) := by
  obtain ⟨hs, h0, -⟩ := deploy hu ok small d
  have e : (kit.loop d).prog = (loop u d a).p.play.prog := castlePre_prog Hall.root (shortPlay d)
  refine ⟨⟨isOpen_thicken, ?_, ?_, hs.confined, h0.symm ▸ bd⟩, ?_⟩
  · refine subset_trans ?_ (subset_thicken (Real.exp_pos _))
    exact (DayOK.law.toFrame.laws.short le_rfl).2.1.runs_span.symm.subset
  · rw [e]; exact hs.picture
  · rw [e]; exact hs.tight

lemma alias_root {T τ}
    (input : ∀ w : Wire, w.Good T →
      ∃ c : LaunchDepth.Cassette, c.OK rootEval τ ∧ kit.Boundary w (c.read hub)) :
    kit.Alias T τ := by
  refine ⟨rootEval.price, rootEval.R⁻¹ ^ 6, pow_pos (inv_pos.mpr rootEval.R_pos) _, ?_⟩
  intro u small w hw d _ d' _
  obtain ⟨c, ok, bd⟩ := input w hw
  have hu : ‖u‖ ≤ 1 := small.le.trans (by rw [rootEval_R]; tfast)
  have play dl := (display hu ok (.inl small.le) bd dl).1
  refine ⟨_, _, _, _, play d, play d', ?_⟩
  have fold := (good hu).loop_alias (i := passes) le_rfl (τ := τ) (a := c)
  simp only [e_eq, loop_eq] at fold
  exact (fold small ok d).trans (fold small ok d').symm

lemma parked [DriveAPI] [DynamicAPI] [PhysicalAPI]
    {F : Film} (h : F.Runs)
    {T} {B : Booking} (book : B.Good kit T)
    {s : Straight} (hs : s.Good T) {d : Dial} (hd : d.OK) (one : d.clock = 1)
    {σ} (tiny : ‖σ‖ < Slot.tiny) (stress : d.base = σ)
    (input : kit.Boundary (B.launchWire kit d T s) ((F.root σ).read hub)) :
    F.layer (park, σ) = B.M.raw d T s park := by
  subst σ
  have eq := h.gate (i := passes) le_rfl (x := (park, d.base))
    ⟨subset_thicken (Real.exp_pos _) ⟨le_rfl, le_rfl⟩, mem_ball_zero_iff.mpr tiny⟩
  have nd : roll.node passes (F.root d.base) = _ := roll.node_top _
  have elapsed_eq : elapsed (dayTrack.start passes) park = kit.dur :=
    enter_date _
  rw [eq]
  change (roll.short passes _).raw (elapsed _ park) = _
  rw [elapsed_eq, LaunchDepth.Series.short, nd, loop_eq]

  have hf := h.fits tiny passes le_rfl
  rw [nd, e_eq] at hf
  obtain ⟨showing, tight⟩ := display dayTrack_setup.norm_β hf.ok
    (.inr hf.spool.smallCurl) input 0

  symm
  refine book.first_match hd hs one
    (C := rootEval.price) (D := rootEval.L ^ 2)
    showing
    (tiny.trans (by rw [LaunchDepth.EvalParams.price, rootEval_R]; tfast))
    tight
    (by rw [rootEval_L]; tfast)

end

/-!
## Conclusion of the deep launch theory

Also analytic dependence for exterior readings.
-/

section

variable [Scale] [Params] [Day] [Dates]

variable [FarApart] [DayOK] [Hall] [HallOK] [Play.Laws]
  [NearlyInternal.ColKernelTheory]

private theorem glow_of_runs {F : 𝓡 → Film} (h : ∀ z, ‖z‖ < 1 → (F z).Runs)
    (plot : ∀ σ, ‖σ‖ < Slot.tiny → LaunchDepth.Cassette.Plot (fun z => (F z).root σ)) :
    Glow (stage launch park) (fun z => (F z).layer) := by
  refine Reel.glow (fun z hz => ⟨_, _, (h z hz).full.toHarvest⟩) ?_
  rintro ⟨t, σ⟩ hp x hx
  obtain ⟨ht, hs⟩ := mem_scope.mp hp
  let a := fun z => (F z).root σ
  have fit z hz : roll.Fits delta σ (a z) := (h z hz).fits hs
  have g := good_roll
  have pn := g.plot_node (plot σ hs) (fun z hz => ⟨_, fit z hz⟩)
  have p := (h 0 (by simp)).ready
  rcases cover ht with e | ⟨i, hi, j⟩
  · have t' : t ∈ Film.opening 0 := by rwa [Film.opening, track_laws.start_zero]
    have hi := Nat.zero_le passes
    have ds : Disc (fun z => ((F z).brief 0 (t, σ)).b x) :=
      ((pn _ hi).project
        (fun z hz => ⟨_, (g.short_small hi (fit z hz 0 hi)).ready⟩)
        ((p.entry hi).time t')).exterior hx
    exact ds.congr (fun z hz => congrArg (fun f : Raw => f.b x)
      ((h z hz).first (mem_scope.mpr ⟨t', hs⟩)).symm)
  · have pj := g.plot_join hi (pn (i + 1) hi) (fun z hz => ⟨_, fit z hz _ hi⟩)
    have ds : Disc (fun z => ((F z).join i (t, σ)).b x) :=
      (pj.project (fun z hz => ⟨_, (g.join_small hi (fit z hz _ hi)).ready⟩)
        ((p.link hi).time j)).exterior hx
    exact ds.congr (fun z hz => congrArg (fun f : Raw => f.b x)
      ((h z hz).next hi (mem_scope.mpr ⟨j, hs⟩)).symm)

end

theorem theory [Play.API] [HarmCol]
    [DriveTheory] [DynamicTheory] [PhysicalTheory]
    [NearlyInternal.ColKernelTheory] : Theory where
  api := {
    root_photo := photo
    kit_alias := alias_root
    runs {_} h := h.runs
    match_park := parked
    glow := glow_of_runs }

end HarmonicTransfer.BufferedCylinder.Deep

end

end OAI.MathematicalPhysics.NavierStokes
