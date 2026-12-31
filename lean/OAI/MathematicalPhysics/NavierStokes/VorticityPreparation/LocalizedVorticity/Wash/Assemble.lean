module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Wash.EstimatesForPhysicalTrajectories
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.WashStatement
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Cycle.Primitive
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Lift
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.PocketCash
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.ActiveActivate
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Cycle.PureProof

/-!
# Assembling the wash

1. A helper (`program`) for assembling reliable blocks.
2. Use it twice: from strokes to cycles; then from cycles to a
   full wash block on which we have physical estimates.
3. Turn that block into the packet operation: activate and cut.
4. The canonical sequence of register kits.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
open Set Metric

namespace VorticityPreparation.LocalizedVorticity.Wash
open Lens
open scoped FastNormed FastVector

/-! ## Programming -/

open LocalizedVorticity.Cycle (Script pulse)

variable {p : Cell} {r : Rig}

/-- History for postconditions on contiguous runs. -/
structure Log (p : Cell) (spec : ℕ → VF → VF → Prop)
    (l u : ℕ) (W : ℕ → VF) : Prop where
  well : ∀ i ∈ Icc l u, WellField p.L (W i)
  step : ∀ i ∈ Ico l u, spec i (W i) (W (i + 1))

/-- Concatenate scripts in equal time slots, charging reliability polynomially.
Requires stability on contiguous runs, not just the whole program. -/
theorem program (law : Block.Law p) (good : r.pay.Good)
    {A A' : Set R3} {Q Q' δ δ' : ℝ} {n : ℕ} (hn : 0 < n)
    {spec : ℕ → VF → VF → Prop} {result : VF → VF → Prop}
    (step : ∀ i < n, Cycle.Executable p r A Q δ (spec i))
    (region : A' ⊆ A)
    (charge : (n + 1 : ℝ) * Q ^ 3 ≤ Q')
    (span : n * δ ≤ δ')
    (stable : ∀ ⦃l u W⦄, l ≤ u → u ≤ n → Log p spec l u W →
      ∀ ⦃M⦄, SupLe (W l) M → SupLe (W u) (Q * M))
    (post : ∀ ⦃W⦄, Log p spec 0 n W → result (W 0) (W n)) :
    Cycle.Executable p r A' Q' δ' result := by
  intro a b h
  let t (i : ℕ) := a + i * ((b - a) / n)
  have h0 : t 0 = a := by simp [t]
  have hend : t n = b := by unfold t; rw [mul_div_cancel₀ _ (by positivity), add_sub_cancel]
  have ht i : t (i + 1) - t i ∈ Icc δ 1 := by
    simp only [t, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      ← add_assoc, add_sub_cancel_left]
    refine ⟨(le_div_iff₀' (by positivity)).mpr (span.trans h.1),
      (div_le_one (by positivity)).mpr (h.2.trans ?_)⟩
    exact_mod_cast hn
  choose! B ok left right using fun i hi => step i hi _ _ (ht i)
  have log {l u W} (hu : u ≤ n)
      (hw : ∀ i ∈ Icc l u, WellField p.L (W i))
      (hs : ∀ i ∈ Ico l u, (B i).Reach (W i) (W (i + 1))) : Log p spec l u W :=
    ⟨hw, fun i hi => (ok i (hi.2.trans_le hu)).reach
      (hw i (Ico_subset_Icc_self hi)) (hs i hi)⟩
  have st : Block.Stable p.L Q B n := by
    intro l u hlu hu W hw hs M hM
    exact stable hlu hu (log hu hw hs) hM
  refine ⟨Block.fold p t B n, ?_, h0, hend⟩
  exact {
    reliable := law.mono (law.fold hn
      (fun i hi => (ok i hi).reliable) left right st) region le_rfl charge
    length := by change t n - t 0 ∈ _; rwa [h0, hend]
    performs := Block.performs_fold good left right fun i hi => (ok i hi).performs
    reach := by
      rintro _ _ _ ⟨W, rfl, rfl, well, hs⟩
      exact post (log le_rfl (fun i hi => well i hi.2) fun i hi => hs i hi.2)
  }

/-! ## The two-level loop -/

open LocalizedVorticity.Cycle (price)

abbrev cycleTime (p : Cell) (r : Rig) := p.tick r / p.N
abbrev pulseTime (p : Cell) (r : Rig) := cycleTime p r / price p.N

abbrev active (R : ℝ) := closedBall (0 : R3) (300 * (5 * R))

abbrev outer (p : Cell) (R : ℝ) := 200 * plateau p R

/-- Parameters for physical execution. -/
structure Lab (p : Cell) (r : Rig) (R : ℝ) : Prop extends Stage p R where
  law : Block.Law p
  cut : PocketCut p R
  paid : r.pay.Good
  duration : p.V ^ (-5 : ℝ) ≤ p.tick r
  v : p.E ≤ p.V
  stroke {Q o} : Q ∈ Icc p.N (price p.N) → o.Good Q →
    Cycle.Executable p r (active R) (price p.N ^ 10) (pulseTime p r) (pulse p (5 * R) Q o)

/-- Full wash block. -/
abbrev Compiled (p : Cell) (r : Rig) (R : ℝ) (C : Cal p.N) (t : Aperture p R) :=
  Script p r (active R) p.allowance (p.tick r) fun f g =>
    ∃ F, Experiment p R C (steps p.N) F t ∧ F 0 = f ∧ F (steps p.N) = g

def Production (p : Cell) (r : Rig) (R : ℝ) (C : Cal p.N) (t : Aperture p R) : Prop :=
  ∀ a b, b - a ∈ Icc (p.tick r) 1 →
    ∃ B, Compiled p r R C t B ∧ B.score.a = a ∧ B.score.b = b

variable {R S : ℝ} {C : Cal p.N} {t : Aperture p R} {B : Block}

private theorem state (h : Stage p R) {f} (hf : WellField p.L f) :
    Cycle.StateOK (p.L / p.h) (p.unpack 0 f) where
  toSol := (hf.toSol.comp_add_left _).comp_smul _
  sample y := by
    obtain ⟨x, hx, he⟩ := h.rep y
    exact ⟨x, hx, (he hf).symm⟩

theorem Lab.compile [Big p.N]
    (h : Lab p r R) (w : Lab p r S) (hw : R ≤ S)
    {gear train} (ht : Cycle.TrainGood p.N (design p.N) gear C.op train)
    (full : ∀ o, ‖o‖ ≤ R / S → 2 ≤ gear o) :
    ∃ t : Aperture p R,
      t.outer = outer p S ∧ t.Follows (plateau p S) gear ∧ Production p r R C t := by
  have follows := ht.taper (plateau p S)
  let t : Aperture p R := {
    toTaper := train.taper (plateau p S)
    outer := outer p S
    valid := follows.toValid
    covers := fun _ hx => follows.full _ (full _ (by pay [hx, h.cell, h.room, hw]))
    room := by pay [h.cell, h.room, hw] }
  refine ⟨t, rfl, follows, ?_⟩
  have big := big p.N
  have duration : 0 < p.tick r := by pay [h.duration, h.gap, h.v]
  -- Inner loop: run a train.
  have cycle :
      Cycle.Executable p r (active S) (price p.N ^ 40) (cycleTime p r) (t.step C) := by
    have roomy : Cycle.Roomy p.N p.E (p.L / p.h) (plateau p S) (outer p S) := {
      left := by pay [big, w.gap]
      right := w.log
      aperture := by pay [w.gap, w.cell, w.room]
      outer := by pay [w.cell, w.room]
      margin := by pay [w.cell, w.room] }
    let step i := pulse p (5 * S) train.budget (train.pulse i)
    have run {l u W} (hl : l ≤ u) (hu : u ≤ train.length) (hz : Log p step l u W) :
        Cycle.Run p.N p.E (p.L / p.h) (plateau p S) (outer p S) train l u (cells p W) :=
      ⟨hl, hu, fun i hi => state w.toStage (hz.well i hi), hz.step⟩
    refine program h.law h.paid ht.length_pos (spec := step)
      (fun i hi => w.stroke ⟨ht.budget_lb, ht.budget_le⟩ (ht.pulse i hi))
      Subset.rfl (by pay [ht.length_le, big]) (by pay [ht.length_le, big, duration]) ?_ ?_
    · intro l u W hl hu hz M hM
      have hs := ht.stable roomy (run hl hu hz) (M := M) (fun _ => hM _)
      exact ((Cell.supLe_unpack_iff h.cell.1).mp hs).mono (by pay [big, hM.nonneg])
    · exact fun _ hz => ht.works roomy (run (Nat.zero_le _) le_rfl hz)
  -- Outer loop: repeat the cycle.
  refine program h.law h.paid (steps_pos p.N) (fun _ _ => cycle)
    (closedBall_subset_closedBall (by pay [h.room, hw]))
    ?_ (by pay [big, duration]) ?_ ?_
  · unfold Cell.allowance
    pay [h.gap, big]
  · intro l u W hl hu hz M hM
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hl
    have exp : Experiment p R C m (fun k => W (l + k)) t :=
      ⟨fun k hk => hz.well _ ⟨by omega, by omega⟩,
        fun k hk => hz.step _ ⟨by omega, by omega⟩⟩
    exact (exp.stable h.toStage (by omega) hM m le_rfl).mono (by pay [big, hM.nonneg])
  · exact fun {W} hz => ⟨W, ⟨fun i hi => hz.well i ⟨Nat.zero_le _, hi⟩,
      fun i hi => hz.step i ⟨Nat.zero_le _, hi⟩⟩, rfl, rfl⟩

/-! ## Output geometry -/

variable {ι κ : Type} {c : ι → R3} {c' : κ → R3}
  {d : ι → Dock} {parent : κ → ι} {branch : κ → Dock}

private theorem unique (hw : WashPorts p p.N c c' d parent branch)
    {j k} (he : parent j = parent k) (hb : branch j = branch k) : j = k :=
  (hw.unique _ _ (hw.keep k)).unique ⟨he, hb⟩ ⟨rfl, rfl⟩

variable [Fintype ι] [Fintype κ]

private theorem count (hw : WashPorts p p.N c c' d parent branch) :
    (Fintype.card κ : ℝ) ≤ Fintype.card ι * 6 := by
  let : Fintype Dock := ⟨{.center, .left, .right, .leftFace, .rightFace, .erase},
    fun b => by cases b <;> decide⟩
  have h6 : Fintype.card Dock = 6 := by decide +revert
  have h := Fintype.card_le_of_injective (fun j => (parent j, branch j))
    (fun _ _ he => unique hw (congrArg Prod.fst he) (congrArg Prod.snd he))
  rw [Fintype.card_prod, h6] at h
  exact_mod_cast h

theorem destination [Big p.N] (hp : Lab p r R)
    (hc : Seated p R c) (hw : WashPorts p p.N c c' d parent branch) :
    Destination p R c' parent (outputRadius p.N) where
  radius := ⟨by pay [big p.N], by pay [big p.N]⟩
  inside j := by
    rw [hw.output]
    have hd := offset_le p.N (keeps_ne (hw.keep j))
    refine (norm_sub_le ..).trans ?_
    have h : ‖p.h • (branch j).offset p.N‖ ≤ R := by
      pay [hd, hp.cell, hp.one, big p.N]
    tiny_linarith only [hc.inside (parent j), h]
  sep j k hne he := by
    rw [hw.output, hw.output, he, dist_eq_norm_sub, sub_sub_sub_cancel_left, ← smul_sub]
    have h := offset_gap (N := p.N) (keeps_ne (hw.keep k)) (keeps_ne (hw.keep j))
      (fun hb => hne (unique hw he hb.symm))
    pay [h, hp.cell, big p.N]
  card := by pay [hc.card, count hw, hp.v, hp.gap, big p.N]

/-! ## Activation -/

variable {e : Env} {w : Wire ι}

structure Test (p : Cell) (r : Rig) (R : ℝ) (C : Cal p.N) (t : Aperture p R) (B : Block)
    (c : ι → R3) (e : Env) (w : Wire ι) : Prop where
  lab : Lab p r R
  comp : Compiled p r R C t B
  seats : Seated p R c
  env : Env.Allowed p B.score.I e
  valid : Valid p w

namespace Test
variable (h : Test p r R C t B c e w)
include h

theorem ready : p.Ready (active R) c (p.packWire c w) := by
  refine h.lab.cut.ready h.seats h.valid le_rfl le_rfl ?_
  exact closedBall_subset_closedBall (by pay [h.lab.room])

theorem success : Block.Success p r.work B e (p.packWire c w) :=
  h.lab.law.activate h.comp.reliable le_rfl
    ⟨h.lab.duration.trans h.comp.length.1, h.comp.length.2⟩ h.env h.ready

theorem reach (i) :
    B.Reach ((p.packWire c w).f i) (p.received B.score e c w i) :=
  h.success.reach (h.ready.well i)

theorem trial (i) :
    ∃ f, Trial p R C f t (c i) (w.f i) ∧ f (steps p.N) = p.received B.score e c w i := by
  obtain ⟨f, hf, h0, h1⟩ := h.comp.reach (h.ready.well i) (h.reach i)
  exact ⟨f, ⟨hf, h.lab.toStage, h.seats.inside i, h.valid.packet i, h.valid.sup i,
    h0.trans (Cell.packWire_f ..)⟩, h1⟩

variable [Big p.N]

theorem outside (i) {x} (hx : x ∈ perBox p.L) (ho : 3 * R ≤ ‖x‖) :
    ‖p.received B.score e c w i x‖ ≤ p.expTail 0.0091 := by
  refine (h.lab.law.tail h.comp.reliable le_rfl (h.ready.region i)
    (h.reach i) (h.ready.supp i) (h.ready.bound i) x ?_).trans ?_
  · have he := perDist_triangle p.L 0 (c i) x
    rw [perDist_zero_of_mem_perBox hx] at he
    have hc : perDist p.L 0 (c i) ≤ ‖c i‖ := by simpa using perDist_le p.L 0 (c i)
    have hs : p.tailRad ≤ R := by
      unfold Cell.tailRad
      pay [h.lab.cell, h.lab.gap, h.lab.room]
    tiny_linarith only [ho, he, hc, h.seats.inside i, hs]
  · exact Real.exp_le_exp.mpr (neg_le_neg (by pay [h.lab.gap, big p.N]))

omit [Fintype κ]
theorem goes (hw : WashPorts p p.N c c' d parent branch) :
    GoesTo p.toRoom (p.received B.score e c w) parent (p.port ∘ c')
      (outputRadius p.N) (p.expTail 0.0091) := by
  intro i x hx hf
  rcases le_total (3 * R) ‖x‖ with ho | hi
  · exact h.outside i hx ho
  obtain ⟨f, ht, he⟩ := h.trial i
  rw [← he]
  refine ht.clear (hw.anchor i) hi (fun b hb => ?_)
  obtain ⟨j, hj⟩ := (hw.unique _ _ hb).exists
  rw [← hj.1, ← hj.2, ← hw.output]
  exact hf j hj.1

theorem result (hw : WashPorts p p.N c c' d parent branch)
    {k} (hk : C.Fits k) :
    WashResult p k parent branch w
      ((p.cut B.score c c' parent (outputRadius p.N)).out e w) where
  packet j := by
    rw [Cell.cut_f]
    exact Port.extract_isPacket _ (by pay [big p.N])
      (h.success.session.exit_well _).toSol
  ink _ _ := Cell.cut_ink ..
  near j := by
    obtain ⟨f, ht, he⟩ := h.trial (parent j)
    -- Keep instances consistent in the argument of extract.
    have hout : c' j = c (parent j) - p.h • (branch j).offset p.N := hw.output j
    rw [Cell.cut_f, hout, ← he]
    exact ht.extract (d := branch j) hk (keeps_ne (hw.keep j))
      (keeps_sink (hw.keep j) (hw.anchor _))

end Test

/-! ## Fixed-parameter builder -/

theorem Compiled.works [Big p.N]
    (hB : Compiled p r R C t B) (hp : Lab p r R)
    (hc : Seated p R c) (hw : WashPorts p p.N c c' d parent branch) :
    (p.cut B.score c c' parent (outputRadius p.N)).Works p r.pay r.work p.groupBudget
      (p.port ∘ c) (p.port ∘ c') (Valid p) := by
  refine hp.cut.works B hc (destination hp hc hw) hB.performs le_rfl le_rfl
    (fun _ => id) (fun e w he hv => ?_)
  have test : Test p r R C t B c e w := ⟨hp, hB, hc, he, hv⟩
  exact ⟨test.success, test.goes hw⟩

theorem Production.builder [Big p.N]
    (h : Production p r R C t) (hp : Lab p r R) {k} (hk : C.Fits k) :
    Builder p r R k := by
  intro _ _ _ _ _ _ _ _ _ hc hw a b hab
  obtain ⟨B, hB, rfl, rfl⟩ := h a b hab
  exact ⟨_, rfl, rfl, hB.works hp hc hw,
    fun _ _ he hv => Test.result ⟨hp, hB, hc, he, hv⟩ hw hk⟩

/-! ## Putting the scales together -/

open Analysis.AsymptoticField Filter

theorem labs [Block.Theory] [PocketCutAPI]
    [Stroke.Theory] [Passive.Theory] :
    ForPockets Lab := by
  obtain ⟨d, hd, prim⟩ := Cycle.primitives
  refine ⟨1e130 * d, by pay [hd], ?_⟩
  intro _ p r R a g s b h ha
  obtain ⟨z, hz, hm⟩ := h.margin
  -- Q = Npow (g/d) is the budget for primitives. Leave plenty
  -- of room for every cost in the pulse train (including speed).
  filter_upwards [h.toRigScale.numbers, h.within, h.seat, hm,
    (scalePower_tendsto hz).eventually (eventually_ge_atTop 10000),
    h.tendsto_N.eventually (eventually_ge_atTop 10),
    h.radius, h.speed, h.base, h.logV (show 0 < (0.001 : ℝ) by pay),
    Block.Theory.eventual _ h.toStrokeScale, pocketCut h,
    prim h.toRigScale h.power_le_N]
    with i n within seat mg mlo hN hr hs base hv law cut strokes
  have low := scalePower_mono (show a ≤ 1e-129 * (g / d) by pay [ha, h.width, hd]) i
  rw [Asymptotic.Npow_mul_left_apply] at low
  have high := scalePower_mono (show g / d ≤ g by pay [hd, h.pos]) i
  have qp := scalePower_pos (g / d) i
  refine {
    cell := ⟨n.size.h_pos, by pay [n.facts]⟩
    gap := ⟨n.size.E_one, by pay [qp, base, low, high, n.facts]⟩
    room := ⟨hr.1, by pay [hr.1, within, seat, mg, mlo, n.good.work_min,
      n.good.support_min, n.good.room]⟩
    log := (Real.log_le_log (by pay [n.facts]) (by pay [n.facts])).trans hv
    law := law
    cut := cut
    paid := n.good.pay
    duration := by pay [n.facts, hs.1, hs.2, qp, low, high]
    v := by pay [n.facts]
    stroke := ?_ }
  intro Q o hQ ho x y hxy
  obtain ⟨B, hB, rfl, rfl⟩ := strokes (R := 5 * R i)
    ⟨by pay [hr.1], by pay [hr.1, hr.2, base, low, qp, hN]⟩
    (by pay [hr.1, within, mg, mlo])
    ⟨hQ.1, hQ.2.trans (by pay [base, low, qp, hN])⟩ ho x y
    ⟨le_trans (by pay [base, low, high, qp, hN, hs.1, hs.2]) hxy.1, hxy.2⟩
  exact ⟨B, ⟨law.mono hB.reliable Subset.rfl le_rfl (by pay [hQ.1, hQ.2, hN]),
    hxy, hB.performs, hB.reach⟩, rfl, rfl⟩

/-! ## The standard wash in a pocket -/

private def ballGear (o : R3) := 2 * cutBall 0 1 2 o

private theorem plateau_ballGear (o) (ho : ‖o‖ ≤ 1) : 2 ≤ ballGear o := by
  rw [ballGear, cutBall_one (by norm_num) (by simpa), mul_one]

private theorem ballGear_ok {N : ℝ} [Big N] : Cycle.GearOK N ballGear where
  center := plateau_ballGear _ (by simp)
  supp o ho := by rw [ballGear, cutBall_zero (by norm_num) (by norm_num) (by simpa), mul_zero]
  cost k o :=
    (((jetAt_cutBall (by norm_num) (by norm_num)).const_smul (2 : ℝ)).shrink
      (by rw [show (2 : ℝ) - 1 = 1 by norm_num]; pay [big N])).weaken (by pay [big N])

theorem calibration {N} [Big N] {g} (hg : Cycle.GearOK N g) :
    ∃ (C : Cal N) (t : Cycle.Train), Cycle.TrainGood N (design N) g C.op t := by
  obtain ⟨C, t, hc, ht⟩ := Cycle.make (kernel N) (design_ok N) hg
  exact ⟨⟨C, hc⟩, t, ht⟩

theorem api [Block.Theory] [PocketCutAPI]
    [Stroke.Theory] [Passive.Theory] : API where
  canonical := by
    have kits : ∀ᶠ N in atTop, ∃ k, ∃ C : Cal N, C.Fits k ∧
        ∃ train, Cycle.TrainGood N (design N) ballGear C.op train := by
      filter_upwards [big_eventually] with N hr
      obtain ⟨C, t, ht⟩ := calibration (N := N) ballGear_ok
      obtain ⟨k, hk⟩ := C.exists_kit
      exact ⟨k, C, hk, t, ht⟩
    obtain ⟨k, sel⟩ := kits.choice
    obtain ⟨d, hd, lab⟩ := labs
    refine ⟨k, sel.mono (fun _ ⟨_, hfit, _⟩ => hfit.good), d, hd, ?_⟩
    intro _ p r R a g s b h ha
    have hr := h.tendsto_N.eventually big_eventually
    have hk := h.tendsto_N.eventually sel
    filter_upwards [hr, hk, lab h ha] with i _ ⟨C, hfit, _, ht⟩ hp
    obtain ⟨t, _, _, prod⟩ := hp.compile hp le_rfl ht
      (fun _ hx => plateau_ballGear _ (by pay [hx, hp.room]))
    exact prod.builder hp hfit

end VorticityPreparation.LocalizedVorticity.Wash

end

end OAI.MathematicalPhysics.NavierStokes
