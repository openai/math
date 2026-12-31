module

public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.NearlyInternalCalculus
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tale
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Command
public import OAI.Analysis.AsymptoticField.Flow.Peano
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.HyperfiniteJoining.ReelTheory
import OAI.Analysis.AsymptoticField.Hyperfinite.Hyper.Closed
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.Transit

/-!
# Assembling the Tip layer

Paper II (A5) turn stretches. The solutions run contrary to the slot
clock. Assemble backward-stitching output into a physical-time solution
for each input stress. Markers on all normalized steps let us use
the scene and ribbon theorems. Finish with analytic dependence and
exterior estimates.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.Flow
open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.Stress OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.Tip.SlotAssembly

open Analysis.AsymptoticField Set Metric
open Step hiding Scene
open scoped FastCol

/-!
## The array of steps and its fields

The solving/stitching construction yields voyages: matched solutions
on all the traversals. Arrange the steps in slot time, assembling
physical seam identities and joint near-internality.
-/

section

variable [Scale] [Params] [Solver] {g : Seg} {f : Hyper ℕ → PrescribedStep} {δ σ : 𝓡}
  {x y : Data} {a : Hyper ℕ → Route}

theorem leg_chains (h : Voyage.Leg g f δ σ x y a) (pos : 0 < g.n) :
    Chains g.n a Route.physicalStart Route.physicalEnd x y := by
  obtain ⟨X, hx, hy, b⟩ := h.hops
  exact {
    start := (b 0 pos).start_eq.trans hx
    stop := by
      rw [(b _ (Hyper.hpred_lt pos)).stop_eq, Hyper.hsucc_hpred pos, hy]
    seam i hi := by
      rw [(b i (Hyper.hsucc_le_iff.mp hi.le)).stop_eq, (b _ hi).start_eq]
  }

end

theorem expand_chains {Z α : Type} {k : ℕ} [NeZero k] {a : Fin k → α}
    {L R : α → Z} (X : ℕ → Z)
    (h : ∀ i : Fin k, L (a i) = X i ∧ R (a i) = X (i.val + 1)) :
    Chains (Hyper.std k) (expand a) L R (X 0) (X k) := by
  have l (i) (hi : i < k) : L (expand a (Hyper.std i)) = X i :=
    (congrArg L (expand_std a ⟨i, hi⟩)).trans (h _).1
  have r (i) (hi : i < k) : R (expand a (Hyper.std i)) = X (i + 1) :=
    (congrArg R (expand_std a ⟨i, hi⟩)).trans (h _).2
  have pos := NeZero.pos k
  exact {
    start := l 0 pos
    stop := (r (k - 1) (by omega)).trans (congrArg X (by omega))
    seam i hi := by
      obtain ⟨j, rfl⟩ := Hyper.std_of_le_std
        (Hyper.hsucc_le_iff.mp hi.le).le
      have hj : j + 1 < k := Hyper.std_nat_strictMono.lt_iff_lt.mp hi
      exact (r _ (by omega)).trans (l _ hj).symm
  }

section
wvariable Sails DatesOK

/-- A solved array. Indexed as placed; the step end is its left time. -/
structure Goes [Engine] (u : Input) (c : Ctrl) (a : Hyper ℕ → Route) : Prop where
  run : runs u c
  step : ∀ ⦃i⦄, i < dates.n →
    Voyage.Hop (rate i) (row c i) d u.stress (a i).physicalStart (a i).physicalEnd (a i)
  report : ∀ ⦃i⦄, i < dates.n → Engine.Report (a i)
  seams : Chains dates.n a Route.physicalEnd Route.physicalStart (send u c) u.state
  raw : NIReads dates.n a (Engine.dates ×ˢ univ) (fun b => Function.uncurry (Engine.raw b))
  ink : NIReads dates.n a (Engine.dates ×ˢ univ) (fun b => Function.uncurry (Engine.ink b))

def fleet (u : Input) (c : Ctrl) :=
  arrange Layout.geo.h.n Layout.geo.v.n (voyage u c).h (voyage u c).t (voyage u c).v

theorem fleet_plot {u c} (hu : Input.Plot u) (hc : Disc c)
    (h : ∀ z, ‖z‖ < 1 → runs (u z) (c z)) {i} (hi : i < dates.n) :
    Route.Plot (fun z => fleet (u z) (c z) i) := by
  have p := Sails.plot hu hc h
  rw [DatesOK.n] at hi
  rcases arrange_cases hi with ⟨j, hj, e⟩ | ⟨j, e⟩ | ⟨j, hj, e⟩ <;>
    simp only [fleet, e]
  · exact p.h j hj
  · exact p.t j
  · exact p.v j hj

wvariable EngineOK LayoutOK

theorem fleet_goes {u c} (h : runs u c) : Goes u c (fleet u c) := by
  obtain ⟨X, H, trim, V⟩ := Sails.pass h
  obtain ⟨_, _, _, horizontal⟩ := H.hops
  obtain ⟨_, _, _, vertical⟩ := V.hops
  let a := fleet u c
  have step ⦃i⦄ (hi : i < dates.n) :
      Voyage.Hop (rate i) (row c i) d u.stress (a i).physicalStart (a i).physicalEnd (a i) := by
    have forget {r f x z b} (p : Voyage.Hop r f d u.stress x z b) :
        Voyage.Hop r f d u.stress b.physicalStart b.physicalEnd b :=
      { p with start_eq := rfl, stop_eq := rfl }
    rw [DatesOK.n] at hi
    unfold rate row a fleet
    rcases arrange_cases hi with ⟨j, hj, e⟩ | ⟨j, e⟩ | ⟨j, hj, e⟩ <;> rw [e, e, e]
    · exact forget (horizontal j hj)
    · exact forget (trim j)
    · exact forget (vertical j hj)
  have hni := EngineOK.ni (fun i hi => (horizontal i hi).toValid) H.bulk
  have vni := EngineOK.ni (fun i hi => (vertical i hi).toValid) V.bulk
  have row i := EngineOK.report (trim i).toValid
  refine ⟨h, step, fun _ hi => EngineOK.report (step hi).toValid, ?_, ?_, ?_⟩
  · have mh := LayoutOK.good.horizontal.length
    have nv := LayoutOK.good.vertical.length
    have k : 0 < Hyper.std numTiers := Hyper.std_nat_strictMono (NeZero.pos _)
    rw [DatesOK.n]
    exact chains_reverse (chains_append mh (add_pos k nv)
      (leg_chains H mh) (chains_append k nv
        (expand_chains X (fun i => ⟨(trim i).start_eq, (trim i).stop_eq⟩))
        (leg_chains V nv)))
  · rw [DatesOK.n]
    exact niReads_arrange .mv hni.1 (fun j => (row j).raw_reg.ni) vni.1
  · rw [DatesOK.n]
    exact niReads_arrange .mv hni.2 (fun j => (row j).ink_reg.ni) vni.2

end

namespace Goes

variable [Params] [Scale] [Solver] [Layout] [Routes] [Times] [Rigging] [Calendar] [Engine]
variable {u : Input} {c : Ctrl} {a : Hyper ℕ → Route} (g : Goes u c a)
include g

theorem match_in : Engine.Match (a (dates.n - 1)) 0 u.state := by
  rw [← g.seams.stop]
  exact (g.report dates.last_lt).start

theorem match_out : Engine.Match (a 0) 1 (send u c) := by
  rw [← g.seams.start]
  exact (g.report dates.pos).stop

theorem match_seam {i} (hi : i + 1 < dates.n) :
    Engine.raw (a i) 0 = Engine.raw (a (i + 1)) 1 ∧
    Engine.ink (a i) 0 = Engine.ink (a (i + 1)) 1 := by
  have h : Engine.Match (a i) 0 (a i).physicalStart :=
    (g.report (Hyper.hsucc_le_iff.mp hi.le)).start
  rw [g.seams.seam hi] at h
  exact ⟨h.1.trans (g.report hi).stop.1.symm, h.2.trans (g.report hi).stop.2.symm⟩

end Goes

/-!
## Exact buffer identities throughout the solved array

The labels are transported through each step, and spatially confined.
In particular any nonzero label value attained is attained at step
entry: follow a trajectory back to entry (the transport identity
itself guarantees bounded continuation).

This propagates the buffer identities through the *whole* stage.
Indeed, use joint near-internality to maximize the defect multiplied
by a strictly increasing positive weight on the step index. By transport
and seams, a positive maximum could only occur on the final index
(first step in solving order), but its entry meets the identities.
-/

section
variable [Scale]

def defect (t : Tag) :=
  (t.a * (t.g - 1)) ^ 2 + (t.g * (t.A - 1)) ^ 2

theorem defect_ni : NearlyInternal defect := by
  unfold defect Tag.a Tag.g Tag.A
  fun_prop

theorem defect_nonneg (t : Tag) : 0 ≤ defect t :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem defect_eq (t : Tag) : defect t = 0 ↔ t.Marker := by
  rw [defect, add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)]
  simp only [sq_eq_zero_iff, mul_eq_zero, sub_eq_zero, or_iff_not_imp_left]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.force, h.buffer⟩⟩

theorem nz {t : Tag} (h : 0 < defect t) : t ≠ 0 := by
  rintro rfl
  simp [defect, Tag.a, Tag.g] at h

variable [Solver] [Engine] [Params] {a : Route} (h : Engine.Report a)
include h

theorem follow {t s} (ht : uIcc t s ⊆ Engine.dates)
    {y} (hy : CTraj (Engine.vel a) y (uIcc t s)) :
    Engine.ink a s (y s) = Engine.ink a t (y t) := by
  exact HyperfiniteJoining.constant_traj hy h.ink_reg (Engine.dates_open.prod isOpen_univ)
    (fun _ hr => ⟨ht hr, trivial⟩) (fun _ hr => h.transported _ (ht hr) _)

theorem replay {t} (ht : t ∈ Engine.dates) {x}
    (hne : Engine.ink a t x ≠ 0) :
    ∃ z ∈ closedBall 0 1, Engine.ink a 0 z = Engine.ink a t x := by
  have z := Engine.dates_time.conn.uIcc_subset ht Engine.dates_zero
  have ni := h.vel_reg.ni.mono (prod_mono z Subset.rfl)
  obtain ⟨y, hy, hy0⟩ := NearlyInternalOn.exists_traj_of_bound ni (x := x) (B := 1) (by
    intro s hs y hy hy0
    have e := follow h ((uIcc_subset_uIcc_left hs).trans z) hy
    rw [hy0] at e
    exact mem_closedBall_zero_iff.mp
      (h.ink_confined s (z hs) (fun g => hne (e.symm.trans g))))
  have e := follow h z hy
  rw [hy0] at e
  exact ⟨_, h.ink_confined 0 (z right_mem_uIcc) (fun g => hne (e.symm.trans g)), e⟩

end

section

variable [Params] [Scale] [Solver] [Layout] [Routes] [Times] [Rigging] [Calendar] [Engine]
variable {u : Input} {c : Ctrl} {a : Hyper ℕ → Route} (g : Goes u c a)
include g

theorem no_defect
    (input : u.state.Marker) {i} (hi : i < dates.n) : Engine.Marked (a i) := by
  let w j := dates.t j - dates.start + 1
  have pos {j} (hj : j < dates.n) : 0 < w j :=
    add_pos_of_nonneg_of_pos (sub_nonneg.mpr (dates.seg_subset hj (dates.left_mem hj)).1)
      one_pos
  let f (p : Hyper ℕ × AsymptoticVector3) := w p.1 * defect (Engine.ink (a p.1) 0 p.2)
  obtain ⟨K, hK, hb⟩ := exists_kSet_superset (B := (closedBall (0 : AsymptoticVector3) 1))
    isBounded_closedBall
  have nf : NearlyInternalOn f (Iio dates.n ×ˢ K) := by
    refine (((dates.ni.comp NearlyInternalOn.id.fst (fun _ hp => Iio_subset_Iic_self hp.1)).sub
      (.const _)).add (.const _)).mul (defect_ni.after ?_)
    exact g.ink.comp (NearlyInternalOn.id.fst.prod
      ((NearlyInternalOn.const 0).prod NearlyInternalOn.id.snd))
      (fun _ hp => ⟨hp.1, Engine.dates_zero, trivial⟩)
  intro t ht x
  rw [← defect_eq]
  by_contra hx
  have dh := (defect_nonneg _).lt_of_ne (Ne.symm hx)
  obtain ⟨z, hz, e⟩ := replay (g.report hi) ht (nz dh)
  have iz : (i, z) ∈ Iio dates.n ×ˢ K := ⟨hi, hb hz⟩
  obtain ⟨⟨j, y⟩, ⟨hj : j < dates.n, _⟩, mx⟩ :=
    ((Hyper.kSet_Iio _).prod hK).exists_isMaxOn ⟨_, iz⟩ nf
  have dy : 0 < defect (Engine.ink (a j) 0 y) := by
    have df : 0 < f (i, z) := mul_pos (pos hi) (by simpa [e] using dh)
    exact (mul_pos_iff_of_pos_left (pos hj)).mp (df.trans_le (mx iz))
  by_cases he : j = dates.n - 1
  · rw [he, g.match_in.2, (defect_eq _).mpr (input y)] at dy
    exact lt_irrefl _ dy
  have hj' : j + 1 < dates.n := (Hyper.hsucc_le hj).lt_of_ne fun e =>
    he (by rw [← e, add_tsub_cancel_right])
  rw [(g.match_seam hj').2] at dy
  obtain ⟨b, bk, eb⟩ := replay (g.report hj') Engine.dates_one (nz dy)
  have rise : w j < w (j + 1) :=
    add_lt_add_left (sub_lt_sub_right (dates.step _ hj) _) _
  apply (mx (show (j + 1, b) ∈ _ from ⟨hj', hb bk⟩)).not_gt
  change w j * defect (Engine.ink (a j) 0 y) < w (j + 1) * defect (Engine.ink (a (j + 1)) 0 b)
  rw [eb, (g.match_seam hj').2]
  exact mul_lt_mul_of_pos_right rise dy

wvariable Tuned

theorem Goes.mark {i} (hi : i < dates.n) : Engine.Marked (a i) :=
  no_defect g (Tuned.runs_valid g.run).ready.marker hi

end

public theorem marked :
    WStep (DatesOK LayoutOK Tuned Sails EngineOK) (: Marked) := by
  filter_upwards with p
  intros
  refine ⟨fun u c h x => ?_⟩
  rw [← (fleet_goes h).match_out.2]
  exact (fleet_goes h).mark dates.pos 1 Engine.dates_one x

/-!
## The solved layer for a single run

Applying slot assembly results to a matched array from the turn stretches.
The chart route and coarse estimates get us through the many steps even
for ambient stability at zero stress. This gives the fixed-stress result;
separately we'll assemble analytic dependence and exterior estimates.
-/

open HyperfiniteJoining hiding Route

section
variable [Scale] [Calendar] [Engine]

def clip (a : Hyper ℕ → Route) (i : Hyper ℕ) :=
  Engine.raw (a i) ∘ phase i

def stamp (a : Hyper ℕ → Route) (i : Hyper ℕ) :=
  Engine.labels (a i) ∘ phase i

def film (a : Hyper ℕ → Route) : 𝓡 → Raw :=
  dates.glue (clip a)

def labels (a : Hyper ℕ → Route) : 𝓡 → HyperfiniteJoining.Tag :=
  dates.glue (stamp a)

variable [Params]

abbrev season := stage dates.start dates.stop
abbrev part (i : Hyper ℕ) := thicken Slot.tiny (dates.seg i)

end

section

wvariable DatesOK

theorem in_phase {i} (hi : i < dates.n) : MapsTo (phase i) (part i) Engine.dates := by
  intro x hx
  obtain ⟨t, ht, e⟩ := thick_phase hi Slot.tiny hx
  have p := (fits.2 _ hi).trans_eq (norm_dur hi)
  rw [← sub_add_cancel (phase i x) t]
  exact um_add (e.le.trans p) (Engine.dates_Icc ht)

theorem active_phase {t} (ht : t ∈ season) : phase (dates.idx t) t ∈ Engine.dates :=
  in_phase (dates.idx_lt t) (dates.thicken_idx ht)

def pool : Set (Hyper ℕ × 𝓡 × AsymptoticVector3) := {p | p.1 < dates.n ∧ p.2.1 ∈ part p.1}

theorem retime {α Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
    {a : Hyper ℕ → α} {f : α → 𝓡 × AsymptoticVector3 → Y}
    (h : NIReads dates.n a (Engine.dates ×ˢ univ) f) :
    NearlyInternalOn (fun p => f (a p.1) (phase p.1 p.2.1, p.2.2)) pool :=
  h.comp (NearlyInternalOn.id.fst.prod
    ((ni_phase NearlyInternalOn.id.fst NearlyInternalOn.id.snd.fst (fun _ hp => hp.1)).prod
    NearlyInternalOn.id.snd.snd)) (fun _ hp => ⟨hp.1, in_phase hp.1 hp.2, trivial⟩)

end

section

wvariable DatesOK Routed RoutesOK
variable [HarmCol]

theorem season_command {c : Ctrl} (h : c.Good) : Command season (incident c) := by
  have r : Regular (Cmd.wave c) := by
    rw [Routed.wave]
    exact (placed h).active.reg
  exact Command.ceval r

end

namespace Goes

variable [Params] [Scale] [Solver] [Layout] [Routes] [Times] [Rigging] [Calendar] [Engine]
variable {u : Input} {c : Ctrl} {a : Hyper ℕ → Route} (g : Goes u c a)
include g

theorem clip_seam {i} (hi : i + 1 < dates.n) :
    clip a i (dates.t (i + 1)) = clip a (i + 1) (dates.t (i + 1)) := by
  simp only [clip, Function.comp_apply, phase_left,
    phase_right (Hyper.hsucc_le_iff.mp hi.le)]
  exact (g.match_seam hi).1

theorem stamp_seam {i} (hi : i + 1 < dates.n) :
    stamp a i (dates.t (i + 1)) = stamp a (i + 1) (dates.t (i + 1)) := by
  simp only [stamp, Function.comp_apply, phase_left,
    phase_right (Hyper.hsucc_le_iff.mp hi.le)]
  unfold Engine.labels
  rw [(g.match_seam hi).2]

theorem out : film a dates.start = (send u c).raw :=
  (dates.glue_eq (fun _ h => g.clip_seam h) dates.pos (dates.left_mem dates.pos)).trans (by
    rw [clip, Function.comp_apply, phase_left]
    exact g.match_out.1)

theorem accept :
    film a dates.stop = u.state.raw ∧
    labels a dates.stop = fun x => ((u.state.tag x).A, (u.state.tag x).X) := by
  rw [Timeline.stop, ← dates.last_add]
  have r := dates.right_mem dates.last_lt
  constructor
  · refine (dates.glue_eq (fun _ h => g.clip_seam h) dates.last_lt r).trans ?_
    rw [clip, Function.comp_apply, phase_right dates.last_lt]
    exact g.match_in.1
  · refine (dates.glue_eq (fun _ h => g.stamp_seam h) dates.last_lt r).trans ?_
    rw [stamp, Function.comp_apply, phase_right dates.last_lt]
    unfold Engine.labels
    rw [Timeline.last, g.match_in.2]

theorem entry : film a dates.stop = u.state.raw := g.accept.1

wvariable DatesOK

theorem speed {t} (ht : t ∈ season) : PhysicalVelocity (film a t).ω :=
  (g.report (dates.idx_lt t)).velocity _ (active_phase ht)

wvariable Tuned RoutesOK Routed FarApart
variable [HarmCol]

theorem imposed {i} (hi : i < dates.n) {t} (ht : t ∈ part i) :
    incident c t = d⁻¹ • Engine.imposed (a i) (phase i t) := by
  rw [incident_pulse (Tuned.runs_good g.run) hi ht, ← (g.step hi).imposed]
  rfl

theorem clip_scene {i} (hi : i < dates.n) :
    Scene (part i) (incident c) (fun _ => 1) (fun _ => u.stress)
      budget sight (clip a i) := by
  have core := (g.report hi).scene (g.mark hi)
  refine Scene.congr (Scene.affine core isOpen_thicken (in_phase hi)
    (phase_affine hi) ?_ ?_) (fun _ ht => (g.imposed hi ht).symm) ?_
    (fun _ _ => (g.step hi).prestress) (fun _ _ => rfl)
  · rw [norm_inv_d, max_self, one_mul]
    exact Real.exp_le_exp.mpr (by separate)
  · rw [norm_inv_d, one_mul]
    exact Real.exp_le_exp.mpr (by separate)
  · intro t _
    rw [(g.step hi).duration, inv_mul_cancel₀ d_ne]

variable [NearlyInternal.ColKernelTheory]

theorem projected :
    Scene season (incident c) (fun _ => 1) (fun _ => u.stress) budget sight (film a) ∧
      ∀ i, i < dates.n → EqOn (film a) (clip a i) (part i) :=
  Scene.glue fits (fun _ hi => g.clip_scene hi)
    (by rw [Slot.tiny, budget, ← Real.exp_neg, Real.exp_le_exp]; separate)
    (season_command (Tuned.runs_good g.run)).reg (.const _) (.const _)
    (retime g.raw) (fun _ hi => g.clip_seam hi)

theorem scene :
    Scene season (incident c) (fun _ => 1) (fun _ => u.stress) budget sight (film a) :=
  g.projected.1

theorem stamp_ribbon {i} (hi : i < dates.n) :
    Ribbon (part i) (fun t => (film a t).vel (incident c t) 1) gear (stamp a i) := by
  refine Ribbon.congr (Ribbon.affine (g.report hi).ribbon
    isOpen_thicken (in_phase hi) (phase_affine hi) ?_) ?_ (fun _ _ => rfl)
  · rw [norm_inv_d, max_self, one_mul]
    exact Real.exp_le_exp.mpr (by separate)
  · intro t ht
    beta_reduce
    rw [g.projected.2 _ hi ht, clip, Function.comp_apply, g.imposed hi ht]
    funext x
    simp only [Pi.smul_apply, Engine.vel, Raw.vel, (g.step hi).duration, one_smul,
      smul_add, inv_smul_smul₀ d_ne]

theorem ribbon :
    Ribbon season (fun t => (film a t).vel (incident c t) 1) gear (labels a) := by
  refine (Ribbon.glue fits (fun _ hi => g.stamp_ribbon hi)
    ?_ ?_ (fun _ hi => g.stamp_seam hi)).1
  · exact g.scene.reg_vel (season_command (Tuned.runs_good g.run)).reg (.const _)
  · have h := retime g.ink
    exact (h.fst.apply 2).prod h.snd

theorem marks : HyperfiniteJoining.Marked (film a dates.stop) (labels a dates.stop) := by
  have valid := Tuned.runs_valid g.run
  have m : dates.stop ∈ season :=
    ⟨_, dates.stop_mem, by simpa using fits.pos⟩
  have r : Regular (labels a dates.stop) := g.ribbon.reg.holdLeft m
  rw [g.accept.2] at r
  rw [g.entry, g.accept.2]
  simp only [valid.label]
  refine Ribbon.marked_label (A := fun x => (u.state.tag x).A) r.fst ?_
  exact fun x hx => valid.buffer x (fun e => hx (by
    change u.state.b x • _ = 0
    rw [e, zero_smul]))

wvariable LayoutOK

theorem room (hu : u.stress = 0) :
    Room (fun t => (film a t).vel (incident c t) 1)
      (incident c) season workspace 1 budget := by
  have gc := Tuned.runs_good g.run
  obtain ⟨_, path⟩ := route gc
  have mild : Mild dates (film a) fee (de (-0.9)) := {
    nonneg := Real.exp_nonneg _
    small _ hi := by
      rw [norm_dur hi, mul_one, fee]
      unfold de
      rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_lt_one_iff]
      push_cast
      separate
    velocity _ ht x _ := (g.speed ht).vel x
    vacuum := ⟨_, Real.exp_pos _, fun _ ht x _ => (g.speed ht).vac x⟩
  }
  have s := g.scene
  rw [hu] at s
  exact (Route.stable path mild (season_command gc) s g.ribbon g.marks).room

end Goes

/-!
## Conclusion of slot assembly for the Tip stage

Using solutions for a whole entering family of data parameterized
by stress. We have exterior analytic dependence throughout that
range and analytic dependence of even the interior raw fields on
a smaller disc; this is arranged on the individual steps during
the solve. Here we wrap it up for the whole assembled stage,
applying the packing scope results.
-/

section

wvariable DatesOK Sails EngineOK LayoutOK

def layer (s : Season) : Vortex :=
  fun q => film (fleet (s.input q.2) s.trim) q.1

theorem response {s σ} (hs : Season.Test s σ) {t} (ht : t ∈ season) (x : AsymptoticVector3) :
    (1 < ‖x‖ → Disc (fun z => (layer (s z)).b (t, σ z) x)) ∧
    (∀ a : 𝓡, ‖a‖ < Engine.cost⁻¹ → Disc (fun z => layer (s (a * z)) (t, σ (a * z)) x)) := by
  have h z hz := (hs.valid z hz).run _ (hs.bound z hz)
  have hi := dates.idx_lt t
  have plot := fleet_plot (hs.plot.input hs.stress hs.bound) hs.plot.trim h hi
  have valid z hz := ((fleet_goes (h z hz)).step hi).toValid
  exact ⟨EngineOK.exterior valid plot _ (active_phase ht) x,
    fun a ha => EngineOK.disc valid plot a ha _ (active_phase ht) x⟩

wvariable Routed RoutesOK Tuned FarApart
variable [HarmCol] [NearlyInternal.ColKernelTheory]

theorem reel {s : Season} (h : s.Valid) :
    Reel season (incident s.trim) (fun _ => 1) budget (layer s) where
  large := Real.one_le_exp_iff.mpr (by separate)
  command := season_command (Tuned.runs_good (h.run 0 Season.zero_bound))
  scene σ hσ := by
    have w : ‖σ‖ ≤ seasonRadius := by
      apply hσ.le.trans
      rw [budget, ← Real.exp_neg]
      exact Real.exp_le_exp.mpr (by separate)
    have g := (fleet_goes (h.run σ w)).scene
    rw [h.stress σ w] at g
    simp only [mul_one]
    exact g
  disc t ht x a ha := by
    refine Season.restrict h (f := fun s σ => layer s (t, σ) x) (ha.trans_le ?_)
      (fun _ _ test => (response test ht x).2)
    rw [budget, Engine.cost, de, seasonRadius, ← Real.exp_neg, ← Real.exp_neg,
      ← Real.exp_add, Real.exp_le_exp]
    separate

theorem ambient {s : Season} (h : s.Valid) :
    Ambient season (incident s.trim) (fun _ => 1) budget (pe (-1000)) 1 (layer s) := by
  have g := fleet_goes (h.run 0 Season.zero_bound)
  refine Reel.ambient (reel h) le_rfl dates.start_lt_stop ?_
    (g.room (h.stress 0 Season.zero_bound)) ?_
  · rw [DatesOK.start, DatesOK.stop, Slot.flip_gap.2]
    exact Real.exp_le_one_iff.mpr (by norm_num)
  · exact fun _ ht x hx => ((g.speed ht).ext x hx).trans
      (Real.exp_le_exp.mpr (by separate))

theorem glow {s} (hp : Season.Plot s) (hv : ∀ z, ‖z‖ < 1 → (s z).Valid) :
    Glow season (layer ∘ s) :=
  Reel.glow (fun z hz => ⟨_, _, (ambient (hv z hz)).toHarvest⟩) (fun p hp' x hx =>
    (response (Season.horizontal (σ := p.2) hp hv (by simpa using hp'.2)) hp'.1 x).1 hx)

end

public theorem tale [HarmCol] [NearlyInternal.ColKernelTheory] :
    WStep (DatesOK Sails EngineOK LayoutOK Routed RoutesOK Tuned FarApart)
      (Tale : TaleLaw) := by
  filter_upwards with p
  intros
  let t : Tale := ⟨layer⟩
  exact ⟨t, {
    ambient := by
      intro s h
      rw [← DatesOK.start, ← DatesOK.stop]
      exact ambient h
    input := by
      intro s h σ hσ
      rw [← DatesOK.stop]
      exact (fleet_goes (h.run σ (Season.tiny_bound hσ))).entry
    output := by
      intro s h σ hσ
      rw [← DatesOK.start]
      exact (fleet_goes (h.run σ (Season.tiny_bound hσ))).out
    glow := by
      intro s hp hv
      rw [← DatesOK.start, ← DatesOK.stop]
      exact glow hp hv
  }⟩

end HarmonicTransfer.Tip.SlotAssembly

end

end OAI.MathematicalPhysics.NavierStokes
