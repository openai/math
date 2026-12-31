module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Route
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.JEq
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSafe
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Skein.SecondTailRay
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEPeriodLimits -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.Cost -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.SecondFlightAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondVenueAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTubeAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBoundary -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcReprice

-- internal

/-!
# Exterior propagation — packet geometry

A packet has two **legs**, the incoming one identified with the
`strip` in flight coordinates and the outgoing one compact in spacetime.
Each leg includes its entire cut (labelled at a fixed time). Legs lie
in the exterior chart and are given in the reference period; their
echoes are disjoint. Main results at any width up to W = 32 times the
job's width parameter; this is where we have ray geometry with a
smooth decoder even at the edges.

We work under `Skein.Play` (deck and sound venue); both `At` (event on
a leg) and `Fly` (flight coordinates) include this assumption.

* `Play.cut_leg`, `fire_leg`: firing into legs.
* `Play.rig_eq`: rig and incoming leg correspond.
* `Play.follow`: estimates propagating label data by the decoder.
* `Play.rig_iff`: characterizing flight estimates in event coordinates.
* `Job.sym_lid`: ordinary estimates on upper-bounded time ranges.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

set_option autoImplicit false

noncomputable section
section
namespace Skein

@[expose] public section

open Veil ER Set Filter Topology
open Corner hiding Pt
open scoped Accelerate
open Job.Venue

variable {c : Source.Config} [c.Ready] {j : Job c} {v : j.Venue}
variable {i : j.Id} {x p : Pt} {b w : ℝ}
variable {t : ℝ} {B : Branch}

local notation "W" => (32*j.w)
local notation "β" => (j.beam i)
local notation "γ" => Axis.fire (Beam.a (j.beam i)) j.G

-- Uniform ready hypothesis (also where results wouldn't need it).

set_option linter.unusedSectionVars false

lemma play (hs : Scene v) : Play v := /-impl-/ ⟨hs.sound, hs.ground.deck⟩

/-! ### Packet geometry -/

def flank (k : j.Id) (p : Pt) : Branch :=
  if j.tv k < p 0 then .outgoing else .incoming

/-- One packet leg, with branch `B` and width `w`, node `k`. -/
def leg (v : j.Venue) (k : j.Id) (B : Branch) (w : ℝ) :=
  v.band k w ∩ {p | flank k p = B}

lemma band_mono (hb : b ≤ w) : v.band i b ⊆ v.band i w := /-impl-/
  fun _ hp => ⟨hp.1, (β).tube_mono hb hp.2⟩

lemma leg_mono (hb : b ≤ w) : leg v i B b ⊆ leg v i B w := /-impl-/
  fun _ hp => ⟨band_mono hb hp.1, hp.2⟩

structure At (v : j.Venue) (k : j.Id) (p : Pt) : Prop extends Play v where
  mem : p ∈ v.band k (32*j.w)

lemma Play.atBand (h : Play v) (hw : w ≤ W) (hp : p ∈ v.band i w) :
    At v i p := /-impl-/ ⟨h, band_mono hw hp⟩

/-- Time further from the vertex than the cut (allowing equality). -/
def beyond (v : j.Venue) (i : j.Id) (t : ℝ) : Branch → Prop
  | .incoming => t ≤ v.cutTime i .incoming
  | .outgoing => v.cutTime i .outgoing ≤ t

lemma Play.beyond_iff (h : Play v) :
    beyond v i (p 0) B ↔ v.half ≤ |p 0 - j.tv i| ∧ flank i p = B := /-impl-/ by
  cases B <;>
    simp only [le_abs, beyond, cutTime, Branch.sgn, flank,
      ite_eq_left_iff, ite_eq_right_iff, reduceCtorEq, imp_false, not_not]
  · constructor
    · intro e; exact ⟨.inr (by linarith only [e]), by linarith only [e, h.half_pos]⟩
    · rintro ⟨l|l, t⟩ <;> linarith only [l, t, h.half_pos]
  · constructor
    · intro e; exact ⟨.inl (by linarith only [e]), by linarith only [e, h.half_pos]⟩
    · rintro ⟨l|l, t⟩ <;> linarith only [l, t, h.half_pos]

lemma Play.cut_in (v : j.Venue) (k : j.Id) : v.cutTime k .incoming = v.cut k := /-impl-/ by
  simp [cutTime, Branch.sgn, cut, sub_eq_add_neg]

namespace At
variable (h : At v i p)
include h

lemma punct : p ∈ (β).punct j.G W := /-impl-/
  h.exterior_punct le_rfl h.mem.2 h.mem.1

lemma lab : (β).dec p ∈ Labels (β).o W := /-impl-/ (h.beam i).mem h.punct
lemma ne : p 0 ≠ (β).dec p 0 := /-impl-/ (h.beam i).ne h.punct
lemma back : γ ((β).dec p) (p 0) = p := /-impl-/ (h.beam i).fire_dec h.punct

lemma onRay : On v i ((β).dec p) (p 0) := /-impl-/
  ⟨h.toPlay, h.lab, h.mem.2.1, by rw [h.back]; exact h.mem.1.1⟩

lemma band_of (hl : (β).dec p ∈ Labels (β).o w) : p ∈ v.band i w := /-impl-/
  ⟨h.mem.1, h.mem.2.1, _, hl, h.back⟩

lemma label_of (hp : p ∈ v.band i w) : (β).dec p ∈ Labels (β).o w := /-impl-/ by
  rcases le_total w W with hw | hw
  · exact (h.beam_of hw i).mem (h.exterior_punct hw hp.2 hp.1)
  · exact labels_mono hw h.lab

lemma dec_reg : CAt ⊤ (β).dec p := /-impl-/ (h.beam i).dec_reg h.punct

lemma near_label : ∀ᶠ q in 𝓝 p, Label ((β).dec q) := /-impl-/ by
  have e := (h.onRay.decodes h.ne).back
  rw [h.back] at e
  exact e.mono fun q hq => hq.1

lemma gap : v.half ≤ |p 0 - j.tv i| := /-impl-/ ((h.exterior_clock h.mem.2).mp h.mem.1).2

lemma early (hb : flank i p = .incoming) : p 0 ≤ v.cut i := /-impl-/ by
  rw [← Play.cut_in]
  exact (h.beyond_iff (B := .incoming)).mpr ⟨h.gap, hb⟩

lemma late (hb : flank i p = .outgoing) : v.cutTime i .outgoing ≤ p 0 := /-impl-/
  (h.beyond_iff (B := .outgoing)).mpr ⟨h.gap, hb⟩

lemma after (hb : flank i p = .outgoing) : (β).dec p 0 < p 0 := /-impl-/ by
  have a := h.late hb
  unfold cutTime Branch.sgn Job.tv at a
  linarith only [a, h.narrow_half, (abs_le.mp (labels_time h.lab)).2]

lemma flank_near : ∀ᶠ q in 𝓝 p, flank i q = flank i p := /-impl-/ by
  have e : p 0 ≠ j.tv i := sub_ne_zero.mp (abs_pos.mp (h.half_pos.trans_le h.gap))
  unfold flank
  rcases lt_or_gt_of_ne e with k | k
  · filter_upwards [(continuous_apply 0).continuousAt.eventually (gt_mem_nhds k)] with q hq
    rw [ite_eq_right (not_lt_of_ge (le_of_lt hq)), ite_eq_right k.not_gt]
  · filter_upwards [(continuous_apply 0).continuousAt.eventually (lt_mem_nhds k)] with q hq
    rw [ite_eq_left hq, ite_eq_left k]

lemma decodes (hx : x ∈ Labels (β).o W) (he : γ x (p 0) = p) :
    (β).dec p = x := /-impl-/ by
  have k : p 0 ≠ x 0 := by
    rintro e
    have u := h.gap
    rw [e, Job.tv] at u
    exact h.narrow_half.not_ge (u.trans (labels_time hx))
  have d := (h.beam i).dec_fire hx h.mem.2.1 k
  rwa [he] at d

lemma ray_iff (hw : w ≤ W) (n : ℤ) :
    j.echo n p ∈ v.rays w ↔ (β).dec p ∈ (v.hub i 0).cap w := /-impl-/ by
  constructor
  · rintro ⟨k, m, x, hx, ht, he⟩
    rw [← Job.echo_add] at ht he
    have l := labels_mono hw ((v.hub k 0).cap_subset_labels w hx)
    obtain ⟨rfl, e⟩ := h.isolated i k (m+n) p (Or.inl h.mem.2)
      (Or.inl ⟨ht, x, l, he⟩)
    rw [e, Job.echo_zero] at he
    rwa [h.decodes l he]
  · intro d
    refine ⟨i, -n, _, d, ?_⟩
    rw [Job.echo_neg_echo]
    exact ⟨h.mem.2.1, h.back⟩

lemma tubes (hw : w ≤ W) (n : ℤ) (hp : j.echo n p ∈ j.tubes w) :
    p ∈ v.band i w := /-impl-/ by
  obtain ⟨k, m, ht⟩ := (j.echo_tubes n).mp hp
  obtain ⟨rfl, e⟩ := h.isolated i k (-m) p (Or.inl h.mem.2)
    (Or.inl ((j.beam k).tube_mono hw ht))
  rw [e, Job.echo_zero] at ht
  exact ⟨h.mem.1, ht⟩

end At

lemma cap_mono (a : Hub) (hb : b ≤ w) : a.cap b ⊆ a.cap w := /-impl-/
  fun _ hx => ⟨hx.1, hx.2.1.trans hb, hx.2.2.trans hb⟩

namespace Play
variable (h : Play v)
include h

lemma half_lt : v.half < v.T := /-impl-/ by
  linarith only [h.twice_half_lt, h.half_pos]

lemma cut_gap (i : j.Id) (B : Branch) :
    |v.cutTime i B - j.tv i| = v.half := /-impl-/ by
  rw [cutTime, add_sub_cancel_left, abs_mul, B.abs_sgn, one_mul, abs_of_pos h.half_pos]

lemma cut_lt (i : j.Id) (B : Branch) : v.cutTime i B < (j.beam i).hi := /-impl-/
  h.lt_hi ((h.cut_gap i B).le.trans h.half_lt.le)

lemma fire_leg (hw : w ≤ W) (hx : x ∈ Labels (β).o w)
    (hc : beyond v i t B) (ht : t ≤ (β).hi) (ha : γ x t ∈ j.arena) :
    γ x t ∈ leg v i B w := /-impl-/ by
  have a := (β).fire_mem (G := j.G) hx ht
  obtain ⟨g, f⟩ := (h.beyond_iff (p := γ x t)).mp (by rw [Axis.fire_time]; exact hc)
  exact ⟨⟨(h.exterior_clock ((β).tube_mono hw a)).mpr ⟨ha, g⟩, a⟩, f⟩

lemma cut_leg (hw : w ≤ W) (B : Branch) (hx : x ∈ Labels (β).o w) :
    v.cutPt i B x ∈ leg v i B w := /-impl-/ by
  refine h.fire_leg hw hx (by cases B <;> exact le_rfl) (h.cut_lt i B).le ?_
  exact interior_subset (h.near_cut (labels_mono hw hx)
    ((h.cut_gap i B).le.trans (by linarith only [h.half_pos]))).2

lemma cut_at (B : Branch) (hx : x ∈ Labels (β).o W) :
    At v i (v.cutPt i B x) := /-impl-/ h.atBand le_rfl (h.cut_leg le_rfl B hx).1

lemma cut_dec (B : Branch) (hx : x ∈ Labels (β).o W) :
    (β).dec (v.cutPt i B x) = x := /-impl-/
  (h.cut_at B hx).decodes hx (by rw [cutPt, Axis.fire_time])

lemma cut_on (B : Branch) (hx : x ∈ Labels (β).o W) :
    On v i x (v.cutTime i B) := /-impl-/
  ⟨h, hx, (h.cut_lt i B).le, (h.cut_at B hx).mem.1.1⟩

lemma cut_ne (B : Branch) (hx : x ∈ Labels (β).o W) : v.cutTime i B ≠ x 0 := /-impl-/ by
  have e := (h.cut_at B hx).ne
  rwa [h.cut_dec B hx, cutPt, Axis.fire_time] at e

lemma fire_in (hw : w ≤ W) (hx : x ∈ Labels (β).o w) (ht : t ≤ v.cut i) :
    γ x t ∈ leg v i .incoming w := /-impl-/ by
  rw [← cut_in] at ht
  have k := h.cut_on .incoming (labels_mono hw hx)
  exact h.fire_leg hw hx ht (ht.trans k.end_le) ((h.beam i).stay x k.lab _ k.end_le k.arena t ht)

end Play

/-! ### Flight -/

/-- All of the incoming rig (in flight coordinates), at width `w`. -/
def strip (v : j.Venue) (i : j.Id) (w : ℝ) := v.rig univ i 0 w

lemma strip_rig {I : Set ℝ} {n : ℤ} : v.rig I i n w ⊆ strip v i w := /-impl-/
  fun _ hz => ⟨hz.1, hz.2.1, mem_univ _⟩

lemma rig_mono {I : Set ℝ} {n : ℤ} (hb : b ≤ w) : v.rig I i n b ⊆ v.rig I i n w := /-impl-/
  fun _ hz => ⟨hz.1, v.patch_mono i hb hz.2.1, hz.2.2⟩

variable {z : Pt}

namespace Play
variable (h : Play v)
include h

lemma fly_leg (hw : w ≤ W) (hz : z ∈ strip v i w) :
    v.fly i z ∈ leg v i .incoming w := /-impl-/
  h.fire_in hw (h.load_mem hw hz.2.1) hz.1

lemma map_strip (hw : w ≤ W) (hp : p ∈ leg v i .incoming w) :
    v.map i p ∈ strip v i w := /-impl-/
  ⟨by rw [map_time]; exact (h.atBand hw hp.1).early hp.2,
    h.map_patch hw (h.exterior_punct hw hp.1.2 hp.1.1), mem_univ _⟩

lemma rig_eq (hw : w ≤ W) (k : j.Id) :
    v.rigEvents k w = leg v k .incoming w := /-impl-/
  Subset.antisymm (image_subset_iff.mpr fun _ hz => h.fly_leg hw hz)
    (fun _ hp => ⟨_, h.map_strip hw hp,
      (h.fly_map (h.atBand hw hp.1).punct).self_of_nhds⟩)

end Play

structure Fly (v : j.Venue) (k : j.Id) (z : Pt) : Prop extends Play v where
  strip_w : z ∈ strip v k (32*j.w)

lemma Play.atStrip (h : Play v) (hw : w ≤ W) (hz : z ∈ strip v i w) : Fly v i z := /-impl-/
  ⟨h, rig_mono hw hz⟩

namespace Fly
variable (h : Fly v i z)
include h

lemma labelPatch : X.tail z ∈ v.patch i W := /-impl-/ h.strip_w.2.1

lemma edge : At v i (v.fly i z) := /-impl-/ h.atBand le_rfl (h.fly_leg le_rfl h.strip_w).1

lemma end_le : z 0 ≤ (β).hi := /-impl-/ (v.fly_time i z) ▸ h.edge.mem.2.1

lemma label : (β).dec (v.fly i z) = (v.sail i).load (X.tail z) := /-impl-/
  h.edge.decodes (h.load_mem le_rfl h.labelPatch) (by rw [fly_time]; rfl)

lemma ne : z 0 ≠ (v.sail i).limit (X.tail z) := /-impl-/ by
  have e := h.edge.ne
  rwa [h.label, fly_time] at e

lemma reg : CAt ⊤ (v.fly i) z := /-impl-/ h.fly_reg h.labelPatch h.end_le

lemma dec : (β).dec ∘ v.fly i =ᶠ[𝓝 z] ((v.sail i).load ∘ X.tail) := /-impl-/
  h.dec_fly h.labelPatch h.end_le h.ne

lemma strip_of (hw : w ≤ W) (hp : v.fly i z ∈ v.band i w) :
    z ∈ strip v i w := /-impl-/ by
  have e := h.map_strip hw ⟨hp, (h.fly_leg le_rfl h.strip_w).2⟩
  rwa [(h.map_fly h.labelPatch h.end_le h.ne).self_of_nhds] at e

end Fly

namespace Play
open StableAttractors.Extensions
open scoped Dominance
variable (h : Play v)
include h

lemma leg_dense (hw : w ∈ Ioc 0 W) :
    leg v i B w ⊆ closure (interior (leg v i B w)) := /-impl-/ by
  intro p hp
  have d := h.exterior_tube_dense h.deck hw hp.1
  have s : p ∈ interior {q | flank i q = B} :=
    mem_interior_iff_mem_nhds.mpr ((h.atBand hw.2 hp.1).flank_near.mono fun _ e => e.trans hp.2)
  rw [leg, interior_inter]
  rw [inter_comm]
  exact isOpen_interior.inter_closure ⟨s, d⟩

lemma leg_compact (hw : w ≤ W) (i : j.Id) :
    IsCompact (leg v i .outgoing w) := /-impl-/ by
  convert ((h.beam_of hw i).tube_compact (v.cutTime i .outgoing)).inter_right
    (isClosed_closure (s := v.exterior)) using 1
  ext p; constructor
  · exact fun hp => ⟨⟨hp.1.2, (h.atBand hw hp.1).late hp.2⟩, subset_closure hp.1.1⟩
  · rintro ⟨⟨ht, hg⟩, hc⟩
    have hp : p ∈ v.band i w :=
      ⟨h.exterior_closed h.deck ⟨hc, h.avoids i ((j.beam i).tube_mono hw ht)⟩, ht⟩
    exact ⟨hp, (h.beyond_iff.mp (show beyond v i (p 0) .outgoing from hg)).2⟩

/-! ### Estimates -/

open Wedge Gauge

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Uniform along-ray lemma for data on labels. -/
lemma follow {G : Gauge} {z : ℋ Pt} (hz : Ev (z ∈ strip v i W))
    {f : ℋ (Pt → E)}
    (hf : ∀ x : ℋ Pt, Ev (x ∈ Labels (β).o W) → G.Sym ⊤ f x 1 1) :
    G.Sym ⊤ (f ∘ (β).dec ∘ v.fly i) z 1 1 := /-impl-/ by
  have hy := hz.mono fun m => m.2.1
  have d := (Safe.of_compact (G := G) (h.patch_compact i le_rfl) hy).sym
    (f := (v.sail i).load) (fun _ => h.load_reg)
  have a := (hf _ (hy.mono fun m => h.load_mem le_rfl m)).comp d.drift.fits_one
  refine (Sym.comp (f := X.tail) (x := z) a (Drift.id.clm (X.tailL 3)).fits_one).congr ?_
  exact hz.mono fun m => (h.atStrip le_rfl m).dec.fun_comp f

-- begin internal

omit h in
private lemma static (f : X 3 → ℝ) : pd 0 (f ∘ X.tail) = 0 := by
  funext x
  by_cases d : DifferentiableAt ℝ (f ∘ X.tail) x
  · rw [← X.cons_tail x] at d ⊢
    have a := d.along_time
    simp only [Function.comp_apply, X.tail_cons] at a
    exact a.unique (hasDerivAt_const ..)
  simp [pd, fderiv_zero_of_not_differentiableAt d]

-- end internal

lemma along_tail_pd {z : Pt} (hz : z ∈ strip v i W) (f : ScalF) :
    pd 0 (f ∘ (β).dec ∘ v.fly i) =ᶠ[𝓝 z] 0 := /-impl-/
  (pd_congr_ev 0 ((h.atStrip le_rfl hz).dec.fun_comp f)).trans
    (.of_eq (static (f ∘ (v.sail i).load)))

lemma soundD : j.D.Sound := /-impl-/ h.deck.nest.sturdy.choose_spec.toSound

lemma weights {y : ℋ Pt} (hy : Ev (y ∈ v.band i W)) (m : ℝ) :
    ordinary.Dom (depth j.D.b 0 (y 0) ^ m) (j.ρ y ^ m) ∧
    ordinary.Dom (j.ρ y ^ m) (depth j.D.b 0 (y 0) ^ m) := /-impl-/ by
  obtain ⟨a, b⟩ := h.ρ_compare h.deck (hy.mono fun h => h.2)
  have hp : Ev (0 < depth j.D.b 0 (y 0)) := Ev.all (Real.exp_pos _)
  constructor <;> dominance only [a, b, hp, Ev.all ((j.ρ_bound h.soundD y).1)]

variable {G : Gauge} {I : Set ℝ} {n : ℋ ℤ} {f : ℋ (Pt → E)} {m u : ℝ}

/-- Unit costs in flight coordinates ↔ wedge costs in event coordinates,
at corresponding depth order `m`. Works on any lid and echo. -/
lemma rig_iff (hu : u ≤ W) :
    v.RigBd G I i n u m (f ∘ v.fly i) ↔
      ∀ y : ℋ Pt, Ev (y ∈ leg v i .incoming u ∧ j.now n (y 0) ∈ I) →
        G.Sym ⊤ f y (j.cost y) (j.ρ y ^ m) := /-impl-/ by
  constructor
  · intro hb y hy
    have hw := hy.mono fun m => band_mono hu m.1.1
    have q := hb (v.map i y) (hy.mono fun m => by
      have l := h.map_strip hu m.1
      exact ⟨l.1, l.2.1, by rw [map_time]; exact m.2⟩)
    have a := h.map_fits h.deck le_rfl (hw.mono fun g => g.2)
      (h.exterior_away h.deck (hw.mono fun g => g.1))
    simp only [depthSize, map_time] at q
    apply ((q.mono (h.weights hw m).1.of_ordinary).comp a.of_ordinary).congr
    evt [hw]
    filter_upwards [h.fly_map (h.atBand le_rfl hw).punct] with z g
    simp only [Function.comp_apply, g]
  · intro hb z hz
    have hy : Ev (v.fly i z ∈ leg v i .incoming u ∧ j.now n (v.fly i z 0) ∈ I) :=
      hz.mono fun m =>
        ⟨h.fly_leg hu (strip_rig m), by rw [fly_time]; exact m.2.2⟩
    have hw := hy.mono fun m => band_mono hu m.1.1
    have a := h.fly_fits h.deck (hz.mono fun m => by
      have hz := h.atStrip hu (strip_rig m)
      exact ⟨hz.labelPatch, hz.end_le⟩)
    have q := (hb _ hy).mono (h.weights hw m).2.of_ordinary
    simp only [fly_time] at q
    exact q.comp a.of_ordinary

end Play

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma silk_jet {G : Gauge} {f g : ℋ (Pt → E)} {p : ℋ Pt}
    {c : ℋ (Fin 4 → ℝ)} {s : ℋ ℝ}
    (hf : G.Sym ⊤ f p c s) (e : Ev (JEq p ⊤ g f)) : G.Sym ⊤ g p c s := /-impl-/ by
  exact ⟨fun _ hn => e.mono fun a => a.left.lower hn,
    fun w hw _ => (hf.bound w hw).congr (e.mono fun a => (a.jets w hw).symm)⟩

end
end Skein
end

public section
namespace Job
open Set Filter Topology Gauge Veil
open scoped Accelerate

variable {c : Source.Config} (j : Job c)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Automatic ordinary unit estimates on any lid, for a field either
echoing or vanishing early. We must be able to recenter the observation
point at an orbit of smoothness. -/
lemma sym_lid {s : Set Pt} (dense : s ⊆ closure (interior s))
    {f : Pt → E} (hf : COn ⊤ f s)
    (beat : (∀ x ∈ s, ∀ n, f (j.echo n x) = f x) ∨
            (∀ x ∈ s, x 0 ≤ 0 → f x = 0))
    {l : ℝ} {x : ℋ Pt} (hx : Ev (x ∈ s ∧ x 0 ∈ Iio l))
    {n : ℋ ℤ} {y : Pt} (hc : Cv (j.echo n x) y)
    (hg : ∀ k, CAt ⊤ f (j.echo k y)) :
    ordinary.Sym ⊤ f x 1 1 := /-impl-/ by
  have u : UCAt ⊤ f x := fun _ hk => hx.mono fun m => (hf _ m.1).lower hk
  have d := hx.mono fun m => dense m.1
  rcases beat with p | z
  · have hy := hg 0; rw [echo_zero] at hy
    have t := (CvJet.fixed hy hc).sym.translate (v := X.cons (n * j.root.L) 0)
    exact t.via_thick u d (Ev.all (Eventually.of_forall fun x m => p x m n))
  by_cases e : Ev (x 0 < 0)
  · refine Sym.zero.via_thick u d (e.mono fun h => ?_)
    exact ((continuous_apply 0).continuousAt.eventually (gt_mem_nhds h)).mono
      fun y hy m => (z y m hy.le).symm
  have bounded : Ev (x 0 ∈ Icc 0 l) :=
    (hx.and (Ev.not_iff.mpr e)).mono fun m => ⟨not_lt.mp m.2, (mem_Iio.mp m.1.2).le⟩
  obtain ⟨_, -, ht⟩ := exists_cv_mem isCompact_Icc bounded
  obtain ⟨k, c⟩ := Cyl.unslip_cv ht hc
  exact (CvJet.fixed (hg k) c).sym

end Job

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus
