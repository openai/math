module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoRaySymbol
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdLensTrackDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdLensDuctGood
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.KitSpacing
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTransmitDraft
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdStationBounds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Epoch.EpochBundle
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochLadder
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Duct.ThirdLensDuctUse
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Bounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundrySpecs -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdKitAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Spacing
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdKitChosen -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdKitSpacious
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTransmitDraftAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdTransmitPathAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeLevels

/-!
# Following actual rays by nominal tracks

Kit.4–5 encounter geometry.

After tuning, use the local duct estimates to match any point in
the duct to an occurrence on the nominal track (`Pilot.follow`).
We can match in both position and momentum direction to a small
power error, even during a bend: the fan of nominal rays captures
also the sweep *between* incoming and outgoing rays.

This file is already upstream of DuctGeoAPI (where in particular
work region estimates for the ducts are established). Then Chords
and ActualAPI will sharpen encounters to width accuracy.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Encounter

open scoped Accelerate FastAdditive

set_option autoImplicit false

@[expose] public section
noncomputable section

open StableAttractors.Extensions
open scoped Tactic.Generic VDom

open Ep Kit
open Set _root_.Filter

/-! ## Standing assumptions -/

class Background [Epoch] : Prop extends StationBounds where
  spacing : Spacing
  tau : 0 < design.τ
  prep : TxPrep
  choice (p : ℋ Port) : Ev (board.IsWire p) → TxChoiceOK p (poly p) (seed p)

theorem background : Usually Background := /-impl-/ by
  generic e =>
    have : StationBounds := demand% station_bounds
    exact ⟨demand% Kit.spacing, (demand% flatStation_roomy).wide.time, demand% txPrep,
      demand% tx_choice⟩

/-! ## Power residue -/

lemma cons (s t : ℋ ℝ) (v w : ℋ (X 3)) :
    Ev (‖X.cons s v - X.cons t w‖ = max ‖s-t‖ ‖v-w‖) := by
  evt []
  rw [← X.cons_sub, X.norm_cons]

lemma cons_close {s t : ℋ ℝ} {v w : ℋ (X 3)}
    (h : Close s t) (h' : Close v w) : Close (X.cons s v) (X.cons t w) := by
  vdom [h, h', cons s t v w]

lemma time_close {x y : ℋ (X 4)} (h : Close x y) : Close (x 0) (y 0) := by
  vdom [h]

/-! ## Nominal wire spans at all epochs -/

section

variable [Epoch]

attribute [local instance] Background.prep

section Background
variable [Background]

lemma atlas : ∃ C : ℝ, 0 < C ∧ Ev (Atlas C) :=
  Background.spacing.atlas_pos

lemma wf : Ev board.WF := by
  obtain ⟨_, _, h⟩ := atlas
  exact h.mono fun h => h.board

lemma station_reg : ∃ C : ℝ, Ev (Ray.Regular stationI C) :=
  StationBounds.wide_regular .inner

lemma wire_ok {p : ℋ Port} (i : ℋ ℤ) (hw : Ev (board.IsWire p)) :
    Ev ((wireAt p i).Ok stationI ∧
      (wireAt p i).cut 0 = gateTime + mark i ∧
      (wireAt p i).cut (wireAt p i).n = gateTime + mark (i + board.shift p)) := by
  obtain ⟨_, hr⟩ := station_reg
  have d : TxDraft p (wire p) := (TxPrep.restored hw (Background.choice _ hw)).draft
  evt [d.ok, d.start, d.stop, hr, TxPrep.periodic i] with ho hs ht hr hp
  exact ⟨ho.shift hr hp,
    (wire p).shift_cut _ _ |>.trans (by rw [hs]),
    (wire p).shift_cut (mark i) (wire p).n |>.trans (by rw [ht, mark_add]; abel)⟩

lemma wire_gap {p : ℋ Port} (i : ℋ ℤ) (hw : Ev (board.IsWire p)) :
    Ev (gateTime + mark i + Δ ≤ gateTime + mark (i + board.shift p)) := by
  evt [wire_ok i hw] with ho
  obtain ⟨ho, hs, ht⟩ := ho
  have h := ho.cut_lt ho.pos le_rfl
  rw [hs, ht, mark_add, add_lt_add_iff_left, lt_add_iff_pos_right] at h
  have h' : 0 < (board.shift p : ℝ) := pos_of_mul_pos_left h Δ_pos.le
  have hz : 1 ≤ board.shift p := Int.add_one_le_iff.mpr (by exact_mod_cast h')
  have hm : Δ ≤ mark (board.shift p) :=
    le_mul_of_one_le_left Δ_pos.le (by exact_mod_cast hz)
  rw [mark_add, ← add_assoc]
  exact add_le_add le_rfl hm

end Background

/-! ## Pilots -/

abbrev birth (i : ℤ) : ℝ := gateTime + mark i

/-- Assumptions already available for the tracking argument. -/
structure Pilot (p : ℋ Port) (i : ℋ ℤ) : Prop where
  out : Ev (board.HasOut p)
  good : DuctGood p i
  track : DuctTrack p i
  start : Ev ((duct p i).birth = birth i)

namespace Pilot
open scoped Dominance
variable {p : ℋ Port} {i : ℋ ℤ} (h : Pilot p i)
include h

lemma radius : ¬ K.Lo 0 (duct p i).radius := by
  dominance only [h.good.radius_bd, a_pos]

variable {x : ℋ (X 4)}

lemma clock (hx : Duct.Inside (duct p i) x) :
    Close (x 0) ((duct p i).time x) := by
  vdom [h.good.clear.clock hx]

lemma thin (hx : Duct.Inside (duct p i) x) :
    ¬ K.Lo 0 ((duct p i).labels x) := by
  unfold Duct.labels
  dominance only [hx.here.labels, h.radius]

lemma span (hx : Duct.Inside (duct p i) x) :
    (¬ K.Lo 0 (max (birth i - x 0) 0)) ∧
    (¬ K.Lo 0 (max (x 0 - (duct p i).stop) 0)) := by
  have ht := hx.here.time
  change K.g.Dom ((duct p i).over ((duct p i).time x)) _ at ht
  unfold Duct.over at ht
  constructor <;> vdom [ht, h.radius, h.clock hx, h.start]

lemma before (hx : Duct.Inside (duct p i) x) :
    ¬ K.Lo 0 (max (x 0 - (duct p i).stop) 0) :=
  (h.span hx).2

end Pilot

/-! ## Following -/

/-- Actual ray direction in the installed duct. -/
def dir [Cur] (p : Port) (i : ℤ) (x : X 4) : X 3 :=
  (Ray.dir ((duct p i).pose x)).2

/-- An actual track point with a witness on a nominal cast. -/
structure Follow (p : ℋ Port) (i : ℋ ℤ) (x : ℋ (X 4)) (c : ℋ Cast) (t : ℋ ℝ) : Prop where
  track : Ev (OnTrack p i c t)
  point : Close x (c.pt t)
  angle : Close (dir p i x) (c.dir t)

variable {p : ℋ Port} {i : ℋ ℤ} {x : ℋ (X 4)} {c : ℋ Cast} {t : ℋ ℝ}

lemma Follow.here [Background] (hf : Follow p i x c t) : Cast.Here c t :=
  Background.spacing.track_here hf.track

lemma of_close_pose
    (ht : Ev (OnTrack p i c t))
    (hxt : Close (x 0) t)
    (h : Close (Ray.dir ((duct p i).pose x)) (Ray.dir (c.pose t))) :
    Follow p i x c t := by
  refine ⟨ht, ?_, ?_⟩
  · have h' : Close (X.tail x) (c.pose t).1 := by
      change Close (Ray.dir ((duct p i).pose x)).1 (Ray.dir (c.pose t)).1
      vdom [h]
    change Close x (X.cons t (c.pose t).1)
    simpa only [X.cons_tail] using cons_close hxt h'
  · unfold dir Cast.dir
    vdom [h]

lemma of_stem_trace {q : ℋ Port} {j : ℋ ℤ}
    (ht : Ev (OnTrack p i (.stem q j) (x 0)))
    (h : StemTrace p i x q j) : Follow p i x (.stem q j) (x 0) := by
  unfold StemTrace at h
  exact of_close_pose ht (by vdom) (by vdom! [h])

lemma stem_has [Background]
    (hc : Ev (Cast.stem p i).Ok)
    (hl : ¬ K.Lo 0 (max (birth i - t) 0))
    (hr : ¬ K.Lo 0 (max (t - (Cast.stem p i).stop 50) 0)) :
    Ev ((Cast.stem p i).Has t) := by
  obtain ⟨C, hC, ha⟩ := atlas
  have hl' : Ev (birth i - design.τ / 3 ≤ t) := by
    vdom [hl, Background.tau]
  have hr' : Ev (t ≤ (Cast.stem p i).stop 50 + C⁻¹) := by
    vdom [hr, inv_pos.mpr hC]
  evt [ha, hc, hl', hr'] with ha hc hl hr
  exact ((ha.flight hc).exit (levN 50)).has t hr fun _ => hl

lemma Pilot.cast (h : Pilot p i) : Ev (Cast.stem p i).Ok :=
  h.out.mono fun h => Or.inr h

lemma dst_cast [Background] (hw : Ev (board.IsWire p)) (j : ℋ ℤ) :
    Ev (Cast.stem (board.dst p) j).Ok :=
  (wf.and hw).mono fun hh => Or.inl (hh.1.target _ hh.2)

lemma stop_after [Background] (hc : Ev c.Ok) :
    ∃ r : ℝ, 0 < r ∧ Ev (c.u + r ≤ c.stop 50) := by
  obtain ⟨_, hC, ha⟩ := atlas
  exact ⟨_, inv_pos.mpr hC, (ha.and hc).mono fun hh => ((hh.1.flight hh.2).exit (levN 50)).start⟩

namespace Pilot
variable (h : Pilot p i)
include h

lemma fixed (hw : Ev (¬ board.IsWire p)) : Ev (birth (i + board.shift p) = birth i) := by
  evt [h.out, hw] with ho hn
  unfold Board.shift
  split
  · rename_i he; exact (hn ⟨ho, by rw [Board.dst, Board.shift, he]⟩).elim
  · rw [add_zero]

variable [Background]

lemma early (hx : Duct.Inside (duct p i) x) (ht : Close (x 0) (birth i)) :
    Follow p i x (.stem p i) (x 0) := by
  obtain ⟨_, hc, hs⟩ := stop_after h.cast
  change Ev (birth i + _ ≤ _) at hs
  have hh := stem_has h.cast (h.span hx).1 (by vdom! [hs, ht, hc])
  exact of_stem_trace ((h.out.and hh).mono fun hh => .launch hh.1 hh.2)
    (h.track.launch hx (by vdom! [ht, h.start]))

/-- There is a final stem, followed from time `birth j` on, `j = i + board.shift p`.
For non-wires `j = i`, so this covers the whole track. -/
lemma final_stem :
    ∃ c : ℋ Cast, Ev c.Ok ∧ Ev (c.u = birth (i + board.shift p)) ∧ Ev ((duct p i).stop = c.stop 50) ∧
      ∀ y : ℋ (X 4), Duct.Inside (duct p i) y → (¬ K.Lo 0 (max (birth (i + board.shift p) - y 0) 0)) →
        Follow p i y c (y 0) := by
  by_cases hw : Ev (board.IsWire p)
  · have hc := dst_cast hw (i + board.shift p)
    refine ⟨_, hc, .all rfl, h.track.stop_wire hw, fun y hy ht => ?_⟩
    have hh := stem_has hc ht (by vdom! [h.before hy, h.track.stop_wire hw])
    exact of_stem_trace ((hw.and hh).mono fun h => .arrive h.1 h.2) (h.track.tail hy hw ht)
  · have hw := Ev.not_iff.mpr hw
    refine ⟨_, h.cast, (h.fixed hw).mono Eq.symm, h.track.stop_free hw, fun y hy _ => ?_⟩
    have hh := stem_has h.cast (h.span hy).1 (by vdom! [h.before hy, h.track.stop_free hw])
    exact of_stem_trace ((h.out.and hh).mono fun h => .launch h.1 h.2) (h.track.free hy hw)

variable (hx : Duct.Inside (duct p i) x)
include hx

omit h hx in
lemma fan_dir {l : ℋ Lens} (hl : Ev l.Ok) (θ : ℋ ℝ) :
    Ev (Ray.dir ((Cast.fan l θ).pose t) = Ray.dir (l.leg.pose stationI t θ)) := by
  obtain ⟨_, _, ha⟩ := atlas
  obtain ⟨_, hr⟩ := station_reg
  evt [ha, hr, hl] with ha hr hl
  have h := (ha.lens hl).leg
  exact (hr.flows l.t t (h.live.sweep_ne θ)).dflow_dir

lemma bend (hl : Ev (birth i < x 0)) (hr : Ev (x 0 < birth (i + board.shift p))) :
    ∃ c t, Follow p i x c t := by
  have hw : Ev (board.IsWire p) := by
    by_contra hw
    vdom [hl, hr, h.fixed (Ev.not_iff.mpr hw)]
  have cov : Ev (∃ k < (wireAt p i).n,
      x 0 ∈ Icc ((wireAt p i).leg k).start ((wireAt p i).leg k).stop) := by
    evt [wire_ok i hw, hl, hr] with ho hl hr
    exact ho.1.covers (by rw [ho.2.1, ho.2.2]; exact ⟨hl.le, hr.le⟩)
  obtain ⟨k, hk⟩ := Ev.exists_iff.mp cov
  let l : ℋ Lens := ⟨p, k, i⟩
  have hl : Ev l.Ok := (hw.and hk).mono fun hh => ⟨hh.1, hh.2.1⟩
  have ht : LegTrace p i x l.leg :=
    h.track.wire hx hw (hk.mono fun h => h.1) (hk.mono fun h => h.2)
  obtain ⟨t, θ, hs, ht, hp⟩ := ht
  exact ⟨.fan l θ, t, of_close_pose
    ((hl.and hs).mono fun hh => .bend hh.1 rfl rfl hh.2)
    (by vdom! [ht]) (by vdom! [hp, fan_dir (t := t) hl θ])⟩

/-- Throughout the duct there is a close nominal track and the ray direction
is close to the corresponding direction. -/
theorem follow : ∃ c t, Follow p i x c t := by
  by_cases hl : Ev (birth i < x 0)
  · by_cases hr : Ev (x 0 < birth (i + board.shift p))
    · exact h.bend hx hl hr
    obtain ⟨_, -, -, -, hc⟩ := h.final_stem
    exact ⟨_, _, hc x hx (by vdom [hr])⟩
  · exact ⟨_, _, h.early hx (by vdom [hl, (h.span hx).1])⟩

end Pilot

lemma cast_pt [Background] (hc : Ev c.Ok) {s : ℋ ℝ} (h : Close t s) :
    Close (c.pt t) (c.pt s) :=
  (Background.spacing.cast_close hc h).1

end

/-! ## Actual tangent in the duct -/

/-- Cylinder-time velocity. -/
def vector (g : Mat 4) (p : X 3) : X 4 := X.cons 1 (Ray.speed g 0 p)

lemma vector_dir {G : X 4 → Mat 4} {t : ℝ} {z : Ray.Phase 3}
    (hg : Ray.Good G 0 t z) :
    vector (G (Ray.event t z)) (Ray.dir z).2 =
      (Ray.velocity G 0 t z 0)⁻¹ • Ray.velocity G 0 t z := by
  have hp : 0 < (Ray.freq z)⁻¹ := inv_pos.mpr (len_pos.mpr hg.snd_ne)
  rw [← hg.tick_eq, ← hg.base]
  unfold Ray.event vector
  congr 1
  have he := (hg.to_dil hp).rhs_fst
  rw [Ray.rhs_dil G hp] at he
  exact he.symm

lemma duct_pd {d : Duct} {g : X 4 → Mat 4} {q : X 4} (h : d.Works g q) :
    pd 0 d.emb q =
      d.speed q • vector (g (d.emb q)) (Ray.dir (d.pose (d.emb q))).2 := by
  have hg : Ray.Good g 0 (d.cyl q) (d.pose (d.emb q)) := by rw [h.pose]; exact h.flows.good
  have he : Ray.event (d.cyl q) (d.pose (d.emb q)) = d.emb q := X.cons_tail _
  have hk : d.k g (d.emb q) = Ray.velocity g 0 (d.cyl q) (d.pose (d.emb q)) := by
    unfold Duct.k
    rw [h.cov]
    unfold Ray.velocity Ray.vel Ray.momentum
    rw [he]
  have hv := vector_dir hg
  rw [← hk, he] at hv
  rw [hv, smul_smul, ← div_eq_mul_inv]
  conv_rhs => arg 2; rw [h.tangent]
  rw [smul_smul, div_mul_div_cancel₀ h.future.ne', div_self h.speed.ne', one_smul]

variable [Epoch] {p : ℋ Port} {i : ℋ ℤ} {x : ℋ (X 4)}
local notation "D" => duct p i
local notation "G" => ER.tensor g0

lemma Pilot.dir_unit (h : Pilot p i) (hx : Duct.Inside D x) :
    Ev (len (dir p i x) = 1) := by
  evt [(h.good.clear.sound hx.here).works, hx.eq] with hw he
  rw [← he, dir, hw.pose]
  exact hw.flows.freq_dflow

lemma Pilot.deriv (h : Pilot p i) {s : ℋ ℝ} {l : ℋ (X 3)}
    (hs : Duct.Here D (X.cons s l)) :
    Ev (HasDerivAt (fun t => (D).emb (X.cons t l)) ((D).speed (X.cons s l) •
      vector (G ((D).emb (X.cons s l))) (dir p i ((D).emb (X.cons s l)))) s) := by
  have hh := h.good.clear.sound hs
  evt [hh.works, hh.emb 1 le_top] with hw hd
  rw [dir, ← duct_pd hw]
  exact (hd.differentiableAt (by decide)).along_time

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Encounter
