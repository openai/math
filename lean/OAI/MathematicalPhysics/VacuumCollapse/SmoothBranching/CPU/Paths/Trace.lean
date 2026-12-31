module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Film
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.EngineAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.GeoBeamAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo.TravelAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.Average
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.LocalTools
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Local

/-!
# Trace selection across a grid

Long-wave packet pairing on the positive branch. We use a sketch of
the actual wave kernel, propagated through a grid. A pairing that is
not negligible implies a viable trace: an interpolated walk with
packet endpoints. We also get the geometry conclusions on the path
(ray relation, no frequency exponent increase).

This is stable under insertion of masks (one on each step), in the
sense that a single trace passes through all the masks.

* `Shot` data, `Rolling` validity and existence assertions on a Shot.
* `Viable` traces, and their frequency geometry.
* `geometry` from the pairing.
* Partition theorem: if viable traces are partitioned by mask families
  with plateaus, the pairing is a sum of the masked pairings modulo
  negligible.

Manuscript: Ch2–5, Ci6.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Paths

set_option autoImplicit false
@[expose] public section
noncomputable section

open scoped FilterAll Ultra.Grow Ultra.LocalTactic Ultra.LocalTools
open Param Ultra Set Ch Bichar

local notation "ly" => Budget.level YY

/-- Data of a tested pair. Parameters ordered from source to target. -/
structure Shot where
  l : ℝ
  r : ℝ
  F : Sym
  G : Grid
  b : Beam
  b' : Beam
  u : ℝ
  u' : ℝ
  σ : ℝ
  σ' : ℝ
  Y : CFld
  X : CFld

def Shot.read (D : Shot) (M : Masks) : ℂ :=
  pair D.X (D.F.act M D.G D.Y)

abbrev Shot.C [Gait] [UIdx] (D : Shot) : Studio :=
  stage D.l D.r

/-- A trace. Its grid is the actual one for the walk, with final
endpoint times chosen by the pairing analysis. -/
structure Trace where
  g : Grid
  w : Walk
  f : Track

variable [Scale] [Clock] [Drum] [Gait]

namespace Trace

abbrev s (T : Trace) := T.g.start
abbrev t (T : Trace) := T.g.stop

/-- Transmission factor at one step. -/
def test [UIdx] (T : Trace) (M : Masks) (i : ℕ) : ℝ :=
  M i (T.g.time i) (T.g.time (i+1)) (T.w.arrival g₀ T.g i).1 (T.w i).2

def passes [UIdx] (T : Trace) (M : Masks) : Prop :=
  ∀ i ∈ T.g.steps, T.test M i ≠ 0

def plateau [UIdx] (T : Trace) (M : Masks) : Prop :=
  ∀ i ∈ T.g.steps, T.test M i = 1

end Trace

/-- Packet/track match at one end. In particular the frequency
exponent is in positive sketch band (above zero). -/
structure Match (B : Hy Beam) (σ u : Hy ℝ) (f : Hy Track) (s : Hy ℝ) : Prop where
  std : Std YY u
  pos : Ev (0 < u)
  high : B.freq ≐[sub] hh ^ (-u)
  ne : Ev (B.k ≠ 0)
  spatial : Freq (sp B.k) u
  same : f.freq s ≐[ly] B.freq
  diff : B.diff (f.beam g₀ s) B.freq ≲[sub] hh ^ matchRate σ u
  tiny : hh ^ matchRate σ u ≺[sub] 1

structure Viable (D : Hy Shot) (T : Hy Trace) : Prop where
  grid : Ev (T.g = D.G.ends T.s T.t)
  good : Grid.Good T.g D.C
  alive : Alive T.s
  walk : Ev (WalkOK g₀ D.F 1 true T.g T.w)
  interp : Interpolates g₀ T.g T.w T.f
  src : Match D.b D.σ D.u T.f T.s
  tgt : Match D.b' D.σ' D.u' T.f T.t

structure Rolling (D : Hy Shot) : Prop where
  engine : Engine D.C g₀ D.F
  sharp : Sharp D.C g₀ D.F (1 + 1 / Splan)
  src : Focused D.σ D.u D.b D.Y
  tgt : Focused D.σ' D.u' D.b' D.X
  grid : Grid.Welcomes D.G D.C D.X D.Y
  viable {M : Hy Masks} :
    Allows D.C M D.G → 1 ≲[powb] ‖D.read M‖ →
      ∃ T : Hy Trace, Viable D T ∧ Ev (T.passes M)

/-! ### Interpolating beam matches -/

omit [Clock] [Drum] [Gait] [Scale] in
theorem same_norm_of_small {B : Budget} {E : Type} [SeminormedAddCommGroup E]
    {k q : Hy E} (h : ‖k - q‖ ≺[B] ‖q‖) :
    ‖k‖ ≐[B] ‖q‖ := by
  have e : Ev (‖k‖ ≤ ‖q‖ + ‖k - q‖ ∧ ‖q‖ ≤ ‖k‖ + ‖k - q‖) :=
    .of_forall (by intro; constructor <;> linarith only [abs_le.mp (abs_norm_sub_norm_le k q)])
  ugrow [e, h]

omit [Clock] [Drum] [Gait] [Scale] in
theorem same_of_phase {p q : Hy Phase} (pos : Ev (0 < ‖q.2‖))
    (h : phaseErr ‖q.2‖ p q ≺[ly] 1) :
    ‖p.2‖ ≐[ly] ‖q.2‖ := by
  apply same_norm_of_small
  unfold phaseErr at h
  ugrow [h, pos]

omit [Clock] [Drum] [Gait] in
private theorem tiny_match {B : Hy Beam} {Y : Hy CFld} {σ u : Hy ℝ} (ok : Scale.Ok)
    (foc : Focused σ u B Y) (lo : Ev (b / 10 ≤ u)) :
    hh ^ matchRate σ u ≺[sub] 1 := by
  refine ok.strict_rpow (foc.std.map₂ foc.freq.std matchRate) ?_
  filter_upwards [foc.pos, foc.lt, lo] with i pos lt lo
  have h : σ < u := lt.elim (fun h => h.trans_le lo) id
  exact lt_min (lt_min pos (sub_pos.mpr h)) (mul_pos (by norm_num) (pos.trans h))

omit [Gait] [Clock] [Drum] [Scale] in
theorem diff_trans {a b c : Hy Beam} {B : Budget} {K R : Hy ℝ}
    (pos : Ev (0 < K)) (h : a.diff b K ≲[B] R) (g : b.diff c K ≲[B] R) :
    a.diff c K ≲[B] R := by
  unfold Beam.diff at *
  have hx : Ev (‖a.x - c.x‖ ≤ ‖a.x - b.x‖ + ‖b.x - c.x‖) :=
    .of_forall (norm_sub_le_norm_sub_add_norm_sub ..)
  have hk : Ev (‖a.k - c.k‖ ≤ ‖a.k - b.k‖ + ‖b.k - c.k‖) :=
    .of_forall (norm_sub_le_norm_sub_add_norm_sub ..)
  ugrow [pos, h, g, hx, hk]

omit [Gait] [Clock] [Drum] in
theorem onRay_diff_same_time {o s : Hy ℝ} {g : Hy Met} {p q : Hy Phase}
    (m : Medium o g) (hs : NearTime o s)
    (pn : Ev (p.2 ≠ 0)) (qn : Ev (q.2 ≠ 0)) :
    (onRay g s p).diff (onRay g s q) ‖q.2‖ ≲[ly] phaseErr ‖q.2‖ p q := by
  have h := m.lip_cov hs hs qn pn
  simp only [onRay, Beam.diff, ← tx_sub, norm_tx, sub_self, abs_zero, zero_add,
    norm_zero, max_eq_right (norm_nonneg _), phaseErr, norm_sub_rev] at h ⊢
  ugrow [h]

omit [Clock] [Drum] in
theorem interp_range {g : Hy Met} {G : Hy Grid} {w : Hy Walk} {f : Hy Track}
    (it : Interpolates g G w f) {s : Hy ℝ} (hs : Ev (s ∈ Icc G.start G.stop))
    (l r : Hy ℝ) :
    ∃ u : Hy ℝ, Studio.Range (stage l r) (f.freq s) u := by
  obtain ⟨u, h, lo⟩ := it.band hs
  exact ⟨u, h, it.travels.follows.pos hs, lo.left, lo.right⟩

private theorem interp_match {l r : Hy ℝ} {G : Hy Grid} {w : Hy Walk}
    {f : Hy Track} (it : Interpolates g₀ G w f)
    (v : Studio.Valid (stage l r)) (g : Grid.Good G (stage l r)) (m : Medium l g₀)
    {σ u s : Hy ℝ} {B : Hy Beam} {Y : Hy CFld} (foc : Focused σ u B Y)
    (hs : Ev (s ∈ Icc G.start G.stop))
    {p : Hy Phase} (h : EndMatch (stage l r) g₀ σ u B s p)
    (gap : phaseErr (f.freq s) p (f s) ≲[sub] f.freq s ^ (-0.45 : ℝ)) :
    Match B σ u f s := by
  have near := v.near_of (s := s) <| filter_all _ =>
    ⟨(¡g.fits).lo_le.trans (¡hs).1, (¡hs).2.trans (¡g.fits).le_hi⟩
  have high : B.freq ≐[sub] hh ^ (-u) := foc.freq.same_norm v.ok h.range.epos
  have pos : Ev (0 < B.freq) := by unfold Beam.freq at *; ugrow [high, v.ok.pos]
  have tiny := tiny_match v.ok foc h.range.lo
  obtain ⟨_, R⟩ := interp_range it hs l r
  have pn := h.range.pos.mono norm_pos_iff.mp
  have qn := (it.travels.follows.ok hs).mono fun h => h.1
  have pq : ‖p.2‖ ≐[ly] f.freq s := by
    refine same_of_phase R.pos ?_
    change phaseErr (f.freq s) p (f s) ≺[ly] 1
    ugrow [gap, R.huge v.ok, R.pos, level_le_sub]
  have pB : ‖cov g₀ s p‖ ≐[ly] B.freq := by
    apply same_norm_of_small
    have d := h.diff
    simp only [Beam.diff, onRay, Beam.freq, norm_sub_rev] at d pos ⊢
    ugrow [pos, tiny, d, level_le_sub]
  have same : f.freq s ≐[ly] B.freq := by ugrow [pq, pB, m.norm_cov near pn]
  refine ⟨h.range.std, h.range.epos, high, pos.mono norm_pos_iff.mp, h.spatial, same,
    diff_trans pos h.diff ?_, tiny⟩
  have c := v.ok.rpow_le (.of_forall (show matchRate σ u ≤ 0.45 * u from min_le_right ..))
  have d : (onRay g₀ s p).diff (onRay g₀ s (f s)) (f.freq s) ≲[ly] phaseErr (f.freq s) p (f s) :=
    onRay_diff_same_time m near pn qn
  unfold Track.beam
  unfold Beam.diff at *
  ugrow [d, pos, R.pos, same, high, gap, c, v.ok.pos, level_le_sub]

omit [Clock] [Drum] [Gait] in
private theorem match_time {C : Hy Studio} {g : Hy Met} {B : Hy Beam} {p : Hy Phase}
    {σ u s t : Hy ℝ} (h : EndMatch C g σ u B s p) (e : Ev (t = s)) :
    EndMatch C g σ u B t p :=
  ⟨h.range, h.spatial, .trans (.of_ev_eq (e.mono (fun h => by rw [h]))) h.diff⟩

omit [Clock] [Drum] [Gait] in
theorem interp_last {C : Hy Studio} {g : Hy Met} {G : Hy Grid} {w : Hy Walk} {f : Hy Track}
    (it : Interpolates g G w f) (good : Grid.Good G C) :
    phaseErr (f.freq G.stop) (w.last g G) (f G.stop) ≲[sub] f.freq G.stop ^ (-0.45 : ℝ) := by
  uswap it.last (good.fits.mono Grid.Fits.last_mem)
  filter_upwards [good.lt] with i e
  rw [Nat.sub_add_cancel (by omega)]
  rfl

theorem rolling [Master] [Graphite] [SketchAPI] [EngineTheory] [ClockOK]
    {n : Hy Fld} {r1 r2 : Hy ℝ} {D : Hy Shot}
    (sk : Sketch n D.l D.r r1 r2 D.F) (src : Focused D.σ D.u D.b D.Y)
    (tgt : Focused D.σ' D.u' D.b' D.X) (grid : Grid.Welcomes D.G D.C D.X D.Y) :
    Rolling D := by
  refine ⟨sk.engine, sk.sharp, src, tgt, grid, ?_⟩
  intro M mask nn
  obtain ⟨s, t, _, _, w, -, -, good, pass, mt, ms⟩ := sk.engine.trace_act tgt src grid mask nn
  have walk := pass.mono PointPass.walk
  obtain ⟨f, it⟩ := sk.interpolates good walk
  have es : Ev ((D.G.ends s t).start = s) := .of_forall (Grid.ends_start ..)
  have et : Ev ((D.G.ends s t).stop = t) := good.lt.mono (Grid.ends_stop D.G _ _)
  refine ⟨⟨D.G.ends s t, w, f⟩, ⟨?_, good, ?_, walk.mono Spun.one, it, ?_, ?_⟩,
    walk.mono fun h i hi => (h.gate i hi).mask⟩
  · filter_upwards [es, et] with i es et
    dsimp only [Trace.s, Trace.t]
    rw [es, et]
  · exact sk.showing.alive (Halo.of_mem (good.fits.mono fun h =>
      h.time_mem le_rfl h.1.le))
  · exact interp_match it sk.engine.valid good sk.engine.medium src it.travels.left
      (match_time ms es) (it.first (good.fits.mono Grid.Fits.lo_mem))
  · exact interp_match it sk.engine.valid good sk.engine.medium tgt it.travels.right
      (match_time mt et) (interp_last it good)

/-! ### Frequency geometry -/

namespace Match
omit [Gait]
variable {B : Hy Beam} {σ u : Hy ℝ} {f : Hy Track} {s : Hy ℝ} (h : Match B σ u f s)
include h

theorem rate : f.freq s ≐[sub] hh ^ (-u) := by
  ugrow [h.same, h.high, level_le_sub]

theorem onBeam : OnBeam (matchRate σ u) B (f.beam g₀ s) := by
  refine ⟨h.ne, .trans (.of_le (.of_forall (Beam.gap_nonneg ..))
    (h.ne.mono (B.gap_le_diff _))) ?_⟩
  ugrow [h.diff]

theorem small : B.gap (f.beam g₀ s) ≺[ly] 1 := by
  ugrow [h.onBeam.2, h.tiny, level_le_sub]

theorem time : s - B.time ≺[ly] 1 := by
  have t := time_bound_gap (B := ly) B (f.beam g₀ s)
  change B.time - s ≲[ly] _ at t
  suffices -(B.time - s) ≺[ly] 1 by simpa only [neg_sub]
  ugrow [h.small, t]

end Match

variable {D : Hy Shot} {T : Hy Trace}

namespace Viable
variable (h : Viable D T) {v : Hy ℝ}
include h

theorem ok : Scale.Ok := h.alive.ok
theorem travels : Travels g₀ T.s T.t T.f := h.interp.travels

theorem range (hv : Ev (v ∈ Icc T.s T.t)) :
    ∃ e : Hy ℝ, Studio.Range D.C (T.f.freq v) e :=
  interp_range h.interp hv D.l D.r

theorem steps : Ev (T.g.steps = D.G.steps) :=
  h.grid.mono fun e => (congrArg Grid.steps e).trans rfl

theorem alive_at [ClockOK] (hv : Ev (v ∈ Icc T.s T.t)) : Alive v :=
  NearTime.alive (h.travels.dur h.travels.left hv) h.alive

variable [Built] [Geo.TravelAPI]

theorem discount : Geo.Discount T.s T.t T.f := Geo.TravelAPI.discount h.alive h.travels

theorem mono : Ev (D.u' ≤ D.u) := by
  have slow := h.discount.slow.mono h.ok.huge.poly_log_le
  have e := (h.ok.rpow_le_rpow (h.tgt.std.map (-·)) (h.src.std.map (-·))).mp
    (h.tgt.rate.2.trans (slow.trans h.src.rate.1))
  exact e.mono neg_le_neg_iff.mp

variable [ClockOK]

theorem floor (hv : Ev (v ∈ Icc T.s T.t)) : hh ^ (-D.u') ≲[sub] T.f.freq v :=
  h.tgt.rate.2.trans ((Geo.TravelAPI.discount (h.alive_at hv)
    (h.travels.mono hv.left hv.right h.travels.right.right)).slow.mono h.ok.huge.poly_log_le)

theorem kick (hv : Ev (v ∈ Icc T.s T.t)) :
    T.f.freq v ^ (-0.45 : ℝ) ≲[sub] hh ^ (0.45 * D.u') := by
  ugrow [h.floor hv, h.ok.pos, h.travels.follows.pos hv]

theorem fast : FastBeat g₀ (0.45 * D.u') T.s T.t T.f :=
  fun _ _ hv hw d => (h.interp.err hv hw d).trans (h.kick hv)

theorem rayRel {a : Hy ℝ} (ha : Ev (a ≤ matchRate D.σ D.u))
    (ha' : Ev (a ≤ matchRate D.σ' D.u')) :
    RayRel a D.b D.b' :=
  ⟨_, _, _, h.travels, h.fast.of_le h.ok (ha'.mono fun e => e.trans (min_le_right ..)),
    h.src.onBeam.of_le h.ok ha, h.tgt.onBeam.of_le h.ok ha'⟩

end Viable

/-- Geometry consequence for a packet pairing (positive branch). -/
theorem geometry [Master] [Graphite] [SketchAPI] [EngineTheory] [ClockOK]
    [Built] [Geo.TravelAPI]
    {n : Hy Fld} {l r r1 r2 : Hy ℝ} {F : Hy Ch.Sym}
    (sk : Sketch n l r r1 r2 F)
    {σ σ' u u' : Hy ℝ} {b b' : Hy Beam} {Y X : Hy CFld}
    (src : Focused σ u b Y) (tgt : Focused σ' u' b' X)
    {G : Hy Grid} (grid : Grid.Welcomes G (stage l r) X Y)
    {M : Hy Masks} (mask : Allows (stage l r) M G)
    (nn : 1 ≲[powb] ‖pair X (F.act M G Y)‖) :
    Freq (sp b.k) u ∧ Freq (sp b'.k) u' ∧ Ev (u' ≤ u) ∧
      ∀ {a : Hy ℝ}, Ev (a ≤ matchRate σ u) → Ev (a ≤ matchRate σ' u') → RayRel a b b' := by
  have roll := rolling (D := ⟨l, r, F, G, b, b', u, u', σ, σ', Y, X⟩) sk src tgt grid
  obtain ⟨_, v, -⟩ := roll.viable mask nn
  exact ⟨v.src.spatial, v.tgt.spatial, v.mono, v.rayRel⟩

/-! ### Partition by plateaus -/

section
omit [Scale] [Clock] [Drum] [Gait]

private theorem locGood : Local₂ YY Grid.Good := by
  local_fields
  show_local

private theorem locInterp :
    Local YY (fun x : Hy (ℝ × Met × Grid × Walk × Track) =>
      letI : Scale := ⟨x.1⟩
      Interpolates x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
  local_fields
  show_local

end

omit [Scale] [Gait] in
private theorem locMatch :
    Local YY (fun x : Hy (ℝ × Beam × ℝ × ℝ × Track × ℝ) =>
      letI : Scale := ⟨x.1⟩
      Match x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) := by
  local_fields
  show_local

omit [Scale] in
@[local_rule] theorem locViable :
    Local YY (fun x : Hy (ℝ × Shot × Trace) =>
      letI : Scale := ⟨x.1⟩
      Viable x.2.1 x.2.2) := by
  local_fields
  show_local [locGood, locInterp, locMatch]

namespace Trace

omit [Gait] [Scale]
variable [UIdx] (T : Trace) (M N : Masks)

theorem passes_one : T.passes 1 := fun _ _ => one_ne_zero

theorem passes_mul : T.passes (M * N) ↔ T.passes M ∧ T.passes N := by
  simp only [passes, test, Pi.mul_apply, mul_ne_zero_iff, forall_and]

/-- The telescope difference term asks for M to pass, but with failure
of plateau of N at the specified site. -/
theorem halfDiff {i : ℕ} (hi : i ∈ T.g.steps)
    (h : T.passes (M.halfDiff (M * N) i)) :
    T.passes M ∧ T.test N i ≠ 1 := by
  unfold passes test at *
  have a := h i hi
  simp only [Masks.halfDiff, Masks.put_eq, Pi.smul_apply, smul_eq_mul, mul_ne_zero_iff,
    Pi.sub_apply, Pi.mul_apply, sub_ne_zero] at a
  refine ⟨?_, fun e => a.2 <| by rw [e, mul_one]⟩
  intro j hj
  obtain rfl|ne := eq_or_ne j i
  · exact fun e => a.2 (by rw [e, zero_mul])
  have b := h j hj
  rw [Masks.halfDiff, Masks.put_ne _ _ _ ne, Masks.splice] at b
  split at b
  · exact b
  · exact left_ne_zero_of_mul b

end Trace

variable {α : Type}

private def defect (D : Shot) (s : Finset α) (N : α → Masks) (M : Masks) : ℂ :=
  D.read M - ∑ i ∈ s, D.read (M * N i)

section
omit [Scale] [Clock] [Drum] [Gait]

theorem Shot.site (D : Shot) : BySite D.G.steps D.read := D.F.pair_site D.G D.X D.Y

private theorem put_mul (M N : Masks) (i : ℕ) (m : Band) :
    M.put i m * N = (M * N).put i (m * N i) := by
  funext j
  by_cases h : j = i
  · subst j
    rw [Pi.mul_apply, Masks.put_eq, Masks.put_eq]
  · rw [Masks.put_ne _ _ _ h, Pi.mul_apply, Masks.put_ne _ _ _ h]
    rfl

private theorem site_defect (D : Shot) (s : Finset α) (N : α → Masks) :
    BySite D.G.steps (defect D s N) where
  congr h := by
    unfold defect
    rw [D.site.congr h]
    congr 1
    exact Finset.sum_congr rfl fun i _ =>
      D.site.congr fun j hj => congrArg (· * N i j) (h j hj)
  add _ _ h _ _ := by
    simp only [defect, put_mul, add_mul, D.site.add _ h, Finset.sum_add_distrib, add_sub_add_comm]
  smul _ _ h _ _ := by
    simp only [defect, put_mul, smul_mul_assoc, D.site.smul _ h, smul_sub, Finset.smul_sum]

end

/-- Among viable traces passing M, how the submasks partition the traces. -/
def Partition (D : Hy Shot) (s : Hy (Finset α)) (N : Hy (α → Masks))
    (M : Hy Masks) : Prop :=
  ∀ T : Hy Trace, Viable D T → Ev (T.passes M) →
    Ev (∃ i ∈ s, T.plateau (N i) ∧ ∀ j ∈ s, T.passes (N j) → j = i)

variable {M : Hy Masks} {N : Hy (α → Masks)}

theorem Partition.diff [DecidableEq α] {s : Hy (Finset α)} {a : Hy α}
    (h : Partition D s N M) (i : Hy ℕ) (hi : Ev (i ∈ D.G.steps)) :
    Partition D (s.erase a) N (M.halfDiff (M * N a) i) := by
  intro T v hg
  have hi' : Ev (i ∈ T.g.steps) := by
    filter_upwards [v.steps, hi] with _ e hi
    rwa [e]
  have e : Ev (T.passes M ∧ T.test (N a) i ≠ 1) :=
    filter_all _ => T.halfDiff M (N a) ¡hi' ¡hg
  filter_upwards [h T v e.left, e.right, hi'] with _ he ne hi
  obtain ⟨b, hb, hp, h⟩ := he
  have : b ≠ a := fun eq => ne (by rw [← eq]; exact hp i hi)
  exact ⟨b, Finset.mem_erase.mpr ⟨this, hb⟩, hp, fun j hj => h j (Finset.mem_of_mem_erase hj)⟩

omit [Clock] [Drum] [Gait] in
theorem sum_negl (ok : Scale.Ok) {E : Type} [SeminormedAddCommGroup E]
    {s : Hy (Finset α)} (hs : Std YY s.card) {f : Hy (α → E)}
    (h : ∀ x : Hy α, Ev (x ∈ s) → ‖f x‖ ≺[powb] 1) :
    ‖∑ x ∈ s, f x‖ ≺[powb] 1 :=
  ok.negl_iff.mpr fun _ sd =>
    Budget.Bound.norm_sum_of_card ((hs.map Nat.cast).level_bound.mono level_le_sub)
      (fun x hx => ok.negl_iff.mp (h x hx) _ sd)

namespace Rolling

variable (r : Rolling D)
include r

theorem ok : Scale.Ok := r.engine.ok

theorem absent (hm : Allows D.C M D.G)
    (h : ∀ T : Hy Trace, Viable D T → ¬ Ev (T.passes M)) :
    ‖D.read M‖ ≺[powb] 1 := by
  intro e
  obtain ⟨_, v, p⟩ := r.viable hm e
  exact h _ v p

variable [EngineTheory]

private theorem cross [DecidableEq α] {s : Hy (Finset α)}
    (hs : Std YY s.card) (hn : ∀ j : Hy α, Ev (j ∈ s) → Allows D.C (N j) D.G)
    (hm : Allows D.C M D.G) (h : Partition D s N M) {i : Hy α} (hi : Ev (i ∈ s)) :
    ‖∑ j ∈ s.erase i, D.read (M * N i * N j)‖ ≺[powb] 1 := by
  refine sum_negl r.ok (hs.of_le (.of_forall (Finset.card_erase_le ..))) ?_
  intro j hj
  apply r.absent ((hm.mul r.ok (hn i hi)).mul r.ok
    (hn j (hj.mono Finset.mem_of_mem_erase)))
  intro T v hp
  simp only [Trace.passes_mul] at hp
  obtain ⟨_, ⟨⟨hi, hj⟩, hp⟩, _, _, _, g⟩ :=
    (((hi.and hj).and hp).and (h T v hp.left.left)).exists
  obtain ⟨ne, hj⟩ := Finset.mem_erase.mp hj
  exact ne ((g j hj hp.2).trans (g i hi hp.1.2).symm)

/-- If the trace masks partition by plateaus, we have the same
decomposition of pairings, modulo negligible.
`loc` is a locality hypothesis available wherever we use this
(via local rules for mask admissibility). -/
theorem partition (loc : Local YY (fun z => Allows D.C z D.G)) {s : Hy (Finset α)}
    (hs : Std YY s.card) (hn : ∀ j : Hy α, Ev (j ∈ s) → Allows D.C (N j) D.G)
    (hm : Allows D.C M D.G) (h : Partition D s N M) :
    ‖D.read M - ∑ j ∈ s, D.read (M * N j)‖ ≺[powb] 1 := by
  classical
  by_cases no : ∀ T : Hy Trace, ¬Viable D T
  · have a := r.absent hm fun T v => (no T v).elim
    have b : ‖∑ j ∈ s, D.read (M * N j)‖ ≺[powb] 1 :=
      sum_negl r.ok hs fun j hj => r.absent (hm.mul r.ok (hn j hj)) fun T v => (no T v).elim
    have e : Ev (‖D.read M - ∑ j ∈ s, D.read (M * N j)‖ ≤
        ‖D.read M‖ + ‖∑ j ∈ s, D.read (M * N j)‖) := .of_forall (norm_sub_le ..)
    ugrow [a, b, e]
  push Not at no
  obtain ⟨T, v⟩ := no
  have inds : Ev (T.g.lo = D.G.lo ∧ T.g.hi = D.G.hi) :=
    v.grid.mono fun e => ⟨(congrArg Grid.lo e).trans rfl, (congrArg Grid.hi e).trans rfl⟩
  have len : Ev (D.G.lo < D.G.hi) := filter_all _ =>
    (¡inds).1 ▸ (¡inds).2 ▸ ¡v.good.lt
  have cost : ↑(D.G.hi - D.G.lo) ≲[sub] 1 := by
    refine .trans (.of_ev_eq ?_) (v.good.length_sub r.engine.valid)
    exact filter_all _ => by rw [(¡inds).1, (¡inds).2]
  have pl : Local YY (fun k : Hy ℕ =>
      ∀ s : Hy (Finset α), Ev (s.card = k) →
      (∀ j : Hy α, Ev (j ∈ s) → Allows D.C (N j) D.G) →
      ∀ M : Hy Masks, Allows D.C M D.G → Partition D s N M →
        ‖defect D s N M‖ ≺[powb] 1) := by
    show_local [loc]
  refine pl.induction ?_ ?_ s.card hs s (.of_forall rfl) hn M hm h
  · intro s hs _ M hm h
    have e : ‖D.read M‖ ≺[powb] 1 := by
      apply r.absent hm
      intro T v hp
      obtain ⟨_, hs, i, hi, _⟩ := (hs.and (h T v hp)).exists
      exact (Finset.card_pos.mpr ⟨i, hi⟩).ne' hs
    have d : Ev (‖defect D s N M‖ = ‖D.read M‖) := hs.mono fun hs => by
      rw [Finset.card_eq_zero.mp hs, defect, Finset.sum_empty, sub_zero]
    ugrow [d, e]
  · intro k sk ih s hs hn M hm h
    have ss : Std YY s.card :=
      (sk.map (· + 1)).congr (hs.mono Eq.symm)
    obtain ⟨i, hi⟩ := ev_exists.mp (hs.mono fun hs =>
      Finset.card_pos.mp (by rw [hs]; exact Nat.succ_pos _))
    have card : Ev ((s.erase i).card = k) := filter_all _ => by
      rw [Finset.card_erase_of_mem ¡hi, ¡hs, Nat.add_sub_cancel]
    obtain ⟨p, hp, cmp⟩ := BySite.pop len cost (defect D (s.erase i) N)
      (.of_forall (site_defect ..)) M (M * N i)
    have neg := ih (s.erase i) card
      (fun j hj => hn j (hj.mono Finset.mem_of_mem_erase)) _
      (hm.halfDiff r.ok (hm.mul r.ok (hn i hi)) hp) (h.diff p hp)
    have cross := r.cross ss hn hm h hi
    have tri : Ev (‖defect D s N M‖ ≤
        ‖defect D (s.erase i) N M - defect D (s.erase i) N (M * N i)‖ +
        ‖∑ j ∈ s.erase i, D.read (M * N i * N j)‖) := by
      filter_upwards [hi] with _ hi
      refine le_trans ?_ (norm_sub_le ..)
      apply le_of_eq
      unfold defect
      rw [← Finset.sum_erase_add _ _ hi]
      congr 1
      abel
    ugrow [tri, cross, neg, cmp, sub_le_powb]

/-- Single plateau insertion (without locality premise). -/
theorem insert (hm : Allows D.C M D.G) {P : Hy Masks} (hp : Allows D.C P D.G)
    (h : ∀ T : Hy Trace, Viable D T → Ev (T.passes M) → Ev (T.plateau P)) :
    ‖D.read M - D.read (M * P)‖ ≺[powb] 1 := by
  intro g
  have pos : Ev (0 < ‖D.read M - D.read (M * P)‖) := by ugrow [g]
  obtain ⟨i, hi, cmp⟩ := Ch.Sym.pop_pair (F := D.F) (M := M) (N := M * P)
    r.grid r.engine.valid (pos.mono fun h => sub_ne_zero.mp (norm_pos_iff.mp h))
  obtain ⟨T, v, p⟩ := r.viable (hm.halfDiff r.ok (hm.mul r.ok hp) hi)
    (g.trans (cmp.mono sub_le_powb))
  have hi' : Ev (i ∈ T.g.steps) := filter_all _ => by rw [¡v.steps]; exact ¡hi
  have d : Ev (T.passes M ∧ T.test P i ≠ 1) := filter_all _ => T.halfDiff M P ¡hi' ¡p
  obtain ⟨_, ⟨hi, ne⟩, h⟩ := ((hi'.and d.right).and (h T v d.left)).exists
  exact ne (h i hi)

end Rolling

/-! ### Sparse extraction -/

-- Subpower many choices.

omit [Clock] [Drum] [Gait] in
private theorem count (ok : Scale.Ok) (m n : Hy ℕ) (hm : Ev (0 < m))
    (a : ↑m ≲[ly] L ^ 4) (b : ↑n ≲[ly] Real.sqrt L) :
    (m : ℝ) ^ n ≲[sub] 1 := by
  have cmp : Ev (1 < L ∧ (m : ℝ) ≤ L ^ 5) := by ugrow [a, ok.L_pos, ok.one_strict_L]
  suffices (m : ℝ) ^ n ≲[sub] hh ^ (0 : ℝ) by simpa only [Real.rpow_zero]
  refine ok.bound_iff.mpr fun ε se pe => ?_
  have bound : Ev ((n : ℝ) * (5 * (L ^ (0.25 : ℝ) / 0.25)) ≤ ε * L) := by
    ugrow [b, ok.L_pos, ok.one_strict_L, (se.map (·⁻¹)).level_bound, pe]
  filter_upwards [cmp, hm, bound, ok.L_pos, ok.pos] with _ cmp hm bound lp pos
  have mp : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [abs_of_pos (by positivity)]
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_pow, Real.log_rpow pos, zero_sub, neg_mul, ← mul_neg, ← Real.log_inv]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)) bound
  apply (Real.log_le_log mp cmp.2).trans
  rw [Real.log_pow]
  push_cast
  exact mul_le_mul_of_nonneg_left (Real.log_le_rpow_div lp.le (by norm_num)) (by norm_num)

/-- A small set of sites. -/
def SparseCuts (z : Hy (Finset ℕ)) : Prop :=
  ↑z.card ≲[ly] Real.sqrt L

omit [Clock] [Drum] [Gait] in
/-- At sparse sites choose from subpower-many alternatives to retain
a costly contribution. -/
theorem extract (ok : Scale.Ok) {z : Hy (Finset ℕ)} (hz : SparseCuts z)
    (hz' : Ev (z ⊆ D.G.steps))
    (s : Hy (Finset α)) (hs : Ev s.Nonempty) (hc : ↑s.card ≲[ly] L ^ 4)
    (m : Hy (ℕ → α → Band))
    (h : Ev (∀ i ∈ z, ∑ a ∈ s, m i a = 1))
    (M : Hy Masks) :
    ∃ N : Hy Masks,
      ‖D.read M‖ ≲[sub] ‖D.read (M * N)‖ ∧
      Ev (∀ i ∈ z, ∃ a ∈ s, N i = m i a) ∧
      Ev (∀ i, i ∉ z → N i = 1) := by
  have site : Ev (BySite D.G.steps (fun N => D.read (N * M))) := by
    apply Ev.of_forall
    intro
    constructor
    · exact fun he => D.site.congr fun i hi => congrArg (· * M i) (he i hi)
    · intro _ _ hi _ _
      simp only [put_mul, add_mul, D.site.add _ hi]
    · intro _ _ hi _ _
      simp only [put_mul, smul_mul_assoc, D.site.smul _ hi]
  obtain ⟨N, p⟩ := ev_exists.mp (filter_all _ => (¡site).extract 1 z ¡hz'
    (fun _ => s) m (fun _ _ => ¡hs) (fun i hi => ((¡h) i hi).symm))
  refine ⟨N, ?_, p.left, p.right.left⟩
  have e : Ev (‖D.read M‖ ≤ (s.card : ℝ) ^ z.card * ‖D.read (M * N)‖) := by
    filter_upwards [p.right.right] with _ p
    rwa [one_mul, mul_comm N, Finset.prod_const] at p
  have c := count ok s.card z.card (hs.mono Finset.card_pos.mpr) hc hz
  ugrow [e, c]

/-! ### Samples along the trace -/

abbrev Trace.p (T : Trace) (i : ℕ) : Phase := T.w i

abbrev Trace.q [UIdx] (T : Trace) (i : ℕ) : Phase := T.w.arrival g₀ T.g i

/-- Accuracy of a mask phase-space sample. -/
structure Sample (T : Hy Trace) (v : Hy ℝ) (p : Hy Phase) : Prop where
  at_time : Ev (v ∈ Icc T.s T.t)
  gap : phaseErr (T.f.freq v) p (T.f v) ≲[sub] T.f.freq v ^ (-0.45 : ℝ)

namespace Viable
variable (h : Viable D T) {i j : Hy ℕ}
include h

theorem lo : Ev (T.g.lo = D.G.lo) :=
  h.grid.mono fun e => (congrArg Grid.lo e).trans rfl

theorem hi : Ev (T.g.hi = D.G.hi) :=
  h.grid.mono fun e => (congrArg Grid.hi e).trans rfl

theorem site (hi : Ev (i ∈ D.G.steps)) : Ev (i ∈ T.g.steps) :=
  filter_all _ => by rw [¡h.steps]; exact ¡hi

theorem at_index (hi : Ev (i ∈ Icc D.G.lo D.G.hi)) :
    Ev (T.g.time i ∈ Icc T.s T.t) := by
  have u : Ev (i ∈ Icc T.g.lo T.g.hi) :=
    filter_all _ => by rw [¡h.lo, ¡h.hi]; exact ¡hi
  exact filter_all _ => ⟨(¡h.good.fits).mono le_rfl (¡u).1 (¡u).2,
    (¡h.good.fits).mono (¡u).1 (¡u).2 le_rfl⟩

theorem inner (hi : Ev (i ∈ Ioo D.G.lo D.G.hi)) : Ev (T.g.time i = D.G.time i) := by
  filter_upwards [hi, h.grid] with _ hi e
  calc _ = _ := congrArg (fun G => G.time i) e
       _ = _ := by rw [Grid.ends_time, ite_eq_right hi.1.ne', ite_eq_right hi.2.ne]

theorem p (hi : Ev (i ∈ D.G.steps)) :
    Sample T (T.g.time i) (T.p i) where
  at_time := h.at_index (hi.mono fun g => by
    obtain ⟨a,b⟩ := D.G.mem_steps.mp g; exact ⟨a,b.le⟩)
  gap := h.interp.first (h.site hi)

theorem q (hi : Ev (i ∈ D.G.steps)) :
    Sample T (T.g.time (i+1)) (T.q i) where
  at_time := h.at_index (hi.mono fun g => by
    obtain ⟨a,b⟩ := D.G.mem_steps.mp g; exact ⟨Nat.le_succ_of_le a,b⟩)
  gap := h.interp.last (h.site hi)

end Viable

omit [Clock] [Drum] [Gait] in
theorem Sample.time {v w : Hy ℝ} {p : Hy Phase} (h : Sample T v p) (e : Ev (v = w)) :
    Sample T w p where
  at_time := filter_all _ => by rw [← ¡e]; exact ¡h.at_time
  gap := by uswap h.gap; exact e.mono fun e => by rw [e]

/-- At an interior cut, samples at the cut time. -/
theorem Viable.samples {i : Hy ℕ} (h : Viable D T) (hi : Ev (i ∈ Ioo D.G.lo D.G.hi)) :
    Sample T (D.G.time i) (T.p i) ∧ Sample T (D.G.time i) (T.q (i-1)) := by
  refine ⟨(h.p (hi.mono fun g => D.G.mem_steps.mpr ⟨g.1.le, g.2⟩)).time (h.inner hi), ?_⟩
  refine (h.q (hi.mono ?_)).time ?_
  · intro _ hi
    rcases hi with ⟨a,b⟩
    rw [Grid.mem_steps]
    omega
  · filter_upwards [hi.left, h.inner hi] with _ hi e
    rw [Nat.sub_add_cancel (by omega), e]

namespace Sample

variable {v : Hy ℝ} {p : Hy Phase} (s : Sample T v p) (h : Viable D T)
include s h

theorem tiny : phaseErr (T.f.freq v) p (T.f v) ≺[ly] 1 := by
  obtain ⟨_, r⟩ := h.range s.at_time
  ugrow [s.gap, r.huge h.ok, r.pos, level_le_sub]

theorem same : ‖p.2‖ ≐[ly] T.f.freq v :=
  same_of_phase (h.travels.follows.pos s.at_time) (s.tiny h)

theorem position : ‖p.1 - (T.f v).1‖ ≺[ly] 1 := by
  have e := s.tiny h
  unfold phaseErr at e
  ugrow [e, h.travels.follows.pos s.at_time]

theorem momentum : ‖p.2 - (T.f v).2‖ ≺[ly] T.f.freq v := by
  have e := s.tiny h
  unfold phaseErr at e
  ugrow [e, h.travels.follows.pos s.at_time]

end Sample

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Paths
