module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondRobustSextant
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.SecondFlightAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.Cost
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.NearVertices
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTubeAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondVenueAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI

/-!
# Packing near the source

[V] L3. In the short estimate we are packing near a point on the
cusp axis, and the required support set is unrestricted within
the window; in the long one it is `tailSet` (in the window).
The geometry we need in both cases is summarized by `Tow`: if the
support set hits the echo of a tube at all, **even at termination**
its representative time is still far in the past.

For each tube triggered by amber on the required set, we provide a
packet lasting through termination, beginning at representative depth
k^(-β). The fast wave is very small at launch. The potential after
launch will be treated by the train parametrix. The packets could have
extent log k but stay entirely in the arena, near the cusp axis; they
cover any amber on such a tube up to termination, with room for clipping.
Finitely many packets suffice. We organize the assembly via tickets
(below), allowing extra packets.

This finishes the geometric input to the stabilization estimates.
See `flotilla` at the end. Private implementation for Bridge.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open scoped Dominance

open scoped Accelerate
open Filter Topology Set Veil ER Aug Wedge Robust Robust.Train

/-! ## Tickets -/

namespace Robust
open Focus
variable {c : Source.Config}

/-- The given cell admits a packet handling all triggers in it. -/
def Ticket (j : Job c) (k H : ℝ) (p : Play c) (q : Wave.LinearEq IdS)
    (r t : ℝ) (W : Set Pt) (cell : Pt → Prop) :=
  ∃ b, ReadyPacket j k H p q r t W b ∧
    (∀ x ∈ b.image, cell x) ∧
    ∀ x ∈ closure W, cell x →
      q x = replacePot (Pinned.eqn p) (Pinned.eqn j.base) x ∧
      (amber k (Pinned.eqn p x) (Pinned.eqn j.base x) → x ∈ interior b.image)

/-- Choose packets. Every required trigger should fall in one of
finitely many cells, with a ticket there. -/
theorem ticket_load {j : Job c} {k H : ℝ} {p : Play c} {q : Wave.LinearEq IdS}
    {r t : ℝ} {W S : Set Pt}
    {ι : Type} (cell : ι → Pt → Prop)
    (uniq : ∀ {i i' x}, cell i x → cell i' x → i = i')
    {s : Set ι} (hs : s.Finite)
    (h : ∀ x ∈ closure W ∩ S,
      q x = replacePot (Pinned.eqn p) (Pinned.eqn j.base) x ∧
      (amber k (Pinned.eqn p x) (Pinned.eqn j.base x) →
        ∃ i ∈ s, cell i x ∧ Ticket j k H p q r t W (cell i))) :
    Loaded j k H p q r t W S := by
  let ids := {i ∈ s | Ticket j k H p q r t W (cell i)}
  have : Finite ids := (hs.subset (t := ids) (fun _ hi => hi.1)).to_subtype
  choose b hb hit cover using (fun i : ids => i.property.2)
  refine ⟨range b, finite_range _, ?_, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    refine disjoint_left.mpr fun x hx hy => ?_
    have e : i = j := Subtype.ext (uniq (hit i x hx) (hit j x hy))
    exact hne (congrArg b e)
  · rintro _ ⟨i, rfl⟩
    exact hb i
  · rintro x hx (hy | ⟨_, ⟨i, rfl⟩, hi⟩)
    · obtain ⟨he, hc⟩ := h x ⟨hx, hy⟩
      refine ⟨he, fun ha => ?_⟩
      obtain ⟨i, hi, hi', ht⟩ := hc ha
      let l : ids := ⟨i, hi, ht⟩
      exact ⟨_, mem_range_self l, (cover l x hx hi').2 ha⟩
    · obtain ⟨he, hc⟩ := cover i x hx (hit i x hi)
      exact ⟨he, fun ha => ⟨_, mem_range_self i, hc ha⟩⟩

end Robust

/-! ## Geometry of echoes and timing -/

namespace Focus.Job

variable {c : Source.Config}
variable (j : Job c)

/-- The cell: along this tube. -/
def Along (i : j.Id) (n : ℤ) (x : Pt) : Prop :=
  j.echo (-n) x ∈ (j.beam i).tube j.G j.w

/-- Clock in the echo representative. -/
def past (n : ℤ) (t : ℝ) : ℝ :=
  t + (-n : ℤ) * j.root.L

def level (n : ℤ) (t : ℝ) :=
  depth j.D.b 0 (j.past n t)

/-- Lab launch time at depth k^(-β). -/
def birth (k β : ℝ) (n : ℤ) :=
  n * j.root.L - β * Real.log k / j.D.b.κ

def Early (n : ℋ ℤ) (t : ℋ ℝ) :=
  Follows (j.past n t) atBot

/-- At any point of required support, we want proximity to the
source axis and room in depth (far past representative) even
at termination. -/
structure Tow (t : ℋ ℝ) (x : ℋ Pt) : Prop where
  near : Cv (j.D.rel x) 0
  early (i : j.Id) (n : ℋ ℤ) : Ev (j.Along i n x) → j.Early n t

/-- Can launch this echo and run it through termination. -/
structure Launched (k : ℋ ℝ) (β : ℝ) (t : ℋ ℝ) (n : ℋ ℤ) : Prop where
  turn : Ev (j.birth k β n < t)
  end_time : j.Early n t

theorem level_pos (n : ℤ) (t : ℝ) : 0 < j.level n t := Real.exp_pos _

theorem level_mul (n : ℤ) (s t : ℝ) :
    j.level n s * depth j.D.b s t = j.level n t := by
  simpa only [level, past, depth_add] using depth_mul j.D.b 0 (j.past n s) (j.past n t)

theorem level_add_one (n : ℤ) (t : ℝ) :
    j.level n (t + 1) = j.level n t * Real.exp j.D.b.κ := by
  rw [← j.level_mul n t]
  simp [depth]

variable {j}

private theorem depth_strict (hd : j.D.Sound) (c : ℝ) :
    StrictMono (depth j.D.b c) :=
  fun _ _ h => Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left (sub_lt_sub_right h _) hd.κ_pos)

theorem level_mono (hd : j.D.Sound) (n : ℤ) : Monotone (j.level n) :=
  fun _ _ h => (depth_strict hd 0).monotone (add_le_add_left h _)

theorem level_birth (hd : j.D.Sound) {k : ℝ} (hk : 0 < k) (β : ℝ) (n : ℤ) :
    j.level n (j.birth k β n) = k ^ (-β) := by
  unfold level birth past depth
  rw [Int.cast_neg, Real.rpow_def_of_pos hk]
  congr 1
  field_simp [hd.κ_pos.ne']
  ring

variable {n : ℋ ℤ} {s t : ℋ ℝ}

theorem Early.lt (ht : j.Early n t) (u : ℝ) :
    Ev (j.past n t < u) :=
  ht.ev (eventually_lt_atBot _)

theorem Early.prev (ht : j.Early n t)
    (hs : Ev (s ≤ t + 1)) :
    j.Early n s := by
  refine tendsto_atBot.mpr fun a => show Ev (j.past n s ≤ a) from ?_
  evt [hs, ht.lt (a - 1)] with hs ht
  unfold past at *
  linarith only [hs, ht]

/-- Early enough to precede all labels. -/
theorem Early.before (ht : j.Early n t) (i : j.Id) :
    Ev (∀ l ∈ Labels (j.beam i).o j.w, j.past n t < l 0) := by
  evt [ht.lt ((j.beam i).o 0 - j.w)] with ht
  intro l hl
  linarith only [ht, (abs_le.mp (labels_time hl)).1]

theorem early_of_level (hd : j.D.Sound)
    (hc : Cv (j.level n t) 0) : j.Early n t := by
  refine tendsto_atBot.mpr fun a => show Ev (j.past n t ≤ a) from ?_
  exact (hc.ev (ge_mem_nhds (depth_pos j.D.b 0 a))).mono fun he =>
    (depth_strict hd 0).le_iff_le.mp he

theorem Early.span (ht : j.Early n t)
    (K : Scale) {τ : ℝ} (hτ : 0 < τ) (β : ℝ) :
    Ev (t - j.birth K.val β n ≤ K.val ^ τ) := by
  have he : Ev (β * Real.log K.val / j.D.b.κ ≤ K.val ^ τ) := by
    dominance only [K.log_mag, hτ]
  evt [ht.lt 0, he] with hx he
  rw [past, Int.cast_neg] at hx
  unfold birth
  linarith only [hx, he]

theorem finite_traffic (hL : 0 < j.root.L) (k β t : ℝ) :
    {n | j.birth k β n < t ∧ j.past n t < 0}.Finite := by
  refine (finite_Icc ⌈t/j.root.L⌉ ⌊(t + β * Real.log k / j.D.b.κ)/j.root.L⌋).subset ?_
  rintro n ⟨hb, ht⟩
  rw [past, Int.cast_neg, neg_mul] at ht
  exact ⟨Int.ceil_le.mpr ((div_le_iff₀ hL).mpr (by linarith only [ht])),
    Int.le_floor.mpr ((le_div_iff₀ hL).mpr (sub_le_iff_le_add.mp hb.le))⟩

variable {i : j.Id} {x : ℋ Pt}

namespace Venue.Sound
variable {v : j.Venue} (hv : v.Sound)
include hv

theorem along_unique {r : j.Id} {m n : ℤ} {x : Pt}
    (hi : j.Along i m x) (hr : j.Along r n x) :
    i = r ∧ m = n :=
  hv.unique_echo (.inl (Beam.tube_mono hv.w32 hi)) (.inl (Beam.tube_mono hv.w32 hr))

variable (hx : Ev (j.Along i n x))
include hx

theorem along_wide : Ev (j.echo (-n) x ∈ (j.beam i).tube j.G (32*j.w)) :=
  hx.mono fun h => Beam.tube_mono hv.w32 h

variable (hd : j.root.Deck j.D)
include hd

theorem along_early : j.Early n (x 0) ↔ Cv (j.D.rel x) 0 := by
  simpa only [echo_rel] using! hv.early_iff hd (hv.along_wide hx)

theorem along_level :
    ordinary.Dom (j.ρ x) (j.level n (x 0)) ∧
    ordinary.Dom (j.level n (x 0)) (j.ρ x) := by
  simpa only [echo_ρ] using! hv.ρ_compare hd (hv.along_wide hx)

variable (hc : Cv (j.D.rel x) 0)
include hc

theorem along_cusp :
    Ev (x ∈ j.arena ∧ j.echo (-n) x ∈ (j.beam i).punct j.G j.w) := by
  evt [hx, ((hv.along_early hx hd).mpr hc).before i] with hx ht
  obtain ⟨tu, l, hl, he⟩ := hx
  have hc : j.echo (-n) x 0 < l 0 := ht l hl
  constructor
  · exact (j.echo_arena hd _).mp (he ▸ (hv.beam_w i).before hl hc.le)
  · exact he ▸ Beam.fire_punct hl tu hc.ne

theorem along_optic : j.Optic x := by
  have ha := (hv.cusp_away hd hc).mono (vertices_mono hv.w32)
  exact ⟨⟨(hv.along_cusp hx hd hc).mono fun h => h.1, ha.mono (vertices_mono hv.pos.le)⟩, ha,
    hx.mono fun h => ⟨i, n, h⟩⟩

theorem along_code (hs : ∀ r > 0, Ev (x ∈ j.tubes r)) :
    Cv (j.code i n x) (j.beam i).o := by
  rw [Cv, Metric.tendsto_nhds]
  intro ε hε
  change Ev (dist (j.code i n x) (j.beam i).o < ε)
  let r := min (ε/2) j.w
  have hr : r < ε := (min_le_left ..).trans_lt (half_lt_self hε)
  have hw : r ≤ j.w := min_le_right ..
  evt [hx, hv.along_cusp hx hd hc, hs r (lt_min (_root_.half_pos hε) hv.pos)]
    with hx hc hs
  obtain ⟨i', m, ht⟩ := hs
  obtain ⟨rfl, rfl⟩ := hv.along_unique hx (Beam.tube_mono hw ht)
  exact (((hv.beam_w i).tube_iff hc.2 hw).mp ht).2.trans_lt hr

end Venue.Sound

end Focus.Job

/-! ## The cusp packet -/

namespace Focus.Presented

open Robust
variable {c : Source.Config} [c.Ready] {j : Job c} {v : j.Venue}
  {K : Scale} {p : ℋ (Play c)} {f : ℋ Image}

variable (h : Presented v K p)
include h

variable {τ β : ℝ} (hp : Pace j τ β) (hf : Resolves j K p f)
  {t r : ℋ ℝ} {W S : ℋ (Set Pt)}
  {q : ℋ (Wave.LinearEq IdS)}
  (hq : ∀ x : ℋ Pt, Ev (x ∈ j.D.wedge) → Cv (j.D.rel x) 0 →
    Ev (q x = replacePot (Pinned.eqn p) (Pinned.eqn j.base) x))
  (hw : Ev (closure W ⊆ j.base.slab (Icc r t)))

variable {i : j.Id} {n : ℋ ℤ} {x : ℋ Pt}
variable {δ : ℝ} (hδ : 0 < δ ∧ j.LensWidth i δ)

/- This hull is a candidate optical chart. The packet itself is
obtained by `bundle`, using exactly this hull and resolved data. -/

local notation "hull" => (j.sextant i n δ (j.birth K.val β n) (t+1))

/-! ### Estimates along the tube

Depth and coverage, regardless of whether we're actually launching.
After launch there's enough depth for the Channel estimates. Near
launch (or before) we have the matching upper bound for depth; this
will make the fast wave tiny there. Thus no amber until strictly
after launch. -/

section

variable (hx : Ev (j.Along i n x)) (hc : Cv (j.D.rel x) 0)
include hx

omit [c.Ready] in
private theorem young (ht : Ev (x 0 ≤ j.birth K.val β n + 1)) :
    K.Bd (-β) (j.ρ x) := by
  have hu : Ev (0 < j.level n (x 0) ∧
      j.level n (x 0) ≤ K.val ^ (-β) * Real.exp j.D.b.κ) := by
    evt [ht]
    refine ⟨j.level_pos .., ?_⟩
    rw [← Job.level_birth h.soundD K.pos β n, ← Job.level_add_one]
    exact Job.level_mono h.soundD n ht
  rw [Ev.and_iff] at hu
  dominance only [(h.guard.along_level hx h.deck).1, hu.left, hu.right]

include hc

omit [c.Ready] in
private theorem mature (ht : Ev (j.birth K.val β n ≤ x 0)) :
    Robust.Channel j K β x ((hull).lab 0) := by
  refine ⟨h.guard.along_optic hx h.deck hc, ?_, i, n, Ev.all rfl, hx⟩
  have hd : Ev (K.val ^ (-β) ≤ j.level n (x 0)) := by
    evt [ht]
    rw [← Job.level_birth h.soundD K.pos β n]
    exact Job.level_mono h.soundD n ht
  dominance only [hd, (h.guard.along_level hx h.deck).2]

include hp

private theorem after (ha : Ev (amber K.val (Pinned.eqn p x) (Pinned.eqn j.base x))) :
    Ev (j.birth K.val β n < x 0) := by
  by_contra ht
  have hu := h.young (β := β) hx
    ((Ev.not_iff.mpr ht).mono fun ht => (not_lt.mp ht).trans (lt_add_one _).le)
  have ho := (h.guard.along_optic hx h.deck hc).1
  exact h.amber_depth (ho.1.mono fun h => h.1) hp ha ho.2 hu

include hf hδ

omit [c.Ready] in
private theorem flanks (hs : Ev (x ∉ f.dark)) :
    Ev ((hull).margin x (K.val ^ τ)⁻¹ ∧
      (x 0 ∈ Ioo (j.birth K.val β n) (t+1) → x ∈ interior (hull).image)) := by
  have g := h.guard.toSound
  have hh := (hf.support _ (g.along_optic hx h.deck hc).1 hs).2
  exact g.sextant_near hδ.1 ((g.along_cusp hx h.deck hc).mono fun h => h.2)
    (g.along_code hx h.deck hc hh)
    (cv_zero_iff.mpr (by dominance only [hp.pos]))

private theorem safely (ha : Ev (amber K.val (Pinned.eqn p x) (Pinned.eqn j.base x)))
    (ht : Ev (x 0 ≤ t)) :
    Ev (x ∈ interior (hull).image) := by
  have ho := (h.guard.along_optic hx h.deck hc).1
  have hs := (h.amber_shines (ho.1.mono fun h => h.1) hf ha ho.2).2
  evt [h.flanks (t := t) hp hf hδ hx hc hs, h.after hp hx hc ha, ht] with h a ht
  exact h.2 ⟨a, ht.trans_lt (lt_add_one _)⟩

end

/-! ### Launched packets -/

omit [c.Ready] h in
include hw in
private theorem slab_end (hx : Ev (x ∈ closure W)) :
    Ev (x ∈ j.D.wedge) ∧ Ev (x 0 ≤ t) := by
  rw [← Ev.and_iff]
  evt [hx, hw]
  exact ⟨(hw hx).1, (hw hx).2.2⟩

section
variable (hn : j.Launched K.val β t n)
include hn hδ

section
omit [c.Ready]

omit h in
private theorem param_vista {z : ℋ Pt} (hz : Ev (z ∈ (hull).box)) :
    Ev (j.Vista i n z) := by
  have he := hn.end_time.prev (hz.mono fun hz => ((Job.sextant_box hδ.1).mp hz).1.2)
  evt [hz, he.before i, he.lt (j.beam i).hi] with hz h ht
  have hl := hδ.2 _ ((Job.sextant_box hδ.1).mp hz).2
  exact ⟨hl, ht.le, (h _ hl).ne⟩

/-- This hull stays in the cell and near the cusp; channel conditions hold. -/
private theorem on_hull (hx : Ev (x ∈ (hull).image)) :
    Ev (j.Along i n x) ∧ Cv (j.D.rel x) 0 ∧ Robust.Channel j K β x ((hull).lab 0) := by
  obtain ⟨z, hz⟩ := Ev.exists_iff.mp hx
  obtain ⟨hz, he⟩ := Ev.and_iff.mp hz
  have hl : Ev (j.Along i n x) ∧ Ev (x 0 ∈ Icc (j.birth K.val β n) (t + 1)) := by
    rw [← Ev.and_iff]
    evt [param_vista hδ hn hz, hz, he] with hv hz he
    rw [← he]
    refine ⟨Beam.punct_tube hv.punct, ?_⟩
    change j.sextant_param _ _ _ 0 ∈ _
    rw [j.sextant_time]
    exact ((Job.sextant_box hδ.1).mp hz).1
  obtain ⟨hl, ht⟩ := hl
  have hc := (h.guard.along_early hl h.deck).mp (hn.end_time.prev (ht.mono fun ht => ht.2))
  exact ⟨hl, hc, h.mature hl hc (ht.mono fun ht => ht.1)⟩

end

include hp

private theorem hull_optical :
    Ev ((hull).Optical (K.val ^ τ) j.base.pull) := by
  have hb : Ev (∀ z ∈ (hull).box, j.Ballast i n (K.val ^ τ) z) := by
    refine Ev.forall_imp.mpr fun z hz => ?_
    have hx : Ev (j.sextant_param i n z ∈ (hull).image) := hz.mono fun hz => ⟨_, hz, rfl⟩
    have hc := (h.on_hull hδ hn hx).2.2
    obtain ⟨y, _, hy⟩ := exists_cv_mem (isCompact_closedBall ..)
      (hz.mono fun hz => ((Job.sextant_box hδ.1).mp hz).2)
    exact h.ballast hp (param_vista hδ hn hz) hy
      ((chan_at hc).mono fun hx => h.inside hx) hc.optic.2.1 hc.depth
  evt [hb, hn.turn, (hn.end_time.prev (Ev.all le_rfl)).span K hp.pos β] with hb ht hs
  exact h.guard.sextant_optical (h.echoG _) hδ.1 (ht.trans (lt_add_one _)) hs hb

include hf

private theorem hull_begins :
    Ev ((bundle hull f.slow f.Φ f).begins K.val r (closure W)) := by
  refine Ev.or_iff.mpr (Or.inr (Ev.forall_imp.mpr fun x hx => Ev.imp_iff.mpr fun ht => ?_))
  have hx : Ev (x ∈ (hull).image) := hx.mono fun h => h.2
  obtain ⟨hl, _, hc⟩ := h.on_hull hδ hn hx
  exact h.chan_thin hp hf hc (h.young hl ht)

include hq

private theorem boat_ready :
    Ev (ReadyPacket j K.val (K.val ^ τ) p q r t W (bundle hull f.slow f.Φ f)) := by
  refine h.packet_ready hp hf (h.hull_optical hp hδ hn) (Ev.all (lt_add_one t))
    ?_ (h.hull_begins hp hf hδ hn) (fun x hx => ?_) (fun x _ hx => ?_)
  · exact Ev.forall_imp.mpr fun x hx =>
      (chan_at (h.on_hull hδ hn hx).2.2).mono fun hx => h.inside hx
  · obtain ⟨_, hc, ho⟩ := h.on_hull hδ hn hx
    exact h.channel_calibrated hp hf ho (hq x (chan_at ho) hc)
  · obtain ⟨hl, hc, ho⟩ := h.on_hull hδ hn hx
    exact ⟨ho, h.chan_echo hf ho, fun hs => (h.flanks (t := t) hp hf hδ hl hc hs).mono fun g => g.1⟩

include hw in
private theorem ticket :
    Ev (Ticket j K.val (K.val ^ τ) p q r t W (j.Along i n)) := by
  refine Ev.exists_iff.mpr ⟨_, Ev.and (h.boat_ready hp hf hq hδ hn) (Ev.and ?_ ?_)⟩
  · exact Ev.forall_imp.mpr fun _ hx => (h.on_hull hδ hn hx).1
  · refine Ev.forall_imp.mpr fun x hx => Ev.imp_iff.mpr fun hl => ?_
    obtain ⟨hd, ht⟩ := slab_end hw hx
    have hc := (h.guard.along_early hl h.deck).mp
      (hn.end_time.prev (ht.mono fun ht => ht.trans (lt_add_one _).le))
    exact Ev.and (hq x hd hc) (Ev.imp_iff.mpr fun ha => h.safely hp hf hδ hl hc ha ht)

end

include hp hf hq hw in
/-- The cusp strategy works for any support set as in `Tow`. -/
theorem tow_load
    (hs : ∀ x : ℋ Pt, Ev (x ∈ closure W ∩ S) → j.Tow t x) :
    Ev (Loaded j K.val (K.val ^ τ) p q r t W S) := by
  refine Ev.imp_iff.mp (Ev.all (ticket_load (fun l : j.Id × ℤ => j.Along l.1 l.2)
    ?_ (finite_univ.prod (Job.finite_traffic h.pos K.val β t)))) ?_
  · rintro ⟨i, n⟩ ⟨l, m⟩ x hi hl
    obtain ⟨rfl, rfl⟩ := h.guard.along_unique hi hl
    rfl
  refine Ev.forall_imp.mpr fun x hx => ?_
  have hc := (hs x hx).near
  obtain ⟨hd, ht⟩ := slab_end hw (hx.mono fun h => h.1)
  refine Ev.and (hq x hd hc) (Ev.imp_iff.mpr fun ha => ?_)
  obtain ⟨ho, hu⟩ := h.amber_shines hd hf ha (h.source_away hc)
  obtain ⟨i, n, hl⟩ := Job.tubes_ev.mp (hf.support _ ho hu).1.2.2
  have hn : j.Launched K.val β t n := by
    refine ⟨?_, (hs x hx).early i n hl⟩
    evt [ht, h.after hp hl hc ha] with ht hl
    exact hl.trans_le ht
  obtain ⟨δ, hδ⟩ := h.guard.lens_width i
  evt [hl, hn.turn, hn.end_time.lt 0, h.ticket hp hf hq hw hδ hn] with hl h₁ h₂ hc
  exact ⟨(i, n), ⟨trivial, h₁, h₂⟩, hl, hc⟩

/-! ## Closing the tests -/

include hp hf in
theorem cusp_patch {z : Pt} (hz : j.D.rel z = 0) :
    PatchTest j K.val (K.val ^ τ) p z := by
  obtain ⟨q, hq, _, he⟩ := h.cusp_shore
  obtain ⟨M, hM⟩ := hq
  refine ⟨q, M, hM, ?_⟩
  intro r t W _ ht hw hn
  refine h.tow_load hp hf he hw fun x hx => ?_
  have near := hn x (hx.mono fun h => h.1)
  have cusp : Cv (j.D.rel x) 0 := hz ▸ near.post j.D.rel_reg.continuous.continuousAt
  refine ⟨cusp, fun i n hl => ((h.guard.along_early hl h.deck).mpr cusp).prev ?_⟩
  have hx0 := near.post (continuous_apply 0).continuousAt
  exact (ht.eventually_lt (hx0.add_const 1) (lt_add_one _)).mono fun _ h => h.le

section
omit [c.Ready]

private theorem source_of_depth (hd : Ev (x ∈ j.D.wedge)) (hc : Cv (j.ρ x) 0) :
    Cv (j.D.rel x) 0 := by
  obtain ⟨m, z, _, hz⟩ := h.strobe (hd.mono fun hx => h.inside hx)
  have ha : X.tail z = j.D.o := by
    by_contra ne
    obtain ⟨b, hb, hρ⟩ := j.ρ_cv h.soundD ne hz
    simp only [Job.echo_ρ] at hρ
    exact hb.ne (tendsto_nhds_unique hc hρ)
  simpa only [Job.echo_rel, show j.D.rel z = 0 from sub_eq_zero.mpr ha] using
    hz.post j.D.rel_reg.continuous.continuousAt

private theorem tail_tow {w : ℋ ℝ} (hwid : Cv w 0)
    (hd : Ev (x ∈ j.D.wedge)) (ht : Ev (x 0 ≤ t)) (hx : Ev (x ∈ tailSet j.D w t)) :
    j.Tow t x := by
  have hu : Ev (0 ≤ j.ρ x ∧ j.ρ x ≤ w * depth j.D.b t (x 0)) := by
    evt [hx]
    rw [Job.ρ, ite_eq_left hx.1]
    exact ⟨h.soundD.ρ_nonneg _, hx.2⟩
  rw [Ev.and_iff] at hu
  have pos : Ev (0 < depth j.D.b t (x 0)) := Ev.all (Real.exp_pos _)
  refine ⟨?_, fun i n hl => ?_⟩
  · have lt : Ev (depth j.D.b t (x 0) ≤ 1) := ht.mono fun ht =>
      ((Job.depth_strict h.soundD t).monotone ht).trans_eq (depth_self ..)
    have hρ : ordinary.Dom (j.ρ x) w := by dominance only [hu.1, hu.2, pos, lt]
    exact h.source_of_depth hd (hρ.cv_zero hwid)
  have he : Ev (j.level n t * depth j.D.b t (x 0) = j.level n (x 0)) := Ev.all (j.level_mul ..)
  have low : ordinary.Dom (j.level n t) w := by
    dominance only [pos, he, hu.1, hu.2, (h.guard.along_level hl h.deck).2]
  exact Job.early_of_level h.soundD (low.cv_zero hwid)

end

include hp hf in
theorem cusp_long :
    LongTest j K.val (K.val ^ τ) p := by
  obtain ⟨q, hq, hb, he⟩ := h.cusp_shore
  obtain ⟨M, hM⟩ := hq
  refine ⟨q, M, hM, hb, ?_⟩
  intro w hw r t
  have hv := h.house.stage
  refine h.tow_load hp hf he (Ev.all fun hx => space_closed hv hx) fun x hx => ?_
  exact h.tail_tow hw (hx.mono fun h => (space_closed hv h.1).1)
    (hx.mono fun h => (space_closed hv h.1).2.2) (hx.mono fun h => h.2)

include hp in
/-- Launch and assemble; `route` performs clipping and upgrades
infinitesimal widths to fixed widths. -/
theorem flotilla (hm : Ev (CanMend K.val (K.val ^ τ))) :
    Route j K (Pinned.eqn p) := by
  obtain ⟨f, hf⟩ := h.image
  refine h.route hp.pos hm (h.cusp_long hp hf) ?_
  intro z hz hn
  by_cases he : X.tail z = j.D.o
  · exact h.cusp_patch hp hf (sub_eq_zero.mpr he)
  · exact h.regular_patch hp hf ⟨hz, he⟩ hn

end Focus.Presented

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
