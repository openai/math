module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.Venue.SecondFlight
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.SecondBoxes
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Image
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailDeck
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Dom.CalcDomPow -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcReprice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymSlope -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAxisAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.Cost -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.NearVertices -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.NearId -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailUpgrade -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTubeAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondVenueAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.ComFits -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI

-- internal

/-!
# Flight API, in particular tail control

The flight chart on a patch times the half-line, smooth inverse
off vertices; uniform tame geometry along the whole flight
with depth weights. On the tail phase agrees to positive order
with a longitudinally positive limiting phase. Also: patch
separation, local finiteness.

Coordinates (time unchanged):
* flight -> aligned: `fly`, back `map`
* comoving -> aligned: `com` (`M`), back `uncom` (`U`)
* flight -> comoving: `Send` = `U ∘ fly`

Think of flight as *frozen* comoving labels: `X.tail` there records
the comoving position at time −∞. Work on one beam of a sound venue;
`W` its full width.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job

open scoped Accelerate FastAdditive
set_option autoImplicit false
public section
noncomputable section

open Set Filter Topology Veil Wedge
variable {c : Source.Config} {j : Job c} {i : j.Id} {w b : ℝ}

-- begin internal

private lemma echo_strip' (j : Job c) (n : ℤ) (p : Pt) :
    j.echo n p ∈ j.D.strip ↔ p ∈ j.D.strip := by
  simp only [Drum.strip, Drum.band, mem_ofPred, Drum.ρ, Drum.v, Drum.θ, echo_rel]

-- end internal

lemma echo_ρ (j : Job c) (n : ℤ) (p : Pt) : j.ρ (j.echo n p) = j.ρ p := /-impl-/ by
  classical
  simp only [ρ, echo_strip', Drum.ρ, Drum.θ, echo_rel]

lemma echo_cost (j : Job c) (n : ℤ) (p : Pt) : j.cost (j.echo n p) = j.cost p := /-impl-/ by
  classical
  simp only [cost, echo_strip', Drum.cost, Drum.ρ, Drum.θ, echo_rel]

lemma tubes_ev {p : ℋ Pt} {r : ℋ ℝ} : Ev (p ∈ j.tubes r) ↔
    ∃ (i : j.Id) (n : ℋ ℤ), Ev (j.echo (-n) p ∈ (j.beam i).tube j.G r) := /-impl-/ by
  unfold tubes
  simp only [mem_ofPred]
  rw [Ev.exists_finite]
  exact exists_congr fun i => Ev.exists_iff

lemma Away.limit_notMem {p : ℋ Pt} {x : Pt} {s : Set Pt} (ha : Away s p) (c : Cv p x) :
    x ∉ s := /-impl-/ by
  obtain ⟨r, hr, h⟩ := ha
  intro hx
  exact Ev.const_iff.mp (by
    evt [h, c.ev (Metric.ball_mem_nhds x hr)] with h dlt
    exact (h x hx).not_gt dlt)

lemma Away.echo {p : ℋ Pt} (ha : Away (j.vertices w) p) (n : ℋ ℤ) :
    Away (j.vertices w) (j.echo n p) := /-impl-/ by
  obtain ⟨r, hr, h⟩ := ha
  refine ⟨r, hr, ?_⟩
  evt [h]
  intro y hy
  rw [← j.echo_dist (-n), echo_neg_echo]
  exact h _ ((j.echo_vertices _).mpr hy)

namespace Venue

/-! ### The flight chart -/

lemma patch_mono (v : Venue j) (i : j.Id) (hw : b ≤ w) :
    v.patch i b ⊆ v.patch i w := /-impl-/ image_mono (labels_mono hw)

lemma fly_time (v : Venue j) (i : j.Id) (z : Pt) : v.fly i z 0 = z 0 := /-impl-/
  Axis.fire_time ..

lemma map_time (v : Venue j) (i : j.Id) (p : Pt) : v.map i p 0 = p 0 := /-impl-/ by
  simp [map]

namespace Sound

variable {v : Venue j} (hv : v.Sound)
include hv
local notation "W" => (32 * j.w)
local notation "U" => (uncom j.D.o j.D.b 0)
local notation "M" => (com j.D.o j.D.b 0)

section
variable {x p z : Pt} {ζ : X 3}

-- begin internal

omit hv in
private lemma map_tail' (v : Venue j) (i : j.Id) (p : Pt) :
    X.tail (v.map i p) = (v.sail i).store ((j.beam i).dec p) := by simp [map]

-- end internal

lemma load_store (hx : x ∈ Labels (j.beam i).o W) :
    (v.sail i).load ((v.sail i).store x) = x := /-impl-/
  ((hv.sail i).store _ hx).2.self_of_nhds hx.1

lemma load_mem (hw : w ≤ W) (hζ : ζ ∈ v.patch i w) :
    (v.sail i).load ζ ∈ Labels (j.beam i).o w := /-impl-/ by
  obtain ⟨x, hx, rfl⟩ := hζ
  rwa [hv.load_store (labels_mono hw hx)]

lemma patch_compact (i : j.Id) (hw : w ≤ W) :
    IsCompact (v.patch i w) := /-impl-/
  (labels_compact _ _).image_of_continuousOn fun _ hx =>
    ((hv.sail i).store _ (labels_mono hw hx)).1.continuousAt.continuousWithinAt

lemma patch_interior (hw : w ≤ W) (hb : b < w) :
    v.patch i b ⊆ interior (v.patch i w) := /-impl-/ by
  intro x hx
  have h := hb.le.trans hw
  obtain ⟨c, l⟩ := (hv.sail i).load x (v.patch_mono i h hx)
  refine mem_interior_iff_mem_nhds.mpr ?_
  filter_upwards [l, c.continuousAt.eventually (labels_near hb (hv.load_mem h hx))] with y hy h'
  exact ⟨_, h' hy.1, hy.2⟩

lemma load_reg (hζ : ζ ∈ v.patch i W) : CAt ⊤ (v.sail i).load ζ := /-impl-/
  ((hv.sail i).load _ hζ).1

lemma limit_reg (hζ : ζ ∈ v.patch i W) : CAt ⊤ (v.sail i).limit ζ := /-impl-/
  StageRay.c_head (hv.load_reg hζ)

lemma store_load (hζ : ζ ∈ v.patch i W) : (v.sail i).store ((v.sail i).load ζ) = ζ := /-impl-/
  ((hv.sail i).load _ hζ).2.self_of_nhds.2

-- begin internal

private lemma map_input (hz : X.tail z ∈ v.patch i W) :
    CAt ⊤ (fun y : Pt => ((v.sail i).load (X.tail y), y 0)) z :=
  ((hv.load_reg hz).comp z (f := X.tail) X.contDiff_tail.contDiffAt).prodMk
    (contDiff_apply ..).contDiffAt

-- end internal

lemma fly_reg (hz : X.tail z ∈ v.patch i W) (ht : z 0 ≤ (j.beam i).hi) :
    CAt ⊤ (v.fly i) z := /-impl-/ by
  have h := hv.beam i
  have hx := hv.load_mem le_rfl hz
  exact (hv.map_input hz).thenPost ((h.clear _ hx _ ht).fire_reg (h.launch hx))

lemma fly_tube (hw : w ≤ W) (hz : X.tail z ∈ v.patch i w) (ht : z 0 ≤ (j.beam i).hi) :
    v.fly i z ∈ (j.beam i).tube j.G w := /-impl-/
  Beam.fire_mem (hv.load_mem hw hz) ht

lemma fly_punct (hw : w ≤ W) (hz : X.tail z ∈ v.patch i w) (ht : z 0 ≤ (j.beam i).hi)
    (hne : z 0 ≠ (v.sail i).limit (X.tail z)) :
    v.fly i z ∈ (j.beam i).punct j.G w := /-impl-/
  Beam.fire_punct (hv.load_mem hw hz) ht hne

lemma tube_fly (hw : w ≤ W) (hp : p ∈ (j.beam i).tube j.G w) :
    ∃ z : Pt, X.tail z ∈ v.patch i w ∧ v.fly i z = p := /-impl-/ by
  obtain ⟨_, x, hx, e⟩ := hp
  refine ⟨X.cons (p 0) ((v.sail i).store x), ?_, ?_⟩
  · rw [X.tail_cons]; exact ⟨x, hx, rfl⟩
  · rwa [fly, X.cons_zero, X.tail_cons, hv.load_store (labels_mono hw hx)]

lemma dec_fly (hz : X.tail z ∈ v.patch i W) (ht : z 0 ≤ (j.beam i).hi)
    (hne : z 0 ≠ (v.sail i).limit (X.tail z)) :
    ∀ᶠ y in 𝓝 z, (j.beam i).dec (v.fly i y) = (v.sail i).load (X.tail y) := /-impl-/ by
  have d := ((hv.beam i).decodes _ (hv.load_mem le_rfl hz) _ ht hne).forward
  filter_upwards [(hv.map_input hz).continuousAt.eventually d,
    X.continuous_tail.continuousAt.eventually ((hv.sail i).load _ hz).2] with y h l
  exact h l.1

lemma map_fly (hz : X.tail z ∈ v.patch i W) (ht : z 0 ≤ (j.beam i).hi)
    (hne : z 0 ≠ (v.sail i).limit (X.tail z)) :
    ∀ᶠ y in 𝓝 z, v.map i (v.fly i y) = y := /-impl-/ by
  filter_upwards [hv.dec_fly hz ht hne,
    X.continuous_tail.continuousAt.eventually ((hv.sail i).load _ hz).2] with y h l
  rw [map, h, l.2, fly_time, X.cons_tail]

lemma map_reg (hp : p ∈ (j.beam i).punct j.G W) : CAt ⊤ (v.map i) p := /-impl-/
  StageRay.c_cons (contDiff_apply ..).contDiffAt
    (((hv.beam i).dec_reg hp).thenPost ((hv.sail i).store _ ((hv.beam i).mem hp)).1)

lemma map_patch (hw : w ≤ W) (hp : p ∈ (j.beam i).punct j.G w) :
    X.tail (v.map i p) ∈ v.patch i w := /-impl-/ by
  rw [map_tail']; exact ⟨_, (hv.beam_of hw i).mem hp, rfl⟩

-- begin internal

private lemma dec_back (hp : p ∈ (j.beam i).punct j.G W) :
    ∀ᶠ y in 𝓝 p, Label ((j.beam i).dec y) ∧ (j.beam i).a.fire j.G ((j.beam i).dec y) (y 0) = y := by
  simpa only [(hv.beam i).fire_dec hp] using ((hv.beam i).decoder hp).back

-- end internal

lemma load_map (hp : p ∈ (j.beam i).punct j.G W) :
    ∀ᶠ y in 𝓝 p, (v.sail i).load (X.tail (v.map i y)) = (j.beam i).dec y := /-impl-/ by
  have h := hv.beam i
  filter_upwards [hv.dec_back hp, (h.dec_reg hp).continuousAt.eventually
    ((hv.sail i).store _ (h.mem hp)).2] with y d l
  rw [map_tail']; exact l d.1

lemma fly_map (hp : p ∈ (j.beam i).punct j.G W) :
    ∀ᶠ y in 𝓝 p, v.fly i (v.map i y) = y := /-impl-/ by
  filter_upwards [hv.load_map hp, hv.dec_back hp] with y l d
  rw [fly, l, map_time]; exact d.2

end

-- Public estimates uniformly take `hd`; on some lemmas (marked
-- with an unused-section-variable exception) it's not needed.

variable (hd : j.root.Deck j.D)
include hd

/-!
### Uniform flight estimates

1. Error: sending map near identity, all derivatives. Extend
   sail estimates to the whole chart by compactness. Likewise
   in reverse, staying away from vertices.
2. Geometry: on this beam, time tends to −∞ iff approaching source;
   `ρ` comparable to depth.
3. Thus aligned costs match comoving unit costs, hence also flight unit
   costs (`fly_fits`, `map_fits`).
-/

open Gauge
local notation "Send" => (U ∘ v.fly i)

section
omit hv hd
variable {t : ℋ ℝ}

-- begin internal

private lemma cv_time {p : ℋ Pt} {x : Pt} (h : Cv p x) : Cv (p 0) (x 0) :=
  h.post (continuous_apply _).continuousAt

private lemma not_bot (h : ¬ Follows t atBot) : ∃ a, Ev (a ≤ t) := by
  obtain ⟨a, ha⟩ := not_forall.mp (mt tendsto_atBot.2 h)
  exact ⟨a, (Ev.not_iff.mpr ha).mono fun hn => le_of_not_ge hn⟩

private lemma d_cv (j : Job c) {a : ℝ} (h : Cv t a) :
    Cv (depth j.D.b 0 t) (depth j.D.b 0 a) :=
  h.post (hasDerivAt_depth ..).continuousAt

private lemma gain_dom_lower (j : Job c) {a : ℝ} (h : Cv t a) :
    ordinary.Dom (1 : ℋ ℝ) (Sail.gain j.D t) :=
  Cv.lower_dom ((d_cv j h).rpow_const (.inl (depth_ne _ _ _)))
    (Real.rpow_pos_of_pos (depth_pos ..) _).ne'

-- end internal

include hd

-- begin internal

private lemma dp_zero (ht : Follows t atBot) : Cv (depth j.D.b 0 t) 0 := by
  unfold depth
  simp only [sub_zero]
  exact Real.tendsto_exp_atBot.comp (ht.const_mul_atBot hd.sound.κ_pos)

private lemma wts : Weights j.D.b := hd.sound.weights

private lemma xp : 0 < 0.2 * αs j.D.b 0 := mul_pos (by norm_num) (wts hd 0).1

private lemma cv_rpow {q : ℝ} (ht : Follows t atBot) (hq : 0 < q) :
    Cv ((depth j.D.b 0 t)^q) 0 := by
  simpa only [Real.zero_rpow hq.ne'] using (dp_zero hd ht).rpow_const (.inr hq.le)

private lemma gain_cv (ht : Follows t atBot) : Cv (Sail.gain j.D t) 0 :=
  cv_rpow hd ht (xp hd)

private lemma gain_dom {a : ℝ} (ht : Ev (t ≤ a)) : ordinary.Dom (Sail.gain j.D t) 1 := by
  refine Dom.of_const (C := Sail.gain j.D a) ?_
  evt [ht]
  unfold Sail.gain
  rw [Real.norm_of_nonneg (Real.rpow_pos_of_pos (depth_pos ..) _).le, abs_one, mul_one]
  exact Real.rpow_le_rpow (depth_pos ..).le (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (sub_le_sub_right ht _) hd.sound.κ_pos.le)) (xp hd).le

-- end internal

end

section
open StableAttractors.Extensions
variable {z p : ℋ Pt}

set_option linter.unusedSectionVars false in
lemma send_error (hz : Ev (X.tail z ∈ v.patch i W ∧ z 0 ≤ (j.beam i).hi)) :
    ordinary.Sym ⊤ (U ∘ v.fly i - id) z 1 (Sail.gain j.D (z 0)) := /-impl-/ by
  obtain ⟨hz, hi⟩ := Ev.and_iff.mp hz
  by_cases ht : Follows (z 0) atBot
  · exact (hv.sail i).error z ht hz
  obtain ⟨_, ha⟩ := not_bot ht
  obtain ⟨t, ⟨_, ti⟩, ct⟩ := exists_cv_mem isCompact_Icc (ha.and hi)
  obtain ⟨x, hx, cx⟩ := exists_cv_mem (hv.patch_compact i le_rfl) hz
  have cz : Cv z (X.cons t x) := by
    simpa using ct.xcons cx
  have f := hv.fly_reg (z := X.cons t x) (i := i) (by simpa) (by simpa)
  exact (CvJet.fixed ((f.thenPost (uncom_reg j.D.o j.D.b 0 _)).sub contDiffAt_id) cz).sym.mono
    (gain_dom_lower j ct)

-- begin internal

omit hd in
private lemma tube_lim (hw : w ≤ W) (hp : Ev (p ∈ (j.beam i).tube j.G w))
    (ht : ¬ Follows (p 0) atBot) : ∃ x ∈ (j.beam i).tube j.G w, Cv p x := by
  obtain ⟨a, ha⟩ := not_bot ht
  obtain ⟨x, ⟨hx, _⟩, cx⟩ := exists_cv_mem ((hv.beam_of hw i).tube_compact a) (hp.and ha)
  exact ⟨x, hx, cx⟩

omit hd in
private lemma punct_nv (hw : w ≤ W) {x : Pt} (hp : x ∈ (j.beam i).tube j.G w)
    (hn : x ∉ j.vertices w) : x ∈ (j.beam i).punct j.G w := by
  rcases (hv.beam_of hw i).punct_or hp with h | ⟨h, e⟩
  · exact h
  exact (hn (e ▸ pos_vertices h)).elim

omit hd in
private lemma punct_ev (hw : w ≤ W) (hp : Ev (p ∈ (j.beam i).tube j.G w))
    (ha : Away (j.vertices w) p) : Ev (p ∈ (j.beam i).punct j.G w) := by
  obtain ⟨r, hr, h⟩ := ha
  evt [hp, h]
  apply hv.punct_nv hw hp
  exact fun hm => (hr.trans_le (h p hm)).ne' (dist_self p)

omit hd in
private lemma punct_lim (hw : w ≤ W) (hp : Ev (p ∈ (j.beam i).tube j.G w))
    (ha : Away (j.vertices w) p) (ht : ¬ Follows (p 0) atBot) :
    ∃ x ∈ (j.beam i).punct j.G W, Cv p x := by
  obtain ⟨x, hx, c⟩ := hv.tube_lim hw hp ht
  exact ⟨x, Beam.punct_mono hw (hv.punct_nv hw hx (ha.limit_notMem c)), c⟩

omit hd in
private lemma tube_fly_ev (hw : w ≤ W) (hp : Ev (p ∈ (j.beam i).tube j.G w)) :
    ∃ z : ℋ Pt, Ev (X.tail z ∈ v.patch i w) ∧ Ev (v.fly i z = p) ∧ Ev (z 0 = p 0) := by
  obtain ⟨z, h⟩ := Ev.exists_iff.mp (hp.mono fun hp => hv.tube_fly hw hp)
  obtain ⟨hz, e⟩ := Ev.and_iff.mp h
  exact ⟨z, hz, e, by evt [e]; rw [← e, fly_time]⟩

-- end internal

lemma recv_error (hw : w ≤ W) (hp : Ev (p ∈ (j.beam i).tube j.G w))
    (ha : Away (j.vertices w) p) :
    ordinary.Sym ⊤ (v.map i ∘ M - id) (U p) 1 (Sail.gain j.D (p 0)) := /-impl-/ by
  have reg (y : Pt) (hy : M y ∈ (j.beam i).punct j.G W) : CAt ⊤ (v.map i ∘ M) y :=
    (com_reg _ _ _ y).thenPost (hv.map_reg hy)
  by_cases ht : Follows (p 0) atBot
  · -- Near identity: invert the forward estimate using the flight chart.
    have h : Ev (M (U p) ∈ (j.beam i).punct j.G W) := by
      simpa using (hv.punct_ev hw hp ha).mono fun h => Beam.punct_mono hw h
    refine NearId.inverse (f := Send) ?_ (gain_cv hd ht) (h.mono fun h => reg _ h) ?_
    · exact (hv.sail i).error _ ht (h.mono fun h => hv.map_patch le_rfl h)
    · evt [h]
      filter_upwards [(com_reg _ _ _ _).continuousAt.eventually (hv.fly_map h)] with y hy
      simp [hy]
  obtain ⟨x, hx, c⟩ := hv.punct_lim hw hp ha ht
  have cz := c.post (uncom_reg j.D.o j.D.b 0 _).continuousAt
  exact (CvJet.fixed ((reg (U x) (by simpa)).sub contDiffAt_id) cz).sym.mono
    (gain_dom_lower j (cv_time c))

/-- In the end chamber every tube is in the packed interior strip
vertically. Relative-closure version via `tubes_closed`. -/
lemma packed_tubes {p : Pt} (hp : p ∈ j.tubes W) (hc : p ∈ j.D.cove j.D.tail) :
    Packed j.D (j.D.rel p) ∧ p ∈ j.D.strip ∧
    j.D.v p ∈ Icc (j.D.lo (j.D.θ p) + j.D.ρ p) (j.D.hi (j.D.θ p) - j.D.ρ p) := /-impl-/ by
  obtain ⟨i, n, t⟩ := hp
  have pck := hv.cove i _ ⟨t, (j.echo_cove _).mpr hc⟩
  rw [echo_rel] at pck
  have nn := hd.sound.ρ_nonneg p
  have hs := hc.1.trans hd.sound.tail_lt_one.le
  have l : j.D.lo (j.D.θ p) + j.D.ρ p ≤ j.D.v p := by
    apply le_trans _ pck.2.1
    change _ ≤ (j.D.lower + 1) * j.D.ρ p
    rw [add_mul, one_mul]
    exact add_le_add_left ((wts hd).barrier_le_mul _ le_rfl) _
  have r : j.D.v p ≤ j.D.hi (j.D.θ p) - j.D.ρ p := by
    apply le_trans pck.2.2
    change (j.D.upper - 2) * j.D.ρ p ≤ _
    rw [le_sub_iff_add_le, ← add_one_mul]
    exact (wts hd).mul_le_barrier hs (by linarith only)
  exact ⟨pck, ⟨hc.1, (le_add_of_nonneg_right nn).trans l, r.trans (sub_le_self _ nn)⟩, l, r⟩

-- begin internal

omit hv in
private lemma cove_ev (h : Cv (j.D.rel p) 0) : Ev (p ∈ j.D.cove j.D.tail) := by
  obtain ⟨δ, hδ, m⟩ := hd.sound.cove_ball hd.sound.tail_pos
  exact (Cv.ev h.norm (ge_mem_nhds (by simpa))).mono fun h => interior_subset (m _ h)

private lemma send_cv (hz : Ev (X.tail z ∈ v.patch i W))
    (ht : Follows (z 0) atBot) : Cv (Send z - z) 0 :=
  ((hv.sail i).error z ht hz).val.cv_zero (gain_cv hd ht)

omit hd hv in
private lemma tail_plus {x : X 3} (h : Cv (p - z) 0) (c : Cv (X.tail z) x) :
    Cv (X.tail p) x := by
  simpa using (h.post X.continuous_tail.continuousAt).add c

private lemma uncom_cv (hw : w ≤ W) (hp : Ev (p ∈ (j.beam i).tube j.G w))
    (ht : Follows (p 0) atBot) :
    ∃ x ∈ v.patch i w, Cv (X.tail (U p)) x := by
  obtain ⟨z, hz, e, et⟩ := hv.tube_fly_ev hw hp
  obtain ⟨x, hx, c⟩ := exists_cv_mem (hv.patch_compact i hw) hz
  have h : Follows (z 0) atBot := ht.congr' (show Ev (p 0 = z 0) from et.mono fun h => h.symm)
  refine ⟨x, hx, (tail_plus (hv.send_cv hd (hz.mono fun a => v.patch_mono i hw a) h) c).congr_ev ?_⟩
  evt [e]; simp [e]

omit hv hd in
private lemma rel_dil (x : Pt) : j.D.rel x = dil j.D.b (depth j.D.b 0 (x 0)) (X.tail (U x)) := by
  rw [tail_uncom, dil_dil_inv (depth_pos ..)]
  rfl

-- end internal

lemma early_iff (hp : Ev (p ∈ (j.beam i).tube j.G W)) :
    Follows (p 0) atBot ↔ Cv (j.D.rel p) 0 := /-impl-/ by
  constructor
  · intro ht
    obtain ⟨x, _, c⟩ := hv.uncom_cv hd le_rfl hp ht
    apply tendsto_pi_nhds.mpr; intro k
    simp only [rel_dil, dil_apply, Pi.zero_apply]
    simpa using (cv_rpow hd ht ((wts hd).wt_mem k).1).mul
      (c.post (continuous_apply k).continuousAt)
  · intro hc
    by_contra hn
    obtain ⟨x, hx, c⟩ := hv.tube_lim le_rfl hp hn
    exact hv.avoids i hx (sub_eq_zero.mp (tendsto_nhds_unique
      (c.post j.D.rel_reg.continuous.continuousAt) hc))

-- begin internal

private lemma rho_rel (hp : Ev (p ∈ (j.beam i).tube j.G W)) :
    ∃ a > 0, Cv (j.ρ p / depth j.D.b 0 (p 0)) a := by
  by_cases ht : Follows (p 0) atBot
  · obtain ⟨x, hx, c⟩ := hv.uncom_cv hd le_rfl hp ht
    have pos := (wts hd).rho_pos.mpr
      (hv.packed x (interior_subset (hv.patch i hx))).1
    refine ⟨_, pos, ((c.post X.continuous_tail.continuousAt).post
      (wts hd).rho_reg.continuous.continuousAt).congr_ev ?_⟩
    evt [hp, cove_ev hd ((hv.early_iff hd hp).mp ht)] with hp hc
    have hs := (hv.packed_tubes hd (tube_tubes hp) hc).2.1
    rw [ρ, ite_eq_left hs, Drum.ρ, Drum.θ, rel_dil, tail_dil,
      (wts hd).rho_adil (depth_pos ..).le, mul_div_cancel_left₀ _ (depth_ne _ _ _)]
  · obtain ⟨x, hx, c⟩ := hv.tube_lim le_rfl hp ht
    obtain ⟨a, ha, ca⟩ := j.ρ_cv hd.sound (hv.avoids i hx) c
    exact ⟨_, div_pos ha (depth_pos ..), ca.div (d_cv j (cv_time c)) (depth_ne _ _ _)⟩

-- end internal

lemma ρ_compare (hp : Ev (p ∈ (j.beam i).tube j.G W)) :
    ordinary.Dom (j.ρ p) (depth j.D.b 0 (p 0)) ∧
    ordinary.Dom (depth j.D.b 0 (p 0)) (j.ρ p) := /-impl-/ by
  obtain ⟨a, ha, c⟩ := hv.rho_rel hd hp
  constructor
  · simpa using c.dom.mul_right (depth j.D.b 0 (p 0))
  · simpa using (Cv.lower_dom c ha.ne').mul_right (depth j.D.b 0 (p 0))

lemma early_iff' (hp : Ev (p ∈ (j.beam i).tube j.G W)) :
    Follows (p 0) atBot ↔ Cv (j.ρ p) 0 := /-impl-/ by
  constructor
  · exact fun ht => (hv.ρ_compare hd hp).1.cv_zero (dp_zero hd ht)
  · intro h
    by_contra ht
    obtain ⟨x, hx, c⟩ := hv.tube_lim le_rfl hp ht
    obtain ⟨a, ha, ca⟩ := j.ρ_cv hd.sound (hv.avoids i hx) c
    exact ha.ne' (tendsto_nhds_unique ca h)

-- begin internal

private lemma cost_d (hp : Ev (p ∈ (j.beam i).tube j.G W)) (k : Fin 4) :
    let c : ℋ (Fin 4 → ℝ) := X.cons 1 (fun l => depth j.D.b 0 (p 0) ^ (-wt j.D.b l))
    ordinary.Dom (j.cost p k) (c k) ∧ ordinary.Dom (c k) (j.cost p k) := by
  induction k using Fin.cases with
  | zero => simp [cost_zero, Dom.refl]
  | succ k =>
    obtain ⟨h, g⟩ := hv.ρ_compare hd hp
    have rp : Ev (0 ≤ j.ρ p) := Ev.all (j.ρ_bound hd.sound p).1
    have dp : Ev (0 ≤ depth j.D.b 0 (p 0)) := Ev.all (depth_pos ..).le
    simp only [cost_succ, X.cons_succ]
    exact ⟨h.rpow_comparable g rp dp _, g.rpow_comparable h dp rp _⟩

private lemma uncom_bdd (hp : Ev (p ∈ (j.beam i).tube j.G W)) (k : Fin 3) :
    ordinary.Dom (U p k.succ) 1 := by
  have h : ∃ x, Cv (X.tail (U p)) x := by
    by_cases ht : Follows (p 0) atBot
    · obtain ⟨x, _, c⟩ := hv.uncom_cv hd le_rfl hp ht
      exact ⟨_, c⟩
    · obtain ⟨x, _, c⟩ := hv.tube_lim le_rfl hp ht
      exact ⟨_, (c.post (uncom_reg _ _ _ _).continuousAt).post X.continuous_tail.continuousAt⟩
  exact (h.choose_spec.post (continuous_apply k).continuousAt).dom

private lemma send_drift (hz : Ev (X.tail z ∈ v.patch i W ∧ z 0 ≤ (j.beam i).hi)) :
    ordinary.Drift ⊤ Send z 1 1 :=
  NearId.drift (hv.send_error hd hz) (gain_dom hd (Ev.and_iff.mp hz).2)

private lemma recv_drift (hw : w ≤ W) (hp : Ev (p ∈ (j.beam i).tube j.G w))
    (ha : Away (j.vertices w) p) : ordinary.Drift ⊤ (v.map i ∘ M) (U p) 1 1 :=
  NearId.drift (hv.recv_error hd hw hp ha) (gain_dom hd (hp.mono fun h => h.1))

-- end internal

lemma fly_fits (hz : Ev (X.tail z ∈ v.patch i W ∧ z 0 ≤ (j.beam i).hi)) :
    ordinary.Fits ⊤ (v.fly i) z 1 (j.cost (v.fly i z)) := /-impl-/ by
  have hp := hz.mono fun h => hv.fly_tube le_rfl h.1 h.2
  have u := com_fits j.D.o j.D.b 0 (hv.uncom_bdd hd hp)
  simp only [time_uncom] at u
  simpa [Function.comp_def] using (u.cost_right fun k => (hv.cost_d hd hp k).1).comp
    (f := Send) (hv.send_drift hd hz).fits_one

-- begin internal

private lemma map_drift (hw : w ≤ W) (hp : Ev (p ∈ (j.beam i).tube j.G w))
    (ha : Away (j.vertices w) p) : ordinary.Drift ⊤ (v.map i) p (j.cost p) 1 := by
  have hx := hp.mono fun h => Beam.tube_mono hw h
  have u := (uncom_drift _ _ _ (hv.uncom_bdd hd hx)).cost (fun k => (hv.cost_d hd hx k).2)
  simpa [Function.comp_def] using (hv.recv_drift hd hw hp ha).comp (f := U) u.fits_one

-- end internal

lemma map_fits (hw : w ≤ W) (hp : Ev (p ∈ (j.beam i).tube j.G w))
    (ha : Away (j.vertices w) p) :
    ordinary.Fits ⊤ (v.map i) p (j.cost p) 1 := /-impl-/
  (hv.map_drift hd hw hp ha).fits_one

end

/-! ### Tail filling and separation -/

section
variable {z p : ℋ Pt}

-- begin internal

private lemma far_inside (hw : w ≤ W) (hb : b < w) {q : Pt}
    (hq : X.tail q ∈ v.patch i b) (ht : q 0 < j.tv i - v.half) :
    v.fly i q ∈ interior ((j.beam i).punct j.G w ∩ v.exterior) := by
  have hw' := hb.le.trans hw
  have hq' := v.patch_mono _ hw' hq
  have hx := hv.load_mem le_rfl hq'
  have ht' : q 0 < (v.sail i).load (X.tail q) 0 := by
    have u := (abs_le.mp (labels_time hx)).1
    unfold tv at ht
    linarith only [hv.narrow_half, u, ht]
  have hi := (hv.beam i).lt_hi hx
  have hi' := ht'.trans hi
  have htube := hv.fly_tube le_rfl hq' hi'.le
  rw [interior_inter, mem_inter_iff, hv.interior_exterior_clock hd htube, fly_time]
  refine ⟨(hv.beam_of hw i).punct_interior hb (hv.fly_punct hw' hq hi'.le ht'.ne)
    (by rwa [fly_time]), ?_, lt_of_lt_of_le ?_ (neg_le_abs _)⟩
  · exact hv.stay hd hx hi.le ((hv.beam i).before hx le_rfl) ht'
  · linarith only [ht]

private lemma spread_cv (hw : w ≤ W) (hb : b < w) {x : X 3}
    (hx : x ∈ v.patch i b) (hz : Cv (X.tail z) x) (ht : Follows (z 0) atBot) :
    Ev (M z ∈ interior ((j.beam i).punct j.G w ∩ v.exterior)) := by
  -- Solve in the comoving spatial slice. The sending map there
  -- converges in C¹ to the identity, so we can hit the target.
  obtain ⟨r, h₁, h₂⟩ := exists_between hb
  have hr := h₂.le.trans hw
  have nbd := mem_interior_iff_mem_nhds.mp (hv.patch_interior hr h₁ hx)
  have h (y : ℋ (X 3)) (hy : Cv y x) :
      CvJet 1 (X.tail ∘ Send ∘ X.cons (z 0)) y id x := by
    refine NearId.slice ((hv.sail i).error _ ht ?_) (gain_cv hd ht) hy
    simp only [X.tail_cons]
    exact (hy.ev nbd).mono fun hm => v.patch_mono i hr hm
  obtain ⟨y, cy, e⟩ := CvJet.exists_cv_preimage h (by simp [Function.surjective_id]) hz
  evt [e, cy.ev nbd, ht.ev (eventually_lt_atBot (j.tv i - v.half))] with e hy ht
  have he : Send (X.cons (z 0) y) = z := X.ext_tail (by simp [fly_time]) e
  rw [← he, Function.comp_apply, com_uncom]
  exact hv.far_inside hd hw h₂ (by simpa) (by simpa)

-- end internal

/-- In comoving coordinates, far back the tube covers the smaller
flight patch. -/
lemma com_spread (hw : w ≤ W) (hb : b < w) (hz : Ev (X.tail z ∈ v.patch i b))
    (ht : Follows (z 0) atBot) :
    Ev (M z ∈ interior ((j.beam i).punct j.G w ∩ v.exterior)) := /-impl-/ by
  obtain ⟨x, hx, c⟩ := exists_cv_mem (hv.patch_compact i (hb.le.trans hw)) hz
  exact hv.spread_cv hd hw hb hx c ht

/-- And conversely, the smaller tube lies in the patch. -/
lemma uncom_mem (hw : w ≤ W) (hb : b < w) (hp : Ev (p ∈ (j.beam i).tube j.G b))
    (ht : Follows (p 0) atBot) :
    Ev (X.tail (U p) ∈ v.patch i w) := /-impl-/ by
  obtain ⟨x, hx, c⟩ := hv.uncom_cv hd (hb.le.trans hw) hp ht
  exact c.ev (mem_interior_iff_mem_nhds.mp (hv.patch_interior hw hb hx))

-- begin internal

omit hd hv in
private lemma tail_uecho (n : ℤ) (x : Pt) :
    X.tail (U (j.echo n x)) = dil j.D.b (depth j.D.b 0 (n * j.root.L))⁻¹ (X.tail (U x)) := by
  rw [tail_uncom, tail_uncom, echo_time, echo_tail,
    dil_dil (inv_nonneg.mpr (depth_pos ..).le) (inv_nonneg.mpr (depth_pos ..).le),
    ← mul_inv, ← depth_add j.D.b 0 (x 0) (n * j.root.L), zero_add, depth_mul]

-- end internal

/-- Disjoint patches, even across echo dilations (allow one patch
to be at full width).

Indeed suppose ζ is in the smaller patch, also coming from the
full patch by a dilation. Then take that second ray; after echo
it has limiting comoving position ζ, so by tail filling it
collides with a ray of the first packet. Apply isolation. -/
lemma patch_echo {k : j.Id} {ζ : X 3} (n : ℤ) (hw : w < W)
    (hζ : ζ ∈ v.patch i w)
    (hk : dil j.D.b (depth j.D.b 0 (n * j.root.L)) ζ ∈ v.patch k W) :
    i = k ∧ n = 0 := /-impl-/ by
  obtain ⟨t, ht, _⟩ := exists_follows (l := (atBot : Filter ℝ))
    (Eventually.frequently (Eventually.of_forall (fun _ => True.intro)))
  let q : ℋ Pt := X.cons t (dil j.D.b (depth j.D.b 0 (n * j.root.L)) ζ)
  let r : ℋ Pt := U (j.echo n (v.fly k q))
  have hq : Ev (X.tail q ∈ v.patch k W) := Ev.all (by intro; simpa [q])
  have tq : Follows (q 0) atBot := by simpa [q]
  have tr : Follows (r 0) atBot := by
    simp only [r, time_uncom, echo_time, fly_time]
    exact tendsto_atBot_add_const_right _ _ tq
  have cr : Cv (X.tail r) ζ := by
    simp only [r, tail_uecho]
    have h := tail_plus (hv.send_cv hd hq tq)
      (show Cv (X.tail q) (dil j.D.b (depth j.D.b 0 (n * j.root.L)) ζ) from by simp [q])
    have h' := h.post (dil_reg j.D.b (depth j.D.b 0 (n * j.root.L))⁻¹ _).continuousAt
    rw [dil_inv_dil (depth_pos ..)] at h'
    exact h'
  apply Ev.const_iff.mp
  have spread := hv.spread_cv hd le_rfl hw hζ cr tr
  evt [spread, hq, tq.ev (eventually_le_atBot (j.beam k).hi)] with s hq hi
  simp only [r, com_uncom] at s
  obtain ⟨e, en⟩ := hv.isolated k i n _ (.inl (hv.fly_tube le_rfl hq hi))
    (.inl (Beam.punct_tube (interior_subset s).1))
  exact ⟨e.symm, en⟩

end

/-! ### Local finiteness off the source -/

set_option linter.unusedSectionVars false in
lemma scene_closed (hw : w ≤ W) (i : j.Id) :
    IsClosed ((j.beam i).scene j.G v.T w) := /-impl-/
  (hv.beam_of hw i).tube_closed.union (hv.core_compact i).isClosed

-- begin internal

private lemma scene_bound (hw : w ≤ W) {p : Pt} (hp : p ∈ j.D.punct) (i : j.Id) :
    ∃ a b : ℝ, ∀ᶠ y in 𝓝 p, ∀ n, j.echo n y ∈ (j.beam i).scene j.G v.T w →
      j.echo n y 0 ∈ Icc a b := by
  have pos : 0 < ‖j.D.rel p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp)
  let r := ‖j.D.rel p‖ / 2
  have h : ∀ᶠ t in (atBot : Filter ℝ), ∀ z ∈ (j.beam i).tube j.G w,
      z 0 ≤ t → ‖j.D.rel z‖ < r := by
    refine eventually_of_follows fun t ht => Ev.forall_iff.mpr fun z =>
      Ev.imp_iff.mpr fun hz => Ev.imp_iff.mpr fun hzt => ?_
    have c := (hv.early_iff hd (hz.mono fun h => Beam.tube_mono hw h)).mp
      (tendsto_atBot_mono' _ hzt ht)
    exact c.norm.eventually (gt_mem_nhds (by simpa [r] using pos))
  obtain ⟨t, h⟩ := h.exists
  refine ⟨min t (j.tv i - v.T), max (j.beam i).hi (j.tv i + v.T), ?_⟩
  filter_upwards [j.D.rel_reg.continuous.norm.continuousAt.eventually
    (lt_mem_nhds (half_lt_self pos))] with y hy n hm
  rcases hm with hm | hm
  · refine ⟨min_le_iff.mpr (.inl ?_), le_max_of_le_left hm.1⟩
    by_contra! he
    have lt := h _ hm he.le
    rw [echo_rel] at lt
    exact lt.not_gt hy
  · obtain ⟨l, u⟩ := abs_le.mp (hv.core_time hm)
    exact ⟨min_le_of_right_le (by linarith only [l]), le_max_of_le_right (by linarith only [u])⟩

-- end internal

/-- Every echo meeting a neighborhood already contains the point.
In particular at most one echo meets that neighborhood. -/
lemma scene_local (hw : w ≤ W) {p : Pt} (hp : p ∈ j.D.punct) :
    ∀ᶠ y in 𝓝 p, ∀ i n, j.echo n y ∈ (j.beam i).scene j.G v.T w →
      j.echo n p ∈ (j.beam i).scene j.G v.T w := /-impl-/
  echo_local hd (hv.scene_closed hd hw) (hv.scene_bound hd hw hp)

lemma tube_local (hw : w ≤ W) {p : Pt} (hp : p ∈ j.D.punct) :
    ∀ᶠ y in 𝓝 p, ∀ i n, j.echo n y ∈ (j.beam i).tube j.G w →
      j.echo n p ∈ (j.beam i).tube j.G w := /-impl-/ by
  refine echo_local hd (fun i => (hv.beam_of hw i).tube_closed) fun i => ?_
  obtain ⟨a, b, h⟩ := hv.scene_bound hd hw hp i
  exact ⟨a, b, h.mono fun y hy n h => hy n (.inl h)⟩

lemma tubes_closed (hw : w ≤ W) : closure (j.tubes w) ∩ j.D.punct ⊆ j.tubes w := /-impl-/ by
  rintro p ⟨hp, hn⟩
  obtain ⟨y, hy, i, n, h⟩ := mem_closure_iff_nhds.mp hp _ (hv.tube_local hd hw hn)
  exact ⟨i, n, hy _ _ h⟩

lemma punct_echo_interior {n : ℤ} {p : Pt} (hw : w ≤ W) (hb : b < w)
    (h : j.echo n p ∈ (j.beam i).tube j.G b)
    (hp : p ∈ j.arena) (hn : p ∉ j.vertices b) :
    j.echo n p ∈ interior ((j.beam i).punct j.G w) := /-impl-/ by
  have q := hb.le.trans hw
  have ht := (hv.beam_of q i).time_lt h (subset_closure ((j.echo_arena hd _).mpr hp))
  have pm := hv.punct_nv q h (mt (j.echo_vertices _).mp hn)
  exact (hv.beam_of hw i).punct_interior hb pm ht

lemma tubes_interior (hw : w ≤ W) (hb : b < w) :
    (j.tubes b ∩ j.arena) \ j.vertices b ⊆ interior (j.tubes w) := /-impl-/ by
  rintro p ⟨⟨⟨i, n, h⟩, hp⟩, hn⟩
  exact echo_pull_interior (s := (j.beam i).punct j.G w) (n := -n) (j := j)
    (fun y hy => ⟨i, n, Beam.punct_tube hy⟩)
    (hv.punct_echo_interior hd hw hb h hp hn)

-- begin internal

omit hd in
private lemma same_tube (hw : w ≤ W) {p : Pt} (hp : p ∈ (j.beam i).tube j.G W)
    (ht : p ∈ j.tubes w) : p ∈ (j.beam i).tube j.G w := by
  obtain ⟨k, n, h⟩ := ht
  obtain ⟨rfl, hn⟩ := hv.isolated i k (-n) p (.inl hp) (.inl (Beam.tube_mono hw h))
  rwa [hn, echo_zero] at h

omit hd in
private lemma narrow' {r : ℝ} (h : ∀ w, 0 < w → w ≤ W → r ≤ w) : r ≤ 0 := by
  by_contra! hr
  obtain ⟨w, wp, hw⟩ := exists_between (lt_min hr (show 0 < W by linarith only [hv.pos]))
  exact (h w wp (lt_min_iff.mp hw).2.le).not_gt (lt_min_iff.mp hw).1

omit hd in
private lemma thin_node {p : Pt} (hp : p ∈ (j.beam i).tube j.G W)
    (hn : p ∉ (j.beam i).punct j.G W)
    (ht : ∀ w, 0 < w → w ≤ W → p ∈ j.tubes w) : p ∈ j.nodes := by
  have e := ((hv.beam i).punct_or hp).resolve_left hn
  rw [← e.2]
  refine pos_vertices (hv.narrow' fun w wp hw => ?_)
  exact (((hv.beam_of hw i).punct_or (hv.same_tube hw hp (ht w wp hw))).resolve_left
    (fun h => hn (Beam.punct_mono hw h))).1

-- end internal

set_option linter.unusedSectionVars false in
lemma tubes_zero {p : Pt} (hp : ∀ w > 0, p ∈ j.tubes w) : p ∈ j.lines := /-impl-/ by
  have hw0 : 0 < W := by linarith only [hv.pos]
  obtain ⟨i, n, h⟩ := hp _ hw0
  apply (j.echo_tubes (-n)).mp
  by_cases hn : j.echo (-n) p ∈ (j.beam i).punct j.G W
  · refine tube_tubes (((hv.beam i).tube_iff hn hw0.le).mpr ⟨((hv.beam i).mem hn).1,
      hv.narrow' fun w wp hw => ?_⟩)
    exact (((hv.beam i).tube_iff hn hw).mp
      (hv.same_tube hw h ((j.echo_tubes _).mpr (hp w wp)))).2
  · exact hv.vertices_tubes hw0.le (hv.thin_node h hn fun w wp _ =>
      (j.echo_tubes _).mpr (hp w wp))

-- begin internal

omit hd in
private lemma posCont (i : j.Id) :
    ContinuousOn (j.beam i).a.pos (Metric.closedBall (j.tv i) W) := fun t ht =>
  ((hv.beam i).axis t ht).pos_reg.continuousAt.continuousWithinAt

-- end internal

set_option linter.unusedSectionVars false in
lemma exterior_away {p : ℋ Pt} (hp : Ev (p ∈ v.exterior)) :
    Away (j.vertices W) p := /-impl-/ by
  by_contra hn
  obtain ⟨i, n, t, ht, c⟩ := near_vertices hn hv.posCont
  have hb := hv.vertices_boxes (pos_vertices ht)
  have h := c.ev ((hv.boxes_open (by linarith only [hv.half_pos])).mem_nhds hb)
  apply Ev.const_iff.mp
  evt [hp, h]
  exact hp.2 ((j.echo_boxes _).mp h)

set_option linter.unusedSectionVars false in
lemma cusp_away {p : ℋ Pt} (hp : Cv (j.D.rel p) 0) : Away (j.vertices W) p := /-impl-/ by
  by_contra hn
  obtain ⟨i, n, t, ht, c⟩ := near_vertices hn hv.posCont
  have hc := c.post j.D.rel_reg.continuous.continuousAt
  simp only [echo_rel] at hc
  exact hv.avoids i ((hv.beam i).pos_mem ht) (sub_eq_zero.mp (tendsto_nhds_unique hc hp))

/-!
### Optic points

Two ways into the optic regime: tubes inside exterior; or, given outer,
lying in all thin tubes (vertices avoided by a limiting argument).
In this regime we have tame phase estimates by composing through
the flight chart.
-/

variable {p : ℋ Pt} {n : ℋ ℤ}

-- begin internal

omit hd in
private lemma w_ok : j.w ≤ W := by linarith only [hv.pos]

-- end internal

lemma optic_of_thin (hp : j.Outer p) (ht : ∀ w > 0, Ev (p ∈ j.tubes w)) :
    j.Optic p := /-impl-/ by
  refine ⟨hp, Away.mono ?_ (vertices_mono hv.w_ok), ht _ hv.pos⟩
  by_contra hn
  obtain ⟨i, n, t, hu, c⟩ := near_vertices hn hv.posCont
  apply (hp.2.echo n).limit_notMem c
  have h := (hv.beam i).pos_mem hu
  apply hv.thin_node h ((hv.beam i).noVertex _ hu)
  intro w wp hw
  exact hv.tubes_closed hd hw ⟨c.mem_closed isClosed_closure
    ((ht w wp).mono fun h => subset_closure ((j.echo_tubes _).mpr h)), hv.avoids i h⟩

lemma optic_of_exterior (hp : Ev (p ∈ v.exterior ∩ j.tubes j.w)) :
    j.Optic p := /-impl-/ by
  have ha := Away.mono (hv.exterior_away hd (hp.mono fun h => h.1)) (vertices_mono hv.w_ok)
  exact ⟨⟨hp.mono fun h => h.1.1, Away.mono ha (vertices_mono hv.pos.le)⟩,
    ha, hp.mono fun h => h.2⟩

-- begin internal

omit hd hv in
private lemma echo_fits' (p : ℋ Pt) (n : ℋ ℤ) :
    ordinary.Fits ⊤ (j.echo n) p (j.cost p) (j.cost (j.echo n p)) := by
  simp only [echo_cost]
  exact Fits.id.add (Fits.const _)

private lemma dec_est (hw : w ≤ W) (hp : Ev (p ∈ (j.beam i).tube j.G w))
    (ha : Away (j.vertices w) p) : ordinary.Sym ⊤ (j.beam i).dec p (j.cost p) 1 := by
  have hx := (hv.punct_ev hw hp ha).mono fun h => Beam.punct_mono hw h
  obtain ⟨x, hm, c⟩ := exists_cv_mem (hv.patch_compact i le_rfl)
    (hx.mono fun h => hv.map_patch le_rfl h)
  have f : ordinary.Drift ⊤ (X.tail ∘ v.map i) p (j.cost p) 1 :=
    (hv.map_drift hd hw hp ha).clm (X.tailL 3)
  exact (f.post_smooth_cv c (hv.load_reg hm)).congr
    (hx.mono fun h => (hv.load_map h).mono fun _ e => e.symm)

-- end internal

lemma dec_sym (hw : w ≤ W) (hp : Ev (j.echo (-n) p ∈ (j.beam i).tube j.G w))
    (ha : Away (j.vertices w) p) :
    ordinary.Sym ⊤ ((j.beam i).dec ∘ j.echo (-n)) p (j.cost p) 1 := /-impl-/
  (hv.dec_est hd hw hp (ha.echo _)).comp (f := j.echo (-n)) (echo_fits' _ _)

lemma phase_sym (ho : j.Optic p) (hp : Ev (j.echo (-n) p ∈ (j.beam i).tube j.G j.w)) :
    ordinary.Sym ⊤ ((j.beam i).phase ∘ j.echo (-n)) p (j.cost p) 1 := /-impl-/
  (hv.dec_sym hd hv.w_ok hp ho.2.1).apply 0

/-! ### Longitudinal phase -/

variable {z : ℋ Pt}

-- begin internal

omit hd hv in
private lemma tail_compare {a : ℋ ℝ} {f : Pt → Pt} {x : X 3} {g : X 3 → ℝ}
    (he : ordinary.Sym ⊤ (f - id) z 1 a) (ha : Cv a 0) (cx : Cv (X.tail z) x)
    (hg : CAt ⊤ g x) :
    ordinary.Sym ⊤ (fun y => g (X.tail (f y)) - g (X.tail y)) z 1 a := by
  have cf : Cv (X.tail (f z)) x := tail_plus (he.val.cv_zero ha) cx
  have h : ordinary.Sym ⊤ (fun y => X.tail (f y) - X.tail y) z 1 a := by
    simpa using he.clm (X.tailL 3)
  have t : ordinary.Drift ⊤ id z 1 1 := Drift.id
  exact h.compare_cv ((NearId.drift he ha.dom).clm (X.tailL 3)) (t.clm (X.tailL 3)) cf cx hg

private lemma far_away (hp : Ev (p ∈ (j.beam i).tube j.G W)) (ht : Follows (p 0) atBot) :
    Away (j.vertices W) p := hv.cusp_away hd ((hv.early_iff hd hp).mp ht)

-- end internal

/-- Past limit of phase in comoving coordinates, including decay
for the error, all derivatives. Compare by smoothness of limiting
phase and recovery as the actual phase read via flight coordinates. -/
lemma early_phase (hp : Ev (p ∈ (j.beam i).tube j.G W)) (ht : Follows (p 0) atBot) :
    ordinary.Sym ⊤ ((j.beam i).phase ∘ M - (v.sail i).limit ∘ X.tail) (U p) 1
      (Sail.gain j.D (p 0)) := /-impl-/ by
  obtain ⟨x, hx, c⟩ := hv.uncom_cv hd le_rfl hp ht
  have ha := hv.far_away hd hp ht
  refine (tail_compare (hv.recv_error hd le_rfl hp ha) (gain_cv hd ht) c
    (hv.limit_reg hx)).congr ?_
  evt [hv.punct_ev le_rfl hp ha] with hp
  have cm : Tendsto M (𝓝 (U p)) (𝓝 p) := by
    simpa using (com_reg j.D.o j.D.b 0 (U p)).continuousAt.tendsto
  filter_upwards [cm.eventually (hv.load_map hp)] with y hy
  simp only [Pi.sub_apply, Function.comp_apply, Beam.phase, Sail.limit, hy]

-- begin internal

omit hv hd in
private lemma chain_d {y : Pt} {f : Pt → ℝ} {g : X 3 → ℝ}
    (hf : DifferentiableAt ℝ f (M y)) (hg : DifferentiableAt ℝ g (X.tail y)) :
    pd 1 (f ∘ M - g ∘ X.tail) y =
      depth j.D.b 0 (y 0) * pd 1 f (M y) - pd 0 g (X.tail y) := by
  have hm := (com_reg j.D.o j.D.b 0 y).diff le_top
  have hM : pd 1 M y = depth j.D.b 0 (y 0) • axis Pt 1 := by
    refine (pd_com_succ j.D.o j.D.b 0 y 0).trans ?_
    simp [axis_pi, ← Pi.single_smul]
  have ht := (X.tailL 3).differentiableAt (x := y)
  have hT : pd 1 X.tail y = axis (X 3) 0 := by
    change pd 1 (X.tailL 3) y = _
    rw [pd_of 1 (X.tailL 3).hasFDerivAt, X.tailL_apply, axis_pi, axis_pi]
    ext k; fin_cases k <;> rfl
  refine (pd_sub 1 (hf.comp y hm) (hg.comp y ht)).trans ?_
  simp only [Function.comp_def]
  rw [pd_chain 1 hf hm, pd_chain 1 hg ht, hM, hT, map_smul]
  rfl

private lemma early_pd (hp : Ev (p ∈ (j.beam i).tube j.G W)) (ht : Follows (p 0) atBot) :
    ordinary.Sym ⊤ (fun y => depth j.D.b 0 (y 0) * pd 1 (j.beam i).phase (M y) -
      pd 0 (v.sail i).limit (X.tail y)) (U p) 1 (Sail.gain j.D (p 0)) := by
  obtain ⟨x, hx, c⟩ := hv.uncom_cv hd le_rfl hp ht
  have hr : Ev (CAt 1 (v.sail i).limit (X.tail (U p))) :=
    c.ev (((hv.limit_reg hx).lower le_top).ev (by simp))
  have h := (hv.early_phase hd hp ht).pd 1 (l := ⊤) le_top
  simp only [Pi.one_apply, mul_one] at h
  refine h.congr ?_
  evt [hv.punct_ev le_rfl hp (hv.far_away hd hp ht), hr] with hp hr
  have ff : CAt 1 (j.beam i).phase (M (U p)) := by
    rw [com_uncom]
    exact ((hv.beam i).phase_reg hp).lower le_top
  filter_upwards [(com_reg _ _ _ _).continuousAt.eventually (ff.ev (by simp)),
    X.continuous_tail.continuousAt.eventually (hr.ev (by simp))] with y hf hg
  exact (chain_d hf.diff1 hg.diff1).symm

private lemma cost_gain (hp : Ev (p ∈ (j.beam i).tube j.G W)) (ht : Follows (p 0) atBot)
    {k : Fin 4} (hk : k ≠ 1) :
    ordinary.Dom (depth j.D.b 0 (p 0) * j.cost p k) (Sail.gain j.D (p 0)) := by
  have h {r : ℝ} (hr : -0.1 ≤ r) :
      ordinary.Dom (depth j.D.b 0 (p 0) * depth j.D.b 0 (p 0) ^ r) (Sail.gain j.D (p 0)) := by
    refine Dom.of_le ?_
    evt [(dp_zero hd ht).ev (ge_mem_nhds zero_lt_one)] with hd'
    have pos := depth_pos j.D.b 0 (p 0)
    unfold Sail.gain
    have e := Real.rpow_add pos 1 r
    rw [Real.rpow_one] at e
    rw [← e,
      Real.norm_of_nonneg (Real.rpow_nonneg pos.le _)]
    apply le_trans _ (le_abs_self _)
    exact Real.rpow_le_rpow_of_exponent_ge pos hd' (by linarith only [hr, (wts hd 0).2])
  induction k using Fin.cases with
  | zero => simpa [cost_zero] using h (r := 0) (by norm_num)
  | succ k =>
    refine ((hv.cost_d hd hp k.succ).1.mul_left _).trans (h ?_)
    induction k using Fin.cases with
    | zero => exact (hk rfl).elim
    | succ k => rw [wt_succ]; linarith only [(wts hd k).2]

-- end internal

/-- Depth times phase gradient, along the ray.
For the longitudinal component, differentiate `early_phase` and
compose with `Send`; we can replace the moving comoving point in
the limiting phase derivative by the frozen one, within the same
error. Other components already small by the costs. -/
lemma fly_phase (hz : Ev (X.tail z ∈ v.patch i W)) (ht : Follows (z 0) atBot) :
    ordinary.Sym ⊤ (fun y =>
      depth j.D.b 0 (y 0) • ER.grad4 (j.beam i).phase (v.fly i y) -
        pd 0 (v.sail i).limit (X.tail y) • axis Pt 1) z 1 (Sail.gain j.D (z 0)) := /-impl-/ by
  have h := hz.and (ht.ev (eventually_le_atBot (j.beam i).hi))
  have hp := h.mono fun h => hv.fly_tube le_rfl h.1 h.2
  have tp : Follows (v.fly i z 0) atBot := by simpa only [fly_time]
  apply Sym.pi
  intro k
  by_cases hk : k = 1
  · subst k
    have a := (hv.early_pd hd hp tp).comp (f := Send) (hv.send_drift hd h).fits_one
    simp only [Function.comp_def, time_uncom, fly_time, com_uncom] at a
    obtain ⟨x, hx, c⟩ := exists_cv_mem (hv.patch_compact i le_rfl) hz
    have b := tail_compare (hv.send_error hd h) (gain_cv hd ht) c
      ((hv.limit_reg hx).pd 0 le_top)
    simpa [ER.grad4, axis_pi] using a.add b
  · have q : ordinary.Sym ⊤ (j.beam i).phase (v.fly i z) (j.cost (v.fly i z)) 1 :=
      (hv.dec_est hd le_rfl hp (hv.far_away hd hp tp)).apply 0
    have a := (q.pd k (l := ⊤) le_top).comp (f := v.fly i) (hv.fly_fits hd h)
    have sd : ordinary.Sym ⊤ (fun y => depth j.D.b 0 (y 0)) z 1 (depth j.D.b 0 (z 0)) := by
      simpa using ((sym_depth_first ordinary j.D.b 0 z 1).cost (c' := 1)
        (fun _ => Dom.const _))
    simp only [one_mul] at a
    have cg := hv.cost_gain hd hp tp hk
    simp only [fly_time] at cg
    simpa [Function.comp_def, ER.grad4, axis_pi, hk] using (sd.mul a).mono cg

-- begin internal

private lemma lower_rep (hp : Ev (p ∈ (j.beam i).tube j.G W)) (ht : Follows (p 0) atBot) :
    ordinary.Dom (1 : ℋ ℝ) (j.ρ p * pd 1 (j.beam i).phase p) ∧
      Ev (0 < pd 1 (j.beam i).phase p) := by
  obtain ⟨x, hx, c⟩ := hv.uncom_cv hd le_rfl hp ht
  have q := (hv.early_pd hd hp ht).val.cv_zero (gain_cv hd ht)
  have lim : Cv (depth j.D.b 0 (p 0) * pd 1 (j.beam i).phase p) (pd 0 (v.sail i).limit x) := by
    simpa using q.add (c.post (((hv.limit_reg hx).pd (l := ⊤) 0 le_top).continuousAt))
  have pos := (hv.sail i).positive _ hx
  refine ⟨(Cv.lower_dom lim pos.ne').trans ((hv.ρ_compare hd hp).2.mul_right _), ?_⟩
  evt [lim.ev (lt_mem_nhds pos)] with h
  exact pos_of_mul_pos_right h (depth_pos ..).le

omit hv hd in
private lemma echo_pd (f : Pt → ℝ) (n : ℤ) (k : Fin 4) (p : Pt) :
    pd k (f ∘ j.echo n) p = pd k f (j.echo n p) := congrFun (grad4_echo f p) k

-- end internal

/-- Near source, positive longitudinal derivative, size at least
the inverse radial scale up to constants. -/
lemma phase_lower (hp : Ev (j.echo (-n) p ∈ (j.beam i).tube j.G W)) (hc : Cv (j.D.rel p) 0) :
    ordinary.Dom (1 : ℋ ℝ) (j.ρ p * pd 1 ((j.beam i).phase ∘ j.echo (-n)) p) ∧
      Ev (0 < pd 1 ((j.beam i).phase ∘ j.echo (-n)) p) := /-impl-/ by
  have ht := (hv.early_iff hd hp).mpr (by simpa only [echo_rel])
  simpa only [echo_pd, echo_ρ] using (hv.lower_rep hd hp ht)

-- begin internal

private lemma nonzero_rep (hp : Ev (p ∈ (j.beam i).tube j.G j.w))
    (ha : Away (j.vertices j.w) p) :
    ∃ k : Fin 3, ordinary.Dom (1 : ℋ ℝ) (j.ρ p * pd k.succ (j.beam i).phase p) := by
  by_cases ht : Follows (p 0) atBot
  · exact ⟨0, (hv.lower_rep hd (hp.mono fun h => Beam.tube_mono hv.w_ok h) ht).1⟩
  obtain ⟨x, hx, c⟩ := hv.punct_lim hv.w_ok hp ha ht
  obtain ⟨a, apos, ca⟩ := j.ρ_cv hd.sound (hv.avoids i (Beam.punct_tube hx)) c
  obtain ⟨reg, null, neg⟩ := ((hv.beam i).eikonal hx).self_of_nhds
  have tm := ((hv.beam i).metric (Beam.punct_tube hx)).self_of_nhds.eventually_temporal.self_of_nhds
  obtain ⟨k, hk⟩ := Function.ne_iff.mp ((Ray.radicand_zero_pos tm).mp
    (Ray.radicand_tail_pos tm (null.trans neg_zero.symm) neg.ne))
  exact ⟨k, Cv.lower_dom (ca.mul (c.post (reg.pd (l := ⊤) k.succ le_top).continuousAt))
    (mul_ne_zero apos.ne' hk)⟩

-- end internal

/-- In the optic regime we still have that absolute lower bound
for some spatial derivative (away from source use eikonal and
strict sign of the raised time component). -/
lemma phase_spatial (ho : j.Optic p) (hp : Ev (j.echo (-n) p ∈ (j.beam i).tube j.G j.w)) :
    ∃ k : Fin 3,
      ordinary.Dom (1 : ℋ ℝ) (j.ρ p * pd k.succ ((j.beam i).phase ∘ j.echo (-n)) p) := /-impl-/ by
  obtain ⟨k, hk⟩ := hv.nonzero_rep hd hp (ho.2.1.echo _)
  exact ⟨k, by simpa only [echo_pd (k := k.succ), echo_ρ] using hk⟩

lemma phase_nonzero (ho : j.Optic p) (hp : Ev (j.echo (-n) p ∈ (j.beam i).tube j.G j.w)) :
    ordinary.Dom (1 : ℋ ℝ) (j.ρ p * ‖ER.grad4 ((j.beam i).phase ∘ j.echo (-n)) p‖) := /-impl-/ by
  obtain ⟨k, hk⟩ := hv.phase_spatial hd ho hp
  refine hk.mono ?_
  evt []
  rw [abs_mul, abs_mul, abs_norm]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm
    (ER.grad4 ((j.beam i).phase ∘ j.echo (-n)) p) k.succ) (abs_nonneg _)

end Sound
end Venue

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job
