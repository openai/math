module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.PinnedWorld
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PBH.Inlet
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Window
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Barrier
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.BasicReal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Harbor
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondPinnedBase
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.WorldAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.Barrier
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveCoeffAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Estimate

/-!
# Source windows

Supporting roles for the M6 argument of [V].
The action here is on and **below** the low graph `v = lo` near the source.
This can be accessed by regularity from strictly below; see
`Room.dense_below_bay`. And there is shielding: outflow barriers
give short-time forward uniqueness below the graph (near the source).

* `Excised`: the property that the hypothetical dual only sees data
  in any such window. This will be the middle term in the proof of activity.
* `Runway.unique`: finite propagation for waves on such regions and
  others with outflow (e.g., a moving graph with a notch).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Topology
open Cyl Wedge Focus Aug ER
open scoped Accelerate FastAdditive

variable {c : Source.Config} {j : Job c}

/-! ## Geometry of an observation window below the barrier -/

/-- Time-independent part of the core. -/
def underLo (j : Job c) (r : ℝ) : Set (X 3) :=
  {y | dist y focus < r ∧ (y - j.D.o) 0 ≤ j.D.lo (y - j.D.o).tail}

def below (j : Job c) (r : ℝ) (I : Set ℝ) : Set (X 4) :=
  {x | x 0 ∈ I ∧ x.tail ∈ underLo j r}

/-- Room for a window: a radius small enough that we're safely in the cove. -/
structure Room (j : Job c) (r : ℝ) : Prop extends j.D.Sound where
  pos : 0 < r
  le_pi : r ≤ Real.pi
  cove {x : X 4} : dist x.tail focus < r → x ∈ j.D.cove j.D.tail

section
variable {r r' : ℝ} {I : Set ℝ}

lemma underLo_mono (le : r ≤ r') : underLo j r ⊆ underLo j r' :=
  fun _ hx => ⟨hx.1.trans_le le, hx.2⟩

namespace Room
variable (h : Room j r)
include h

lemma smaller (hr : 0 < r') (hr' : r' ≤ r) : Room j r' :=
  ⟨h.toSound, hr, hr'.trans h.le_pi, fun hh => h.cove (hh.trans_le hr')⟩

lemma center_mem : focus ∈ underLo j r := by simp [underLo, h.pos, h.center]

variable {x : X 4}

lemma underLo_core (hx : dist x.tail focus < r) :
    x.tail ∈ underLo j r ↔ x ∈ j.D.core := by
  rw [h.core_on_cove (h.cove_mono (by linarith only [h.tail_pos]) (h.cove hx))]
  exact and_iff_right hx

lemma core (hx : x.tail ∈ underLo j r) : x ∈ j.D.core := (h.underLo_core hx.1).mp hx

lemma domain (hx : x.tail ∈ underLo j r) : x ∈ j.base.D := h.core_subset_wedge (h.core hx)

lemma slice {y : X 3} (hy : y ∈ underLo j r) (t : ℝ) : y ∈ j.base.slice t :=
  h.domain (x := X.cons t y) (by simpa)

/-- Approach even the closed edge by interior points strictly below. -/
lemma dense_below_bay (ht : x 0 ∈ closure (interior I)) (hx : x.tail ∈ underLo j r) :
    x ∈ closure (interior (below j r I ∩ PBH.bay j.D)) := by
  -- First dip strictly below the low graph at fixed time.
  let U := {z : X 4 | dist z.tail focus < r}
  have hu : IsOpen U := Metric.isOpen_ball.preimage X.continuous_tail
  have hv := hu.inter (PBH.bay_open h.toSound)
  have hw := hv.inter (isOpen_interior (s := I) |>.preimage (continuous_apply (0 : Fin 4)))
  refine closure_minimal ?_ isClosed_closure
    (hu.inter_closure ⟨hx.1, PBH.bay_limit (D := j.D) hx.2⟩)
  rintro y ⟨hy, he, hb⟩
  -- Now move time into the interior.
  have hc : y ∈ closure {z : X 4 | z 0 ∈ interior I} :=
    (isOpenMap_eval _).preimage_closure_subset_closure_preimage
      (show y 0 ∈ closure (interior I) from he.symm ▸ ht)
  refine closure_mono (interior_maximal ?_ hw) (hv.inter_closure ⟨⟨hy, hb⟩, hc⟩)
  rintro z ⟨⟨hu, hb⟩, ht⟩
  exact ⟨⟨interior_subset ht, hu, le_of_lt hb⟩, hb⟩

lemma dense_below (ht : x 0 ∈ closure (interior I)) (hx : x.tail ∈ underLo j r) :
    x ∈ closure (interior (below j r I)) :=
  closure_mono (interior_mono inter_subset_left) (h.dense_below_bay ht hx)

lemma dense {y : X 3} (hy : y ∈ underLo j r) : y ∈ closure (interior (underLo j r)) := by
  have hx := h.dense_below (I := univ) (x := X.cons 0 y) (by simp) (by simpa)
  rw [← X.tail_cons 0 y]
  refine closure_mono ?_ (mem_closure_image X.continuous_tail.continuousAt hx)
  have ho : IsOpenMap (X.tail : X 4 → X 3) :=
    isOpenMap_snd.comp (X.consEquiv 3).symm.toContinuousLinearEquiv.isOpenMap
  exact (ho.image_interior_subset _).trans (interior_mono (image_subset_iff.mpr fun _ hm => hm.2))

end Room

lemma room_exists (h : j.D.Sound) : ∃ r, Room j r := by
  obtain ⟨r, hr, hc⟩ := h.cove_ball h.tail_pos
  refine ⟨min r Real.pi, h, lt_min hr Real.pi_pos, min_le_right .., fun {x} hx => ?_⟩
  apply interior_subset (hc x ?_)
  simpa [Drum.rel, h.center, dist_eq_norm] using (lt_min_iff.mp hx).1.le

end

namespace Mirage

/-- Dual on moderate tests ignores changes off any observation window.
Here the test itself is taken invisible on the window. -/
def Excised {K : Scale} {p : ℋ (Play c)} (D : Shade j K p) :=
  ∀ {r : ℝ}, Room j r → ∀ {x : ℋ (State c)}, Test K (workHi c) x →
    Ev (x.decode.Agree (underLo j r) 0) → ∀ t : ℝ, K.Negl (D.ℓ t x)

/-! ## The core is protected locally -/

variable {r : ℝ}

/-- Where the moving cut has depth exactly `tail`, membership at that time
(locally) requires being below the low graph. -/
private lemma cut_low {x : X 4} {τ} (h : Room j r) (hx : dist x.tail focus < r)
    (he : depth j.D.b τ (x 0) = j.D.tail) (hc : x ∈ j.D.cut τ) :
    x.tail ∈ underLo j r := by
  have hv := h.cove hx
  have hl := hc.2 (h.cove_rel (h.cove_mono (by linarith only [h.tail_pos]) hv))
  beta_reduce at hl
  rw [h.moving_eq he.le, he, j.D.graph_step_lo _ h.tail_pos hv.1] at hl
  exact ⟨hx, hl⟩

lemma set_depth {D : Drum} (h : D.Sound) (s : ℝ) {d} (hd : 0 < d) :
    ∃ τ, Wedge.depth D.b τ s = d :=
  ⟨s - Real.log d / D.b.κ, by
    rw [Wedge.depth, sub_sub_cancel, mul_div_cancel₀ _ h.κ_pos.ne', Real.exp_log hd]⟩

/-- Near the source the static core can borrow the barrier of a moving cut
at depth `tail`. -/
lemma core_barrier (h : Room j r) {x : X 4} (hx : dist x.tail focus < r)
    (hf : x ∈ frontier j.D.core) {δ m} (hd : 0 < δ) (hg : j.D.GuardsAt δ m x) :
    Barrier j.D.core m x := by
  obtain ⟨τ, he⟩ := set_depth h.toSound (x 0) h.tail_pos
  have hs := h.core_subset_cut τ
  refine (hg.barrier_cut h.toSound hd he.le ⟨closure_mono hs hf.1, fun hi => ?_⟩).smaller hs
  -- If the cut has x in its interior, so does the core: membership is
  -- time-independent locally, and we can freeze time to use cut_low.
  apply hf.2
  rw [mem_interior_iff_mem_nhds] at hi ⊢
  have ht : Tendsto (fun y : X 4 => X.cons (x 0) y.tail) (𝓝 x) (𝓝 x) := by
    conv_rhs => rw [← X.cons_tail x]
    change ContinuousAt _ x
    fun_prop
  filter_upwards [ht.eventually hi,
    X.continuous_tail.continuousAt (Metric.isOpen_ball.mem_nhds hx)] with y hc hy
  change dist y.tail focus < r at hy
  exact (h.underLo_core hy).mp (by simpa using cut_low h (by simpa) (by simpa) hc)

/-! ## Forward uniqueness -/

/-- The deterministic geometrical situation used for propagation. -/
structure Runway (j : Job c) (q : Play c) : Prop where
  host : q.Host
  stage : q.toStage = j.base.toStage
  guards : j.D.Guards q.aligned j.D.wedge
  sturdy : ∃ δ, j.D.Sturdy δ

lemma runway [c.Ready] {v : j.Venue} {K : Scale} {p : ℋ (Play c)} (h : World v K p) :
    Ev (Runway j p) := by
  evt [h.refl.guards, h.host, h.stage] with hg hh he
  exact ⟨hh, he, hg, h.deck.nest.sturdy⟩

/-- Solving the homogeneous wave equation (pointwise). -/
structure Natural (B : Wave.LinearEq IdS) (u : Tensor ℂ) (x : X 4) : Prop where
  reg : CAt 2 u x
  wave : pds [0, 0] u x = (B x).acc u x

section
variable {B : Wave.LinearEq IdS} {u v : Tensor ℂ} {x : X 4} {a b : ℝ} {S : Set (X 4)}

lemma Natural.sub (hu : Natural B u x) (hv : Natural B v x) :
    Natural B (u - v) x := by
  refine ⟨hu.reg.sub hv.reg, ?_⟩
  rw [(B x).acc_sub hu.reg hv.reg, ← hu.wave, ← hv.wave]
  exact pds_sub [0, 0] hu.reg hv.reg

open Wave.Energy
variable [c.Ready] {q : Play c}

namespace Runway
variable (h : Runway j q)
include h

omit [c.Ready] in
lemma sound : j.D.Sound := h.sturdy.elim fun _ hs => hs.toSound

omit [c.Ready] in
lemma dom (hw : x ∈ j.D.wedge) : x ∈ q.D := by rw [h.stage]; exact hw

/-- Forward uniqueness inside a drum set S with outflow barriers for this
guarded geometry. Localized further to R (e.g., speed cone), relatively
open in the slab. We may check escape for R using any metric agreeing on
the part of its closure in S. -/
theorem unique {R : Set (X 4)} {g : X 4 → Mat 4}
    (hab : a < b)
    (hs : j.D.DrumSet S) (hw : S ⊆ j.D.wedge)
    (hr : R ⊆ Wave.slab (Icc a b)) (ho : ∀ z ∈ R, R ∈ 𝓝[Wave.slab (Icc a b)] z)
    (he : Escapes g 1 R)
    (hg : EqOn g (fun z => (q.alignedEqn.prin z).metric) (S ∩ closure R))
    (hb : ∀ z ∈ frontier S ∩ closure R, ∀ {δ m}, 0 < δ → j.D.GuardsAt δ m z → Barrier S m z)
    (hu : ∀ z ∈ S ∩ closure R, Natural q.alignedEqn u z)
    (hi : ∀ z ∈ S ∩ R, z 0 = a → u z = 0 ∧ pd 0 u z = 0)
    (hx : x ∈ S ∩ R) : u x = 0 ∧ pd 0 u x = 0 := by
  -- Window geometry
  obtain ⟨_, hd⟩ := h.sturdy
  have hc := hd.closed hs
  let U := interior S ∩ R
  have window : Wave.Energy.Window (Icc a b) U := by
    have := Harbor.window (a := a) (b := b) hc (fun _ hz => h.host.stage.small (h.dom (hw hz)))
    have hit := this.inter fun z (hz : _ ∧ z ∈ R) => nhdsWithin_mono z this.sub (ho z hz.2)
    rwa [inter_assoc, inter_eq_self_of_subset_right hr] at hit
  have hx' : x ∈ closure U := by
    have : (𝓝[interior S ∩ Wave.slab (Icc a b)] x).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot,
        Harbor.closure_window hc ⟨_, hd.pos, hd.hCones hs⟩ hab]
      exact ⟨hx.1, hr hx.2⟩
    exact mem_closure_of_tendsto continuousWithinAt_id
      (inter_mem (mem_of_superset self_mem_nhdsWithin inter_subset_left)
        (nhdsWithin_mono x inter_subset_right (ho x hx.2)))
  have sub : closure U ⊆ S ∩ closure R :=
    closure_minimal (inter_subset_inter interior_subset subset_closure) (hc.inter isClosed_closure)
  -- Outflow
  have esc : Escapes g 1 U := by
    obtain ⟨δ, hp, guards⟩ := h.guards
    refine Harbor.escape_local he fun z hr hf => ?_
    have hs := hc.frontier_subset hf
    rw [hg ⟨hs, hr⟩]
    exact h.host.solves.aligned_barrier (h.dom (hw hs)) (hb z ⟨hf, hr⟩ hp (guards z (hw hs)))
  -- Energy uniqueness
  have hq := Cone.quiet_aligned h.host (fun _ hz => h.dom (hw (sub hz).1))
    (fun z hz => (hu z (sub hz)).reg) (fun z hz => (hu z (sub hz)).wave)
  rw [← uIcc_of_le hab.le] at window
  have h0 := hq.zero window (by
    rw [Real.sign_of_pos (sub_pos.mpr hab)]
    intro z hz
    rw [← hg (sub hz)]
    exact esc z hz)
    (fun z hz => hi z ⟨interior_subset hz.1, hz.2⟩) hx'
  exact ⟨congrFun h0 none, congrFun h0 (some 0)⟩

end Runway
end
end Mirage

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned
