module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Paths
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Interface
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# The node chart

Regular calculations on the punctured diamond. We work on all of it
(including through cutoff and silence regions). We use a chart
hypothesis even in intermediate states where there is no transmission
condition on the overlap.

* Work with internal hypotheses: `Weft` even before solving any
  equations, to get calculation of the wave (including its change);
  `Chart` for more matching properties.
* `Shell.chart` supplies even this stronger hypothesis, from an
  *open* node specification (not yet solving the mean problem).
* Estimates when working with such worlds.
* Echoes and quiet past.

See Paths for geometry, Conductor for the exterior; for the full
overlap induction for matching see Overlap.

Working at a node: `i` indexes the basic node, `n` its echo; the chart
is still in reference coordinates. `v.loc i` goes from aligned to
node coordinates. The `b` in `v.hub i b` deals with support and we
often pass `0` when a definition doesn't actually depend on it,
e.g., in computing a residual or referring to the domain.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

open scoped Accelerate FastAdditive
set_option autoImplicit false
@[expose] public section
noncomputable section

open Veil ER Set Filter Topology Rows Job.Venue
open Corner hiding Pt

variable {c : Source.Config} {j : Job c} {v : j.Venue} {i : j.Id}

namespace World

open Focus.Panel

variable {n : ℤ} {t : Tone} {x : Pt} {z : Tick} {pin : Bool}

section
variable (v) (w : World j) (i n)

/-- A singular part descended to the reference chart. -/
def snag (t : Tone) : TenF :=
  fun x l => (coef t ((w.coil i n).sing .outer l) (v.loc i x)).re

/-- Descaling for the wave pencil. -/
def inside : SetUp :=
  let q := w.coil i n
  let h := v.hub i 0
  let p := j.echo 0 0
  ⟨q.labG h p, q.labPort h p, q.labΦ h p none, q.labA h p⟩

/-- The panel in a node chart.

For phase and amplitude read the coil's outer solution.
For metric and ink use the exterior panel plus the snag;
compare with `inside` on the domain. As in the exterior panel
this means there may be values even at harmonics that aren't
used (e.g., metric for nonzero harmonics). -/
def cp : Panel :=
  ⟨fun t => (w.ep n).g t + w.snag v i n t,
    (w.ep n).d,
    fun t x => (coef t (w.inside v i n).φ x).re,
    fun t x l => coef t ((w.inside v i n).A l) x⟩

end

variable {w : World j}

/-- Basic hypothesis for calculating with the node panel: no
equations needed. In particular, we already have correspondence
of residuals (`Weft.wave`). -/
structure Weft (v : j.Venue) (pin : Bool) (w : World j) (z : Tick) : Prop
    extends Shape v pin w where
  scene : Scene v
  smoothNode (i : j.Id) (n : ℤ) : OuterSmooth (v.hub i 0) (w.coil i n) z
  slot (i : j.Id) (n : ℤ) (t : Tone) (_ : t.tick ≤ z) (l : Front) :
    SlotLaw (v.hub i 0) (w.coil i n) (.front .outer l) t
  baseSing (i : j.Id) (n : ℤ) (l : IdS) :
    Vanishes (v.hub i 0).punct ((w.coil i n).sing .outer l) 0

section
variable (v i n w)

lemma cp_g (t : Tone) : (w.cp v i n).g t = (w.ep n).g t + w.snag v i n t := rfl

lemma cp_d (t : Tone) : (w.cp v i n).d t = (w.ep n).d t := rfl

lemma cp_a (t : Tone) (x : Pt) (l : IdS) :
    (w.cp v i n).a t x l =
      (rad (v.loc i x))⁻¹ • coef t ((w.coil i n).amp .outer l) (v.loc i x) := rfl

lemma inside_phase (t : Tone) (x : Pt) :
    coef t (w.inside v i n).φ x = (if t = 0 then ((v.loc i x 0) : ℂ) else 0) +
      rad (v.loc i x) • coef t ((w.coil i n).mix (v.hub i 0) .outer) (v.loc i x) := rfl

end

namespace Weft

local notation "ι" => Complex.ofRealHom

variable (h : Weft v pin w z) (hx : x ∈ v.room i) (ht : t.tick ≤ z)
include h hx ht

lemma sing (l : IdS) :
    coef t ((w.coil i n).sing .outer l) (v.loc i x) =
      if t.k = 0 then ι (w.snag v i n t x l) else 0 :=
  slot_clear (h.slot _ n t ht (.sing l)) id hx

lemma phase : coef t (w.inside v i n).φ x = if t.k = 0 then ι ((w.cp v i n).φ t x) else 0 :=
  phase_clear (fun B => h.slot i n t ht (.chi B)) hx

lemma amp_mean (hk : t.k = 0) : (w.cp v i n).a t x = 0 := by
  funext l
  have he : coef t ((w.coil i n).amp .outer l) (v.loc i x) = 0 :=
    (h.slot i n t ht (.amp l)).2 (fun a => a hk) _ hx
  rw [cp_a, he, smul_zero]
  rfl

lemma amp_opp : (w.cp v i n).a t.opp x = star ((w.cp v i n).a t x) := by
  funext l
  have he : coef t.opp ((w.coil i n).amp .outer l) (v.loc i x) =
      star (coef t ((w.coil i n).amp .outer l) (v.loc i x)) :=
    (h.slot i n t ht (.amp l)).1 _ hx
  rw [Pi.star_apply, cp_a, cp_a, he]
  simp [Complex.real_smul]

variable [c.Ready]

omit ht in
lemma ink_val (l : Port) :
    coef t ((w.inside v i n).D l) x = if t.k = 0 then ι ((w.cp v i n).d t x l) else 0 := by
  simpa only [h.scene.lab_loc (room_hall hx)] using! bg_port w i n t l (v.loc i x)

lemma metric (l : IdS) :
    coef t ((w.inside v i n).G l) x = if t.k = 0 then ι ((w.cp v i n).g t x l) else 0 := by
  change coef t (w.coil i n (.bg (.bulk l))) (v.loc i x) +
    coef t ((w.coil i n).sing .outer l) (v.loc i x) = _
  rw [bg_bulk, h.scene.lab_loc (room_hall hx), cp_g, h.sing hx ht]
  split <;> simp

lemma snag_reg : CAt ⊤ (w.snag v i n t) x := by
  have hr := h.scene.loc_reg (room_hall hx)
  refine contDiffAt_pi.mpr fun l => ?_
  have m := (h.smoothNode i n).field (.sing l) _ ht _ hx
  exact Complex.reCLM.contDiff.comp_contDiffAt _ (m.chain hr)

section
omit ht

lemma actual : Actual (w.cp v i n) x z := by
  have hh := room_hall hx
  have ha := h.scene.hall_echo hh n
  have gg (t : Tone) (ht : t.tick ≤ z) :
      CAt ⊤ ((w.cp v i n).φ t) x ∧ CAt ⊤ ((w.cp v i n).a t) x :=
    h.scene.sound.room_fields h.scene.ground (w.coil i n) t (n := 0) hx
      fun l => (h.smoothNode i n).field l _ ht _ hx
  refine ⟨⟨?_, ?_, fun t ht => (gg t ht).1, fun t ht => (gg t ht).2⟩, ?_⟩
  · intro t ht
    rw [cp_g, ep_g]
    exact ((h.neat.smetric _ _ ha).chain (j.echo_reg _ _)).add (h.snag_reg hx ht)
  · intro t ht
    rw [cp_d, ep_d]
    exact (h.smooth _ _ ha.1).chain (j.echo_reg _ _)
  · intro t ht _
    exact Match.germ ((h.scene.room_open.eventually_mem hx).mono fun _ hy => h.amp_opp hy ht)

lemma deck : AtDeck (w.cp v i n) j x z := by
  have hs := h.scene
  have ha := hs.hall_arena (room_hall hx)
  refine ⟨h.actual hx, hs.ground.floor ha, hs.ground.factor ha, ?_, ?_⟩
  · rw [cp_g, h.ep_base_g hs]
    refine Match.germ ((hs.room_open.eventually_mem hx).mono fun y hy => ?_)
    have e : w.snag v i n 0 y = 0 := by
      funext l
      simp only [snag, h.baseSing i n l _ (loc_punct hy 0)]; rfl
    simp [e]
  · rw [cp_d, h.ep_base_d hs]

lemma compiles : Compiles (w.cp v i n) (w.inside v i n) x z := by
  have g := h.scene.room_open.eventually_mem hx
  refine ⟨(h.actual hx).toSmooth, ?_, ?_, ?_, ?_⟩
  · intro t ht l
    filter_upwards [g] with y hy
    rw [h.metric hy ht]; split <;> rfl
  · intro t ht l
    filter_upwards [g] with y hy
    rw [h.ink_val hy]; split <;> rfl
  · intro t ht
    filter_upwards [g] with y hy
    rw [h.phase hy ht]; split <;> rfl
  · intro t ht l
    filter_upwards [g] with y hy
    change (w.cp v i n).a t y l = _
    split
    · rw [h.amp_mean hy ht ‹_›]; rfl
    · rfl

omit hx in
lemma hub (i) : (v.hub i 0).Good :=
  h.scene.hub ⟨le_rfl, by linarith only [h.scene.sound.pos]⟩ i

end

/-- Coil outer wave residual in terms of panel wave residual.
Compare the two pencils with `Compiles` (Panel) and `OuterSmooth.wave`
(Corner/Interface); descaling the node equation here yields exactly
what we need for the regular-chart calculations. -/
lemma wave (b) (l : IdS) :
    coef t ((w.coil i n).outerWave (v.hub i b) l) (v.loc i x) =
      rad (v.loc i x)^2 • (w.cp v i n).wave t x l := by
  rw [← ((h.compiles (n := n) hx).wave ht).eq_of_nhds]
  exact h.scene.sound.wave_eq h.scene.ground i 0 (h.hub i) _ (h.smoothNode i n) t ht l hx

omit hx in
lemma wave_iff (b) :
    (∀ l, Vanishes (v.hub i b).punct ((w.coil i n).outerWave (v.hub i b) l) t) ↔
      EqOn ((w.cp v i n).wave t) 0 (v.room i) := by
  constructor
  · intro hw x hx
    funext l
    have e := hw l _ (loc_punct hx b)
    rw [h.wave hx ht] at e
    exact (smul_eq_zero.mp e).resolve_left (pow_ne_zero _ hx.2.ne')
  · intro hw l y hy
    have hx := h.scene.room_lab hy
    simpa [hw hx, h.scene.loc_lab hy.1] using h.wave (n := n) hx ht b l

end Weft

variable [c.Ready]

section
variable (v i n w)

lemma echo_lab_phase (t : Tone) (x : Pt) :
    coef t ((w.coil i n).labΦ (v.hub i 0) (j.echo n 0) none) (j.echo n x) =
      coef t (w.inside v i n).φ x := by
  rw [inside_phase, ← into_echo v i n]; rfl

lemma echo_lab_amp (t : Tone) (x : Pt) (l : IdS) :
    coef t ((w.coil i n).labA (v.hub i 0) (j.echo n 0) l) (j.echo n x) = (w.cp v i n).a t x l := by
  rw [cp_a, ← into_echo v i n]; rfl

end

/-! ### Overlay

Input laws for any state with an outer solution (the
descaled mean residual need not vanish). -/

/-- Add support, base phase and fast/eikonal equations on nodes.
`dark` is for the exterior; its equations (even fast) are not needed. -/
structure Chart (v : j.Venue) (pin : Bool) (w : World j) (z : Tick) : Prop
    extends Weft v pin w z where
  dark : Dark v (j.w/2) w
  fastNode (i : j.Id) (n : ℤ) (t : Tone) (_ : t.tick ≤ z) (_ : t.k ≠ 0) :
    EqOn ((w.cp v i n).wave t) 0 (v.room i)
  eye (i : j.Id) (n : ℤ) (t : Tone) (_ : t.tick ≤ z) :
    EqOn ((w.cp v i n).eik t) 0 (v.beamlet i (4*j.w))
  rayBase (i : j.Id) (n : ℤ) :
    EqOn ((w.cp v i n).φ 0) (j.beam i).phase (v.beamlet i (4*j.w))
  aperture (i : j.Id) (n : ℤ) (t : Tone) (_ : t.tick ≤ z) (x : Pt)
      (_ : x ∈ v.room i) (_ : (w.cp v i n).a t x ≠ 0) :
    x ∈ (j.beam i).tube j.G (2*j.w)
  localized (i : j.Id) (n : ℤ) (t : Tone) (_ : t.tick ≤ z) (x : Pt)
      (_ : x ∈ v.room i) (_ : w.snag v i n t x ≠ 0) :
    |x 0 - j.tv i| ≤ j.w/2 ∧ rad (v.loc i x) ≤ j.w/2

namespace Chart

variable (h : Chart v pin w z)
include h

omit [c.Ready] in
lemma mono {u : Tick} (hu : u ≤ z) : Chart v pin w u :=
  { h with
    smoothNode := fun i n => ⟨fun l t ht => (h.smoothNode i n).bg l t (ht.trans hu),
      fun l t ht => (h.smoothNode i n).field l t (ht.trans hu)⟩
    slot := fun i n t ht => h.slot i n t (ht.trans hu)
    fastNode := fun i n t ht => h.fastNode i n t (ht.trans hu)
    eye := fun i n t ht => h.eye i n t (ht.trans hu)
    aperture := fun i n t ht => h.aperture i n t (ht.trans hu)
    localized := fun i n t ht => h.localized i n t (ht.trans hu) }

lemma view (hx : x ∈ v.beamlet i (2*j.w)) : Sight (w.cp v i n) i x z := by
  have hs := h.scene
  have hp := hs.beamlet_punct hs.two.2 hx
  have hi := hs.beamlet_interior hs.four.2 hx (by linarith only [hs.sound.pos])
  exact ⟨h.deck hx.1,
    Match.germ (mem_of_superset (mem_interior_iff_mem_nhds.mp hi) (h.rayBase i n)),
    hs.null hs.two.2 hp⟩

lemma silent (hx : x ∈ v.room i) (hn : x ∉ v.beamlet i (2*j.w)) (ht : t.tick ≤ z) :
    Match x ((w.cp v i n).a t) 0 := by
  have hm : x ∉ (j.beam i).tube j.G (2*j.w) := fun h => hn ⟨hx, h⟩
  have hg := h.scene.sound.beam_of h.scene.two.2 i
  refine Match.germ ?_
  filter_upwards [h.scene.room_open.eventually_mem hx,
    hg.tube_closed.isOpen_compl.eventually_mem hm] with y hy hm
  exact not_not.mp (fun hn => hm (h.aperture i n t ht y hy hn))

lemma snag_overlap (hx : x ∈ v.overlap i) (ht : t.tick ≤ z) :
    w.snag v i n t x = 0 := by
  by_contra hn
  obtain ⟨ha, hb⟩ := h.localized i n t ht x hx.1 hn
  have s := h.scene.sound
  apply hx.2.2
  apply Job.spot_boxes
  apply (s.spot_iff (by linarith only [s.half_pos])).mpr
  rw [← loc_eq v]
  constructor
  · exact ha.trans_lt (by linarith only [s.narrow_half, s.pos])
  · exact hb.trans_lt (by linarith only [s.narrow_half, s.pos])

lemma match_g (hx : x ∈ v.overlap i) (ht : t.tick ≤ z) :
    Match x ((w.ep n).g t) ((w.cp v i n).g t) := by
  refine Match.boundary ((h.toShape.deck h.scene n hx.2 z).g _ ht)
    ((h.actual hx.1).g _ ht) (h.scene.overlap_dense ⟨room_hall hx.1, hx.2⟩) ?_
  intro y hy
  rw [cp_g, Pi.add_apply, h.snag_overlap hy ht, add_zero]

end Chart
end World

namespace Track

open World

/-- Healthy world on a valid track. -/
structure Canvas (s : Track j) (w : ℋ (World j)) : Prop extends s.Fits where
  healthy : s.Healthy w

/-- The shell of a step: nodes open. -/
structure Shell (s : Track j) (w : ℋ (World j)) (z : Tick) : Prop extends Canvas s w where
  node (i : j.Id) (n : ℋ ℤ) : Coil.Open (s.v.hub i s.b) s.K (w.coil i n) z

variable {s : Track j} {w : ℋ (World j)} {t : Tone} {z : Tick}

lemma Fits.margin (hf : s.Fits) : s.b < j.w/2 := by linarith only [hf.width.2, hf.sound.pos]

lemma Canvas.dark (h : s.Canvas w) : Ev (Dark s.v (j.w/2) w) := h.healthy.dark h.margin

namespace Shell

variable (h : s.Shell w z)
include h

lemma smooth (i : j.Id) (n : ℋ ℤ) : Ev (OuterSmooth (s.v.hub i s.b) (w.coil i n) z) :=
  (h.node i n).outerSmooth (fun _ hx => hx)

lemma weft : Ev (Weft s.v s.pin w z) := by
  have h1 : Ev (∀ i n, OuterSmooth (s.v.hub i 0) (w.coil i n) z) :=
    Ev.forall_finite.mpr fun i => Ev.forall_iff.mpr fun n =>
      (h.smooth i n).mono fun g => ⟨g.bg, g.field⟩
  have h2 : Ev (∀ i n (t : Tone), t.tick ≤ z → ∀ l,
      SlotLaw (s.v.hub i 0) (w.coil i n) (.front .outer l) t) :=
    Ev.forall_finite.mpr fun i => Ev.forall_iff.mpr fun n => ev_tones_le fun t ht =>
      Ev.forall_finite.mpr ((h.node i n).outer t ht).slot
  have h3 : Ev (∀ i n l, Vanishes (s.v.hub i 0).punct ((w.coil i n).sing .outer l) 0) :=
    Ev.forall_finite.mpr fun i => Ev.forall_iff.mpr fun n => Ev.forall_finite.mpr fun l =>
      ((h.node i n).outer 0 (Tick.zero_le z)).base l rfl
  have hw := h.healthy.shape
  evt [hw, h1, h2, h3]
  exact ⟨hw, h.toScene, h1, h2, h3⟩

variable [c.Ready]

section
variable (i) (n : ℋ ℤ)

lemma rayBase : Ev (EqOn ((w.cp s.v i n).φ 0) (j.beam i).phase (s.v.beamlet i (4*j.w))) := by
  have he := h.sound.iris_base h.ground i h.width 0
    _ ((h.node i n).outer 0 (Tick.zero_le z))
  evt [he]
  intro x hx
  have hy := he (show x ∈ s.v.iris i 0 from ⟨hx.1, Job.tube_tubes hx.2⟩)
  change coef 0 (w.inside s.v i n).φ x = _ at hy
  simpa [j.echo_zero] using! congrArg Complex.re hy

lemma fast (ht : t.tick ≤ z) :
    Ev (t.k ≠ 0 → EqOn ((w.cp s.v i n).wave t) 0 (s.v.room i)) := by
  by_cases hk : t.k ≠ 0
  · have he := Ev.forall_finite.mpr fun l => ((h.node i n).outer t ht).fast l hk
    have hw := h.weft
    evt [he, hw]
    exact fun _ => (hw.wave_iff ht s.b).mp he
  · exact Ev.all fun hk' => (hk hk').elim

lemma eye (ht : t.tick ≤ z) :
    Ev (EqOn ((w.cp s.v i n).eik t) 0 (s.v.beamlet i (4*j.w))) := by
  have he := h.sound.lab_eik h.ground i h.width 0 _ (h.smooth i n)
    t ht ((h.node i n).outer t ht)
  have hw := h.weft
  evt [he, hw]
  intro x hx
  rw [← ((hw.compiles hx.1).eik ht).eq_of_nhds]
  exact he ⟨hx.1, Job.tube_tubes hx.2⟩

omit [c.Ready] in
lemma ray (ht : t.tick ≤ z) {a : ℝ} (ha : s.b < a) :
    Ev (∀ x ∈ s.v.room i, (w.cp s.v i n).a t x ≠ 0 → (s.v.hub i s.b).ray a (s.v.loc i x)) := by
  have he := Ev.forall_finite.mpr fun l => ((h.node i n).outer t ht).rays l a ha
  evt [he]
  intro x hx
  contrapose!
  intro hy
  funext l
  rw [cp_a, not_not.mp (mt (he l _ (loc_punct hx s.b)) hy), smul_zero]
  rfl

lemma aperture (ht : t.tick ≤ z) :
    Ev (∀ x ∈ s.v.room i, (w.cp s.v i n).a t x ≠ 0 → x ∈ (j.beam i).tube j.G (2*j.w)) :=
  (h.ray i n ht (show s.b < 2*j.w by linarith only [h.margin, h.sound.pos])).mono
    fun g _ hx hy => (h.ray_beamlet h.two.2 hx (g _ hx hy)).1.2

lemma localized (ht : t.tick ≤ z) :
    Ev (∀ x ∈ s.v.room i, w.snag s.v i n t x ≠ 0 →
      |x 0 - j.tv i| ≤ j.w/2 ∧ rad (s.v.loc i x) ≤ j.w/2) := by
  have ho := (h.node i n).outer t ht
  have he := Ev.forall_finite.mpr fun l => ho.sing l _ h.margin
  have hp := Ev.forall_finite.mpr fun l => ho.localized l _ (half_pos h.sound.pos)
  evt [he, hp]
  intro x hx hy
  obtain ⟨l, hl⟩ : ∃ l, coef t ((w.coil i n).sing .outer l) (s.v.loc i x) ≠ 0 := by
    by_contra! hn
    exact hy (funext fun l => congrArg Complex.re (hn l))
  rw [← loc_time s.v i x]
  exact ⟨he l _ hx hl, hp l _ hx hl⟩

end

local infixl:60 " <@> " => flip Ev.mp

/-- From a shell, `Chart`: this holds through the top tick and on all nodes. -/
lemma chart : Ev (Chart s.v s.pin w z) := by
  refine Ev.all Chart.mk <@> h.weft <@> h.dark <@> ?_ <@> ?_ <@> ?_ <@> ?_ <@> ?_
  all_goals refine Ev.forall_finite.mpr fun i => Ev.forall_iff.mpr fun n => ?_
  · exact ev_tones_le fun _ => h.fast i n
  · exact ev_tones_le fun _ => h.eye i n
  · exact h.rayBase i n
  · exact ev_tones_le fun _ => h.aperture i n
  · exact ev_tones_le fun _ => h.localized i n

end Shell

/-! ### Regular coefficients, backgrounds, regular mean extension -/

end Track

section
variable [c.Ready]

namespace Scene

variable (hs : Scene v) {G : Gauge}
include hs

omit [c.Ready] in
lemma core_arena : (j.beam i).core v.T ⊆ j.arena :=
  fun _ hx => interior_subset (hs.sound.core i hx).1

omit [c.Ready] in
lemma core_echo {x} (hx : x ∈ (j.beam i).core v.T) (n : ℤ) : j.echo n x ∈ j.arena :=
  (j.echo_arena hs.ground.deck n).mpr (hs.core_arena hx)

lemma local_regular : Regular G (v.hall i) (v.loc i) := by
  apply Regular.inside hs.hall_core (hs.sound.core_compact i)
  rw [show v.loc i = _ from funext (loc_eq v i)]
  exact hs.sound.core_loc hs.ground i

lemma lab_regular (b) : Regular G (v.hub i b).dom (j.beam i).a.lab :=
  Regular.inside (fun _ => hs.diamond_of) (diamond_compact _ _) hs.lab_reg

lemma factor_regular : Regular G (v.hall i) (fun x => (j.factor x)⁻¹) :=
  Regular.inside hs.hall_core (hs.sound.core_compact i)
    (fun _ hx => hs.ground.factor_inv (hs.core_arena hx))

end Scene

namespace Track

open World

variable {s : Track j} {z : Tick} {w : ℋ (World j)}
variable (i) (n : ℋ ℤ)

namespace Canvas
variable (h : s.Canvas w)
include h

lemma metric_regular (t : Tone) : Regular s.K.g (s.v.hall i) ((w.ep n).g t) := by
  refine (Regular.of_compact (h.sound.core_compact i) ?_ ?_).restrict h.hall_core
  · have hh := h.healthy.shape
    evt [hh]; rw [ep_g]
    exact fun _ hx => (hh.neat.smetric _ _ (h.core_echo hx n)).chain (j.echo_reg _ _)
  · intro x hx
    have ha := hx.mono fun hx => h.core_echo hx n
    have hp := ((h.core_land hx).echo n).plain h.ground
    exact UnitSym.echo (h.healthy.metric_unit h.ground ha hp t)

lemma ink_regular (t : Tone) : Regular s.K.g (s.v.hall i) ((w.ep n).d t) := by
  refine (Regular.of_compact (h.sound.core_compact i) ?_ ?_).restrict h.hall_core
  · have hh := h.healthy.shape
    evt [hh]; rw [ep_d]
    exact fun _ hx => (hh.smooth _ _ (h.core_echo hx n).1).chain (j.echo_reg _ _)
  · intro x hx
    exact UnitSym.echo
      ((h.healthy.safe t.tick).ink.bound _ (hx.mono fun hx => (h.core_echo hx n).1))

/-- At positive power even without a shell we have background
conditions, from regularity on the whole node. -/
lemma background (t : Tone) (ht : 0 < t.n) :
    Coil.Background (s.v.hub i s.b) s.K (w.coil i n) t := by
  refine ⟨fun l => Ev.all ⟨?_, ?_⟩, ?_, fun _ e => (ht.ne' e).elim⟩
  · intro x _
    by_cases hk : t.k = 0
    · rw [Tone.opp_eq_self.mpr hk]
      cases l <;> simp [bg_bulk, bg_port, hk]
    · have ho : t.opp.k ≠ 0 := by simpa using hk
      cases l <;> simp only [bg_bulk, bg_port, ite_eq_right hk, ite_eq_right ho, star_zero]
  · intro hk x _
    cases l <;> simp only [bg_bulk, bg_port, ite_eq_right (show t.k ≠ 0 from hk)]
  · have hl := h.lab_regular (G := s.K.g) (i := i) s.b
    have hm := Ev.all
      (show MapsTo (j.beam i).a.lab (s.v.hub i s.b).dom (s.v.hall i) from fun _ => h.hall_lab)
    intro l
    by_cases hk : t.k = 0
    · cases l with
      | bulk l =>
        have g := ((h.metric_regular i n t).comp hl hm).apply l
        exact (g.clm Complex.ofRealCLM).congr (s.v.hub i s.b).open_dom
          (Ev.all fun _ => by rw [bg_bulk, ite_eq_left hk]; rfl)
      | port l =>
        have g := ((h.ink_regular i n t).comp hl hm).apply l
        exact (g.clm Complex.ofRealCLM).congr (s.v.hub i s.b).open_dom
          (Ev.all fun _ => by rw [bg_port, ite_eq_left hk]; rfl)
    · refine (Regular.fixed 0).congr (s.v.hub i s.b).open_dom (Ev.all fun _ => ?_)
      cases l <;> simp only [bg_bulk, bg_port, ite_eq_right hk]

end Canvas

namespace Shell
variable (h : s.Shell w z)
include h

/-- Pass from regular mean residual to regular macro forcing
on the chart: an extension through the axis. -/
lemma force_swells (hr : Coil.RegularMean (s.v.hub i s.b) s.K (w.coil i n) z)
    {t : Tone} (ht : t.tick = z) (hk : t.k = 0) :
    ∃ g : ℋ TenF, Ev (Swells s.v i ((w.cp s.v i n).force j t) g) ∧
      ∀ x : ℋ Pt, Ev (x ∈ s.v.hall i) → UnitSym s.K.g g x := by
  choose f hf he using hr t ht hk
  let g : ℋ TenF := fun x =>
    (j.factor x)⁻¹ • -(fun l => (f l (s.v.loc i x)).re)
  have hg : Regular s.K.g (s.v.hall i) g := by
    refine h.factor_regular.smul
      (Regular.pi (f := fun x l => (f l (s.v.loc i x)).re) (fun l => ?_)).neg
    exact ((hf l).comp h.local_regular (Ev.all fun hx => hx)).clm Complex.reCLM
  refine ⟨g, ?_, hg.estimates⟩
  have hs := hg.cOn
  have ha := Ev.forall_finite.mpr he
  have hw := h.weft
  evt [hs, ha, hw]
  refine ⟨hs, ?_⟩
  intro x hx
  have hl (l) : f l (s.v.loc i x) = (w.cp s.v i n).wave t x l := by
    have e := ha l _ (loc_punct hx s.b)
    rw [hw.wave hx ht.le] at e
    exact smul_right_injective _ (pow_ne_zero _ hx.2.ne') e.symm
  simp [g, hl, Panel.force]

/-- Estimates of the corner phase and amplitude away from axis. -/
lemma far {t : Tone} (ht : t.tick ≤ z) {d : ℝ} (hd : 0 < d)
    {x : ℋ Pt} (hx : Ev (x ∈ s.v.room i ∧ d ≤ rad (s.v.loc i x))) :
    UnitSym s.K.g ((w.cp s.v i n).φ t) x ∧ UnitSym s.K.g ((w.cp s.v i n).a t) x := by
  have hf := far_of_outer (h.toFits.hub i) ((h.node i n).outer _ ht)
  have hx : Ev (x ∈ s.v.roomFull i 0 ∧ d ≤ rad (s.v.loc i x)) :=
    hx.mono fun h => ⟨h.1.1, h.2⟩
  exact h.sound.room_symbols h.ground s.K.g (w.coil i n) t hd hx
    fun l => hf l d hd (s.v.loc i x) hx

end Shell

end Track
end

/-! ### Literal echoes and quiet past on a node -/

namespace World

open Focus.Panel

variable {n : ℤ} {t : Tone} {x : Pt} {pin : Bool} {w : World j}

section
variable (v i n w)

/-- How the phase is assembled at a tone from node data `g` for
both branches (we take the real part for `cp`). Includes the
reference time at tone 0. -/
def pitch (t : Tone) (g : Branch → Pt → ℂ) (y : Pt) : ℝ :=
  ((if t = 0 then (y 0 : ℂ) else 0) + rad y •
    (Face.outer.cut (v.hub i 0) y • g .incoming y +
      (1 - Face.outer.cut (v.hub i 0) y) • g .outgoing y)).re

lemma cp_pitch (t : Tone) :
    (w.cp v i n).φ t =
      (pitch v i t (fun B => (w t.tick).fork i n .outer (.chi B) t.k)) ∘ v.loc i := by
  funext x
  change (coef t (w.inside v i n).φ x).re = _
  rw [inside_phase, Coil.coef_mix]; rfl

lemma cp_wind (t : Tone) (x : Pt) (l) :
    (w.cp v i n).a t x l =
      (rad (v.loc i x))⁻¹ • (w t.tick).fork i n .outer (.amp l) t.k (v.loc i x) := rfl

lemma snag_eq (t : Tone) :
    w.snag v i n t =
      fun x l => ((w t.tick).fork i n .outer (.sing l) t.k (v.loc i x)).re := rfl

end

/-- The three fields from the fork use just its outer-face data at this tick. -/
lemma cp_same {d : World j} {m : ℤ}
    (he : (w t.tick).fork i n .outer = (d t.tick).fork i m .outer) :
    w.snag v i n t = d.snag v i m t ∧
    (w.cp v i n).φ t = (d.cp v i m).φ t ∧ (w.cp v i n).a t = (d.cp v i m).a t :=
  ⟨by rw [snag_eq, snag_eq, he], by rw [cp_pitch, cp_pitch, he],
    by funext x l; rw [cp_wind, cp_wind, he]⟩

lemma cp_silent (ht : t ≠ 0) (he : (w t.tick).fork i n .outer = 0) :
    w.snag v i n t = 0 ∧ (w.cp v i n).φ t = 0 ∧ (w.cp v i n).a t = 0 := by
  rw [snag_eq, cp_pitch, he]
  refine ⟨rfl, ?_, ?_⟩
  · funext x
    simp [pitch, ht]
  · funext x l
    rw [cp_wind, he]; simp

lemma cp_same_tick {d : World j} (he : w t.tick = d t.tick) :
    (w.cp v i n).g t = (d.cp v i n).g t ∧ (w.cp v i n).d t = (d.cp v i n).d t ∧
    (w.cp v i n).φ t = (d.cp v i n).φ t ∧ (w.cp v i n).a t = (d.cp v i n).a t := by
  rw [cp_g, cp_g, cp_d, cp_d, ep_g, ep_g, ep_d, ep_d, he]
  obtain ⟨hg, h⟩ := cp_same (v := v) (t := t) (congrArg (fun l => l.fork i n .outer) he)
  exact ⟨by rw [hg], rfl, h⟩

namespace Shape

variable (hw : Shape v pin w)
include hw

lemma fork_echo {z : Tick} (hz : (pin && z.δ) = false) :
    (w z).fork i n = (w z).fork i 0 := by
  have h := hw.echo z
  simp only [Echoing, hz, Bool.false_eq_true, ↓reduceIte] at h
  exact h i n

lemma fork_early {z : Tick} (hz : (pin && z.δ) = true) (hn : n < 0) :
    (w z).fork i n = 0 := by
  have h := hw.echo z
  simp only [Echoing, hz, ↓reduceIte] at h
  exact h i n hn

lemma coil_echo_slot (ht : (pin && t.δ) = false) (l : Strand) :
    coef t (w.coil i n l) = coef t (w.coil i 0 l) := by
  obtain ⟨hg, hd⟩ := hw.ep_periodic ht n
  rw [← ep_zero] at hg hd
  match l with
  | .bg (.bulk _) => funext y; rw [bg_bulk, bg_bulk, hg]
  | .bg (.port _) => funext y; rw [bg_port, bg_port, hd]
  | .front _ _ => rw [coil_front, coil_front, hw.fork_echo ht]

lemma coil_echo (hb : pin = true → w.primal = w) : w.coil i n = w.coil i 0 := by
  funext l
  ext t : 1
  by_cases ht : (pin && t.δ) = true
  · obtain ⟨hp, hδ⟩ := Bool.and_eq_true_iff.mp ht
    have h : w t.tick = 0 := by
      rw [← hb hp]; exact ite_eq_left hδ
    rw [coil_zero h, coil_zero h]
  · exact hw.coil_echo_slot (by simpa using ht) l

lemma cp_echo (ht : (pin && t.δ) = false) :
    (w.cp v i n).g t = (w.cp v i 0).g t ∧ (w.cp v i n).d t = (w.cp v i 0).d t ∧
    (w.cp v i n).φ t = (w.cp v i 0).φ t ∧ (w.cp v i n).a t = (w.cp v i 0).a t := by
  obtain ⟨hg, hd⟩ := hw.ep_periodic ht n
  rw [← ep_zero] at hg hd
  obtain ⟨he, h⟩ := cp_same (v := v) (t := t)
    (congrFun (hw.fork_echo (z := t.tick) (i := i) (n := n) ht) .outer)
  exact ⟨by rw [cp_g, cp_g, hg, he], hd, h⟩

lemma wave_echo (ht : (pin && t.δ) = false) :
    (w.cp v i n).wave t x = (w.cp v i 0).wave t x := by
  apply wave_congr
  intro r hr
  have hl : (pin && r.δ) = false := bot_unique ((inf_le_inf_left pin hr.2).trans ht.le)
  obtain ⟨hg, hd, hp, ha⟩ := hw.cp_echo (i := i) (n := n) hl
  exact jet_congr (fun _ => .eq hg) (fun _ => congrFun hd _) (fun _ => .eq hp) (fun _ => .eq ha)

variable [c.Ready] (hs : Scene v) (he : v.Seams)
include hs he

lemma quiet_core (ht : (pin && t.δ) = true) (hn : n < 0) (hx : x ∈ v.hall i) :
    (w.ep n).g t x = 0 ∧ (w.ep n).d t x = 0 :=
  hw.ext_early ht (hs.early he hn (hs.hall_core hx)).le

lemma coil_quiet (ht : (pin && t.δ) = true) (hn : n < 0) (l : Strand) :
    Vanishes (l.zone (v.hub i 0)) (w.coil i n l) t := by
  intro y hy
  match l with
  | .bg (.bulk _) =>
    rw [bg_bulk, (hw.quiet_core hs he ht hn (hs.hall_lab hy)).1]; simp
  | .bg (.port _) =>
    rw [bg_port, (hw.quiet_core hs he ht hn (hs.hall_lab hy)).2]; simp
  | .front _ _ => rw [coil_front, hw.fork_early ht hn]; rfl

omit hs he [c.Ready] in
lemma cp_early (ht : (pin && t.δ) = true) (hn : n < 0) :
    w.snag v i n t = 0 ∧ (w.cp v i n).φ t = 0 ∧ (w.cp v i n).a t = 0 := by
  apply cp_silent
  · rintro rfl
    simp at ht
  · rw [hw.fork_early ht hn]; rfl

lemma wave_early (ht : (pin && t.δ) = true) (hn : n < 0) (hx : x ∈ v.hall i) :
    (w.cp v i n).wave t x = 0 := by
  obtain ⟨rfl, ht'⟩ := Bool.and_eq_true_iff.mp ht
  refine var_allowed.wave ?_ (by simp [ht'])
  intro r _ hr
  have hu : r.δ = true := Bool.eq_true_of_not_eq_false hr
  have h : (true && r.δ) = true := by simp [hu]
  obtain ⟨hg, hp, ha⟩ := hw.cp_early (i := i) h hn
  refine jet_var_zero hu x ?_ (hw.quiet_core hs he h hn hx).2 (.eq hp) (.eq ha)
  rw [cp_g, hg, add_zero]
  exact Match.germ ((hs.hall_open.eventually_mem hx).mono fun _ hy =>
    (hw.quiet_core hs he h hn hy).1)

end Shape
end World

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus
