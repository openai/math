module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.SecondConicTry
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondCarvePayload
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Approx
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.LinOrbit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJet
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VPrice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.BasicReal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Input -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.OrbitBound -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.StateAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Step -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Carve.Song -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcReprice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Carve.Stereo -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondConicPulse -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondConicVoiceAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.Cost -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.ProfileAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.OrbitHistory -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailRuns -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailSmoothAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailUpgrade -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTubeAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondUniform -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondVenueAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobCBounds

-- internal

/-!
# Linear jet columns from conic probes

The `gate` theorem (end of file) supports a linearized steering argument
of Foundry. Use a ray through the limiting site to serve a whole cluster of
gates. Shoot at a chosen gate with duty and aperture small enough relative
to gate spacing that other gates are unaffected to leading order.
Any finite number of extra profile primitives can be granted.

This is an estimate on the actual **linearized** response on the
station, by stability.

* `audition`: from probe to actual response, negligible change through
  *all* orders locally (use wedge upgrade to overcome finite-order limitation
  in global forcing control).
* `Anchor`: geometry, including the separation argument among cluster.
* `Anchor.play`, `Anchor.result`: from leading wave (in aligned coordinates)
  to reading the jet (in lab).
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Carve

set_option autoImplicit false
set_option synthInstance.maxSize 512

open scoped Price

open Veil ER Focus

variable {c : Source.Config}

/-- Wave covector for this beam in lab coordinates. -/
@[expose] public def gateQ (j : Job c) (i : j.Id) (x : Pt) : Pt :=
  grad4 ((j.beam i).phase ∘ j.base.psi) x

/-- Derivatives scaled by inverse carrier. -/
@[expose] public def readout (n : ℕ) (k : ℝ) (r : Aug.Run c ℝ) (y : Pt) :
    HTape (Fin 4) (Mat 4) n :=
  (k ^ n)⁻¹ • htape n (tensor r.g) y

/-- Profile with `d` extra primitives (same bounds and validity for both). -/
@[expose] public def Gift (K : Scale) (B : Set (X 3)) (d : ℕ) (f : ℋ Source.Profile) : Prop :=
  Ev (Source.Valid f ∧ tsupport f ⊆ B) ∧ (∀ n : ℕ, Tail.CMod K n f) ∧
    ∃ u : ℋ Source.Profile, (∀ n : ℕ, Tail.CMod K n u) ∧
      Ev (Source.Valid u ∧ tsupport u ⊆ B ∧ pds (List.replicate d 0) u = f)

-- begin internal

open Set Filter Topology Song

section
open scoped Dominance VPrice
open scoped Accelerate

variable {j : Job c} {K : Scale}

/-! ## Tracking a probe -/

section
open Aug Tail
variable {G : Gauge}

section
variable [c.Ready] (hd : j.root.Deck j.D) {x : Pt} (hx : j.base.psi x ∈ interior j.arena)
include hd hx

lemma lab_near : ∀ᶠ y in 𝓝 x, y ∈ j.base.lab univ := by
  have hc : ContinuousAt j.base.psi x := (hd.psi x trivial).continuousAt
  exact (hc.eventually (mem_interior_iff_mem_nhds.mp hx)).mono fun _ hy =>
    ⟨_, ⟨hy.1, trivial⟩, hd.host.solves.charts.phi_psi _⟩

lemma upgrade_local {f : ℋ Source.Profile} {r : ℋ (Run c ℝ)}
    (hr : History G j.D j.base univ 1 (.ofProfile f) r) {y : ℋ Pt} (hy : Cv y x) :
    G.Sym ⊤ r.g y 1 1 := by
  have he := hd.nest.rates
  have hk : 0 ≤ j.root.v.κ := he ▸ hd.sound.κ_pos.le
  have hv := (hd.upgrade (Envelope.one _ hk _) hr WSmooth.zero).lab
  have hψ : CAt ⊤ j.base.psi x := hd.psi x trivial
  have hc := hy.post hψ.continuousAt
  have hm := hc.ev (mem_interior_iff_mem_nhds.mp hx)
  have hs := wedge_local j hd.sound (interior_subset hx).2 hc hv (hm.mono fun h => h.1)
  have hb : G.Sym ⊤ j.base.psi y 1 1 := fixed_sym hψ hy
  refine (hs.comp hb.drift.fits_one).congr ?_
  exact (hy.ev (eventually_eventually_nhds.mpr (lab_near hd hx))).mono fun h =>
    h.mono fun z hz => by
      simp only [Function.comp_apply]
      rw [show j.base = j.root.deckPlay j.D from rfl, hd.host.solves.charts.phi_psi]
      exact ((hd.extend_same _ _).g hz).symm

end

/-! ### Orbit algebra -/

lemma restrict {u : Feed ℝ} {r : Run c ℝ} (ho : j.root.orbit.LinOrbit u r) :
    j.base.LinOrbit u r := by
  have hl : j.base.lab univ ⊆ j.root.orbit.lab univ := by
    rintro _ ⟨y, ⟨hy, ht⟩, rfl⟩
    exact ⟨y, ⟨hy.1.1, ht⟩, rfl⟩
  exact ⟨⟨⟨ho.lin.reg.slots, fun _ h => ho.lin.reg.g _ (hl h)⟩,
    ho.lin.wave.mono hl, ho.lin.slots⟩, ho.data.mono (fun _ h => h.1.1), ho.slots, ho.g⟩

lemma orbit_sub [c.Ready] {p : Play c} (hp : p.Host)
    {u v : Feed ℝ} {r s : Run c ℝ} (hu : Source.Valid u.profile) (hv : Source.Valid v.profile)
    (hr : p.LinOrbit u r) (hs : p.LinOrbit v s) :
    p.LinOrbit (u - v) (r - s) := by
  refine ⟨hr.lin.sub hs.lin hp (p.canRead_univ _), ?_,
    hr.slots.sub hs.slots, Function.Periodic.sub hr.g hs.g⟩
  have h := hp.linSnap_sub hu hr.lin.reg (mem_univ 0) hv hs.lin.reg
  refine Snap.Has.congr ?_ h.symm
  unfold Snap.Has
  have cast_sub (a b : Snap c ℝ) : (a - b).ofReal = a.ofReal - b.ofReal := by
    ext <;> exact Complex.ofReal_sub ..
  rw [cast_sub]
  exact ((hp.stage.holds_encode five_work hr.data).sub hp.stage five_work
    (hp.stage.holds_encode five_work hs.data)).hasC

variable {p : ℋ Probe} {b : ℝ}

lemma probe_orbit (hp : Probe.Good j K b p) : Ev (j.base.LinOrbit p.feed p.run) := by
  obtain ⟨M, _, he⟩ := hp.tail
  obtain ⟨_, _, h⟩ := snap_estimate c (c.r+18000) (by omega)
  evt [hp.lin, hp.periodic, he] with hl hg hb
  refine ⟨hl, ?_, fun _ => rfl, hg.1⟩
  have hzero : 0 ≤ M := (norm_nonneg _).trans (hb.bound [] (by simp) 0)
  obtain ⟨v, hv, ha⟩ := h 0 _ 0 _ hb (by simpa)
  refine Snap.Has.lower ?_ (show work c ≤ c.r+18000 by unfold work; omega)
  exact Snap.hasC_iff.mpr ⟨v, ⟨_, hv⟩, ha.mono (fun _ h => h.1.1)⟩

/-! ### The history estimates -/

lemma box (h : j.Scene) : Box j.box := by
  obtain ⟨_, hv⟩ := h
  exact Box.of_axis hv.compact (fun x hx => (hv.packed x hx).1)

variable {L : Scale}

lemma lab_domain {p : Play c} : p.lab univ ⊆ p.domain := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨x, hx.1, rfl⟩

section
variable [c.Ready] (hj : j.Testable) (hs : j.base.Stable)
    (hp : Probe.Good j K b p)
    {r : ℋ (Run c ℝ)} (ho : Ev (j.base.LinOrbit (.ofProfile p.profile) r))
include hj hs hp ho

/-- Response meets the upgrade hypotheses in a larger scale, using the orbit
bound on the profile and turning polynomial costs into subpowers. -/
lemma history (hk : L.Bd 0 K.val) :
    History L.g j.D j.base univ 1 (.ofProfile p.profile) r := by
  have hB := box hj.scene
  obtain ⟨R, _, hR⟩ := hs.orbit_bound hj.deck.host hB
  obtain ⟨M, hm, he⟩ := hp.msg (profileReg c)
  have hd : L.g.Dom (R*M) 1 := by dominance only [hm.boost hk]
  have hb : Ev (j.base.OrbitBound (.ofProfile p.profile) r (R*M)) := by
    evt [ho, hp.profile, he] with ho hv hf
    exact hR _ _ _ ho hv.1 rfl ⟨show ‖(0 : Cyl.Rates)‖ ≤ M by simpa using hf.nonneg, hv.2,
      hf, CBd.zero.mono hf.nonneg⟩
  have hf := hp.profile
  refine History.of_orbit (Ev.all hj.deck.host) (Ev.all Past.univ) hd ho
    (hf.mono fun h => .ofProfile h.1) hb (Ev.all rfl) ?_
    (contained hj.scene (hf.mono fun h => h.2))
    (hf.mono fun h => fits_low hj.deck.sound hj.scene h.2)
  intro y
  refine Gauge.Sym.of_fin fun n _ => ?_
  obtain ⟨M, hm, he⟩ := hp.msg n
  exact (Gauge.Sym.of_cb he y).mono (by dominance only [hm.boost hk])

/-- Another use of the orbit bound, on the difference; here the input
is just forcing, negligible. -/
lemma error (hf : CNeg L (c.r + 18000) p.force)
    (y : ℋ Pt) (hy : Ev (y ∈ j.base.lab univ)) :
    L.Negl (r.g y - p.g y) := by
  obtain ⟨R, _, hR⟩ := hs.orbit_bound hj.deck.host (box hj.scene)
  obtain ⟨M, hm, he⟩ := hf
  have hb : Ev (‖r.g y - p.g y‖ ≤ R*M) := by
    evt [ho, hp.profile, probe_orbit hp, he, hy] with ho hv hp he hy
    have hor := orbit_sub hj.deck.host hv.1 hv.1 ho hp
    have e : Feed.ofProfile p.profile - p.feed = (0, 0, -p.force) := by
      simp [Feed.ofProfile, Probe.feed]
    rw [e] at hor
    have hd := he.neg.lower (show workHi c + 500 ≤ c.r + 18000 by unfold workHi; omega)
    have h0 : ‖(0 : Cyl.Rates)‖ ≤ M := by simpa using he.nonneg
    exact (hR _ _ M hor Source.Valid.zero rfl ⟨h0, show tsupport (0 : Source.Profile) ⊆ _ by simp,
      CBd.zero.mono he.nonneg, hd⟩).g [] (by simp) y (lab_domain hy)
  dominance only [hm, hb]

end

/-- The actual orbit on the probe profile tracks through every
fixed jet at points where the probe already has an oscillatory
bound. (The latter hypothesis will be immediate from the image.) -/
theorem audition [c.Ready] (hj : j.Testable) (hs : j.root.Stable)
    (hp : Probe.Good j K b p) {x : Pt} (hx : j.base.psi x ∈ interior j.arena)
    (h : ∀ y : ℋ Pt, Cv y x → K.g.Sym ⊤ p.g y (fun _ => K.val) 1)
    {r : ℋ (Run c ℝ)} (ho : Ev (j.root.orbit.LinOrbit (.ofProfile p.profile) r))
    {y : ℋ Pt} (hy : Cv y x) (a : ℝ) :
    K.g.Sym ⊤ (r.g - p.g) y 1 (K.val ^ a) := by
  have hd := hj.deck
  have hs' : j.base.Stable := Aug.Play.Stable.restrict hs hd.good.host
    (d := j.D.wedge) (fun _ h => h.1.1) hd.host
  have ho' := ho.mono fun h => restrict (j := j) h
  obtain ⟨M, hm, he⟩ := hp.force
  obtain ⟨L, hk, hM⟩ := K.exists_bigger_negl (fun _ : Unit => M) (fun _ => hm)
  have hr := history hj hs' hp ho' hk
  refine rescue hy hk (fun z hz => ?_) (fun z hz => ?_) a
  · exact (upgrade_local hd hx hr hz).sub (loosen hk (h _ hz))
  · exact error hj hs' hp ho' ⟨M, hM (), he⟩ z (hz.ev (lab_near hd hx))

end

/-! ## Reading from a packet -/

local notation "k" => (K.val)

lemma read (w : ℝ) {b : ℋ ℂ} {φ : ℋ (Pt → ℝ)} {x : ℋ Pt}
    {v : ℋ TenF} {r : ℋ (Aug.Run c ℝ)}
    (hb : K.g.Dom b 1) (hφ : K.g.Sym ⊤ φ x 1 1)
    (hv : K.g.Sym ⊤ v x 1 1)
    (he : K.g.Sym ⊤ (r.g - line k w b φ v) x (fun _ => k) (a k))
    (n : ℕ) :
    K.g.Dom
      (readout n k r x - planeJet n w (grad4 φ x) (v x) (b * tone k w φ x))
      (a k) := by
  have hv' : K.g.Sym ⊤ (tensor v) x 1 1 := hv.clm unpackCLM
  have he' : K.g.Sym ⊤ (tensor r.g - line k w b φ (tensor v)) x (fun _ => k) (a k) :=
    he.clm unpackCLM
  refine Gauge.Dom.pi fun u => ?_
  have h := jet w hb hφ hv' he' (List.ofFn u)
  simp only [List.length_ofFn, List.map_ofFn, List.prod_ofFn] at h
  exact h

/-! ### Site geometry and decoded labels -/

structure Anchor (v : j.Venue) (i : j.Id) (x : Pt) : Prop where
  sound : v.Sound
  deck : j.root.Deck j.D
  inside : j.base.psi x ∈ interior j.arena
  core : j.base.psi x ∈ (j.beam i).punct j.G 0

lemma away {W : Set Pt} {x : Pt} {y : ℋ Pt} (hy : Cv y x)
    (h : ∀ᶠ z in 𝓝 x, z ∉ W) : Job.Away W y := by
  obtain ⟨d, hd, hd'⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨d/2, half_pos hd,
    (hy.ev (Metric.ball_mem_nhds x (half_pos hd))).mono fun hy z hz => ?_⟩
  by_contra! hn
  exact hd' (show z ∈ Metric.ball x d from by vprice only [hy, hn]) hz

/-- In lab coordinates (also `slot`, `amp`). -/
def phase (j : Job c) (i : j.Id) : Pt → ℝ := (j.beam i).phase ∘ j.base.psi
def slot (j : Job c) (i : j.Id) : Pt → Pt := (j.beam i).dec ∘ j.base.psi

def amp (v : j.Venue) (i : j.Id) (x : Pt) (m : Fin 2) : Ten ℝ :=
  pullSym (jac j.base.psi x) (v.amp i (j.base.psi x) m)

/-- Modulate the amplitude with a label-space bump. -/
def sig (v : j.Venue) (i : j.Id) (m : Fin 2) (d : ℝ) (z : Pt) : TenF :=
  fun x => envelope d z (slot j i x) • amp v i x m

variable {i : j.Id} {v : j.Venue} {x : Pt}

namespace Anchor

variable (h : Anchor v i x)
include h

lemma width : j.w ≤ 32*j.w := by price only [h.sound.pos]

lemma beam : (j.beam i).Good j.G j.arena j.w := (h.sound.beam i).mono h.width

lemma mem : j.base.psi x ∈ (j.beam i).punct j.G j.w :=
  Beam.punct_mono h.sound.pos.le h.core

lemma arena : j.base.psi x ∈ j.arena := interior_subset h.inside

lemma near : ∀ᶠ z in 𝓝 (j.base.psi x), z ∈ (j.beam i).punct j.G j.w :=
  mem_interior_iff_mem_nhds.mp (h.beam.punct_interior h.sound.pos h.core
    (h.beam.time_lt (Beam.punct_tube h.mem) (subset_closure h.arena)))

lemma no_vertices : ∀ᶠ z in 𝓝 (j.base.psi x), z ∉ j.vertices j.w := by
  refine h.near.mono fun z hz => ?_
  rintro ⟨l, n, t, e, ht⟩
  obtain ⟨rfl, hn⟩ := h.sound.isolated i l (-n) z
    (.inl (Beam.punct_tube (Beam.punct_mono h.width hz)))
    (.inl (e.symm ▸ (h.sound.beam l).pos_mem (ht.trans h.width)))
  rw [hn, j.echo_zero] at e
  exact h.beam.noVertex _ ht (e ▸ hz)

lemma optic {y : ℋ Pt} (hy : Cv y (j.base.psi x)) :
    j.Optic y ∧ Ev (y ∈ (j.beam i).tube j.G j.w) := by
  have ha := hy.ev (mem_interior_iff_mem_nhds.mp h.inside)
  have ht := (hy.ev h.near).mono fun hy => Beam.punct_tube hy
  exact ⟨⟨⟨ha, away hy (h.no_vertices.mono fun _ hz he =>
    hz (Job.vertices_mono h.sound.pos.le he))⟩, away hy h.no_vertices,
    ht.mono fun h => Job.tube_tubes h⟩, ht⟩

variable [c.Ready]

lemma post {y : ℋ Pt} (hy : Cv y x) : Cv (j.base.psi y) (j.base.psi x) :=
  hy.post (psi_reg h.deck _).continuousAt

lemma label {y : ℋ Pt} (hy : Cv y x) : Cv (slot j i y) (j.beam i).o :=
  Pulse.dec_nominal h.sound h.core ▸ (h.post hy).post (h.beam.dec_reg h.mem).continuousAt

/-- At equal times, spatial separation implies label separation, by
smoothness of firing here. -/
lemma separation :
    ∃ M : ℝ, 0 < M ∧
      ∀ y z : ℋ Pt, Cv y x → Cv z x → Ev (y 0 = z 0) →
      Ev (dist y z ≤ M * dist (slot j i y) (slot j i z)) := by
  let r (y : Pt) := (slot j i y, j.base.psi y 0)
  let f (p : Pt × ℝ) := j.base.phi ((j.beam i).a.fire j.G p.1 p.2)
  have hf : CAt ⊤ f (r x) := by
    have hm := h.beam.mem h.mem
    exact ContDiffAt.comp _ (h.deck.phi _ trivial)
      ((h.beam.clear _ hm _ h.mem.1).fire_reg (h.beam.launch hm))
  have hr (y : ℋ Pt) (hy : Cv y x) : Cv (r y) (r x) :=
    (h.post hy).post ((h.beam.dec_reg h.mem).continuousAt.prodMk (continuous_apply 0).continuousAt)
  have he (y : ℋ Pt) (hy : Cv y x) : Ev (f (r y) = y) :=
    ((h.post hy).ev h.near).mono fun hy =>
      (congrArg j.base.phi (h.beam.fire_dec hy)).trans (h.deck.host.solves.charts.phi_psi _)
  obtain ⟨M, S, hs, hl⟩ := (hf.of_le (by simp)).exists_lipschitzOnWith
  refine ⟨M + 1, by positivity, fun y z hy hz ht => ?_⟩
  evt [(hr _ hy).ev hs, (hr _ hz).ev hs, he _ hy, he _ hz, ht] with hy hz ey ez ht
  have hh := hl.dist_le_mul _ hy _ hz
  rw [ey, ez] at hh
  simp only [r, Prod.dist_eq, Aug.Play.psi_time, ht, dist_self, sup_of_le_left dist_nonneg] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg)

/-- Choose narrow enough width `d` so among these points, the bump
selects for its center. -/
lemma width_for {δ : ℋ ℝ} (hd : Ev (0 < δ)) (hb : K.Bd 0 δ⁻¹) :
    ∃ d : ℋ ℝ, Ev (d ∈ Ioc 0 (j.w/8/8)) ∧ K.g.Dom d⁻¹ 1 ∧
      ∀ y z : ℋ Pt, Cv y x → Cv z x → Ev (z 0 = y 0 ∧ δ ≤ dist z y) →
        Ev (envelope d (slot j i y) (slot j i z) = 0) := by
  obtain ⟨M, hm, hM⟩ := h.separation
  have hw : 0 < j.w/8/8 := by price only [h.sound.pos]
  let d : ℋ ℝ := min (j.w/8/8) (δ/M)
  have he : Ev (d ∈ Ioc 0 (j.w/8/8)) :=
    hd.mono fun h => ⟨lt_min hw (div_pos h hm), min_le_left ..⟩
  refine ⟨d, he, ?_, fun y z hy hz ht => ?_⟩
  · unfold d
    dominance only [hd, hb, hm, hw]
  · evt [he, ht, hM z y hz hy (ht.mono fun h => h.1)] with he ht hM
    by_contra hn
    have hlt := (lt_div_iff₀' hm).mp ((envelope_support he.1 hn).trans_le (min_le_right ..))
    exact hlt.not_ge (ht.2.trans hM)

lemma slot_reg : CAt ⊤ (slot j i) x :=
  (h.beam.dec_reg h.mem).comp x (psi_reg h.deck _)

lemma phase_reg : CAt ⊤ (phase j i) x :=
  (h.beam.phase_reg h.mem).comp x (psi_reg h.deck _)

omit [c.Ready] in
lemma patch : j.base.psi x ∈ j.arena ∩ (j.beam i).punct j.G (8 * j.w) :=
  ⟨h.arena, Beam.punct_mono (by price only [h.sound.pos]) h.core⟩

lemma amp_reg (m : Fin 2) : CAt ⊤ (fun y => amp v i y m) x := by
  have hp := psi_reg h.deck x
  have ha := (h.sound.voice h.deck).regular i _ h.patch
  simp only [amp, pullSym_apply]
  have hb : CAt ⊤ (fun y => v.amp i (j.base.psi y) m) x :=
    (contDiffAt_apply _ _ m _).comp x (ha.comp x hp)
  exact (hb.unpack.pull (jac_reg («k» := ⊤) hp)).pack

lemma stereo : Stereo (j.root.g .inner x) (grad4 (phase j i) x) (amp v i x) := by
  have hp : CAt 1 j.base.psi x := (psi_reg h.deck x).lower le_top
  have e : pullSym (jac j.base.psi x) (j.base.pull (j.base.psi x)) = j.root.g .inner x :=
    lab_cancel h.deck j.base.g x
  rw [← e, phase, pull_cov_grad hp.diff1 ((h.beam.phase_reg h.mem).diff le_top)]
  exact ((h.sound.voice h.deck).wave i _ h.patch).pull (psi_det h.deck x)

lemma sig_sym (m : Fin 2) {d : ℋ ℝ} (hd : K.g.Dom d⁻¹ 1) (z : ℋ Pt)
    {y : ℋ Pt} (hy : Cv y x) :
    K.g.Sym ⊤ (sig v i m d z) y 1 1 := by
  have hs : K.g.Sym ⊤ (slot j i) y 1 1 := fixed_sym h.slot_reg hy
  have he := (envelope_sym z _ (fun _ => hd)).comp hs.drift.fits_one
  exact (he.smul (fixed_sym (h.amp_reg m) hy)).mono (by dominance only)

end Anchor

/-! ### Lab expression for the probe -/

/-- Scalar calculation: multiply the leading estimate back by the
carrier and take real part; this gives the analogous oscillatory
estimate on the first probe. -/
lemma restore (v : j.Venue) (i : j.Id) (z : Pt) (d : ℝ) (b : ℂ) (m : Fin 2)
    (k₀ w : ℝ) (p r : Probe) (y : Pt) (s : IdS) :
    (tone k₀ w (phase j i) y *
      ((Probe.unphase j (k₀*w) i p r - Pulse.packet v i z d (Pi.single m b))
        (j.base.psi y) s)).re =
      p.h j (j.base.psi y) s -
        (b * tone k₀ w (phase j i) y).re *
          (envelope d z (slot j i y) * v.amp i (j.base.psi y) m s) := by
  have he : tone k₀ w (phase j i) y *
      Complex.exp (-Complex.I * (k₀*w : ℝ) * (j.beam i).phase (j.base.psi y)) = 1 := by
    rw [tone, ← Complex.exp_add, phase, Function.comp_apply]
    simp only [Complex.ofReal_mul]
    convert Complex.exp_zero using 2
    ring
  have hb (A : Fin 2 → Ten ℝ) : blend A (Pi.single m b) s = b * (A m s) := by
    unfold blend
    rw [Finset.sum_eq_single_of_mem m (Finset.mem_univ _)]
    · simp
    · intro l _ h
      rw [Pi.single_eq_of_ne h, zero_smul]
  simp only [Pi.sub_apply, Probe.unphase, Pulse.packet, Pi.smul_apply, smul_eq_mul,
    hb, mul_sub]
  rw [← mul_assoc, he, one_mul, Complex.sub_re, ← Complex.re_mul_ofReal,
    Complex.real_smul, Complex.ofReal_mul, slot, Function.comp_apply]
  congr 2
  ac_rfl

namespace Anchor

variable [c.Ready] (h : Anchor v i x)
    {z : ℋ Pt} {d : ℋ ℝ} {b : ℋ ℂ} {m : Fin 2} {w : ℝ} {p r : ℋ Probe}
    (hl : Probe.Leading j K w i p r (Pulse.packet v i z d (Pi.single m b)))
include h

lemma phase_sym {y : ℋ Pt} (hy : Cv y x) :
    K.g.Sym ⊤ (phase j i) y 1 1 :=
  fixed_sym h.phase_reg hy

include hl

/-- Thus probe has a leading `line`, transforming also to lab. -/
lemma play {y : ℋ Pt} (hy : Cv y x) :
    K.g.Sym ⊤ (p.g - line k w b (phase j i) (sig v i m d z)) y
      (fun _ => k) (a k) := by
  obtain ⟨ho, ht⟩ := h.optic (h.post hy)
  have hρ := j.ρ_local (G := K.g) h.deck.sound h.arena.2 (h.post hy) j.m
  have hc := j.cost_local (G := K.g) h.deck.sound h.arena.2 (h.post hy)
  have hp := psi_reg h.deck x
  have hs : K.g.Sym ⊤ j.base.psi y 1 1 := fixed_sym hp hy
  have hh := ((hl _ ho ht).cost hc).mono
    (show K.g.Dom _ (a k) by dominance only [hρ])
  have ha := (hh.comp hs.drift.fits_one).cost_iso K.one_dom
  have he : K.g.Sym ⊤
      (fun t => p.h j (j.base.psi t) - (b * tone k w (phase j i) t).re •
        envelope d z (slot j i t) • v.amp i (j.base.psi t) m)
      y (fun _ => k) (a k) := by
    refine Gauge.Sym.pi fun s => ?_
    have hh := ((tone_sym w K (h.phase_sym hy)).mul (ha.apply s)).clm Complex.reCLM
    simp only [one_mul] at hh
    exact hh.congr (Ev.all (Eventually.of_forall (fun _ => (restore ..).symm)))
  refine (pull_sym he ((fixed_sym (jac_reg («k» := ⊤) hp) hy).cost_iso K.one_dom)).congr ?_
  refine Ev.all (Eventually.of_forall (fun t => ?_))
  simp only [Pi.sub_apply, line, sig, amp, Probe.h, map_sub, map_smul, lab_cancel h.deck]

/-- Scaled reading on actual response given by this leading line's
plane jet, up to small error. -/
lemma result (hj : j.Testable) (hs : j.root.Stable) {w₀ : ℝ} (hp : Probe.Good j K w₀ p)
    {r' : ℋ (Aug.Run c ℝ)}
    (hr : Ev (j.root.orbit.LinOrbit (.ofProfile p.profile) r'))
    (hb : K.g.Dom b 1) (hd : K.g.Dom d⁻¹ 1)
    {y : ℋ Pt} (hy : Cv y x) (n : ℕ) :
    UCAt ⊤ r'.g y ∧ K.Bd (-1/8)
      (readout n k r' y - planeJet n w (grad4 (phase j i) y)
        (sig v i m d z y) (b * tone k w (phase j i) y)) := by
  have hf (u : ℋ Pt) (hu : Cv u x) : K.g.Sym ⊤ p.g u (fun _ => k) 1 := by
    have ha : K.g.Dom (a k) 1 := by unfold a; dominance only
    simpa using! ((h.play hl hu).mono ha).add
      (line_sym w hb (h.phase_sym hu) ((h.sig_sym m hd z hu).cost_iso K.one_dom))
  have he := (audition hj hs hp h.inside hf hr hy (-(1/4))).cost_iso K.one_dom
  constructor
  · simpa using! he.uc.add (hf y hy).uc
  have he' := he.add (h.play hl hy)
  have hd := read w hb (h.phase_sym hy) (h.sig_sym m hd z hy)
    (r := r') (by simpa [a] using! he') n
  unfold a at hd
  dominance only [hd]

end Anchor

lemma cv_plane (w : ℝ) (b : ℂ) (n : ℕ) {φ : Pt → ℝ} {u : Pt → Ten ℝ}
    (hp : CAt ⊤ φ x) (hu : CAt ⊤ u x) {y : ℋ Pt} (hy : Cv y x) :
    Cv (planeJet n w (grad4 φ y) (u y) b) (planeJet n w (grad4 φ x) (u x) b) := by
  apply hy.post (f := fun z => planeJet n w (grad4 φ z) (u z) b)
  exact planeJet_cont n w
    (continuousAt_pi.mpr fun i => (hp.pd i (l := ⊤) le_top).continuousAt)
    hu.continuousAt continuousAt_const

lemma single_dom {b : ℋ ℂ} (hb : K.g.Dom b 1) (m : Fin 2) :
    K.g.Dom (Pi.single m b : ℋ (Fin 2 → ℂ)) 1 := by
  refine Gauge.Dom.pi fun l => ?_
  by_cases hm : l = m
  · simpa [hm]
  · simp only [Pi.single_eq_of_ne hm]
    exact .zero

end

-- end internal

/-- Linearized jet steering at a gate. Given an interior site `x` on
the nominal ray (off vertex), we have a pair of polarizations for the
wave covector. Target a point `y` infinitesimally near `x`; choose
polarization index, complex coefficient and frequency factor. There is a
profile such that for actual responses, all scaled derivatives at the target
hit (up to vanishing error) that plane jet. The scaled derivatives are small
with a power gain at other such points on the same slice and at least
spacing `δ` away (inverse at most subpower, chosen before the profile). -/
public theorem gate [c.Ready] {j : Job c}
    (hj : j.Testable) (hs : j.root.Stable) (i : j.Id) (x : Pt)
    (hx : j.base.psi x ∈ interior j.arena ∩ (j.beam i).punct j.G 0) :
    ∃ v, Stereo (j.root.g .inner x) (gateQ j i x) v ∧
      ∀ (m : Fin 2) (w : ℝ), 0 < w → ∀ (a : ℂ) (K : Scale) (d : ℕ)
        (y : ℋ Pt) (_ : Cv y x)
        (δ : ℋ ℝ) (_ : Ev (0 < δ)) (_ : K.Bd 0 (δ⁻¹)),
      ∃ f : ℋ Source.Profile, Gift K j.box d f ∧
        ∀ r : ℋ (Aug.Run c ℝ), Ev (j.root.orbit.LinOrbit (.ofProfile f) r) →
        (∀ z : ℋ Pt, Cv z x → UCAt ⊤ r.g z) ∧
        ∀ n : ℕ, Cv (readout n K.val r y) (planeJet n w (gateQ j i x) (v m) a) ∧
          ∀ z : ℋ Pt, Cv z x → Ev (z 0 = y 0 ∧ δ ≤ dist z y) →
            K.Bd (-1/8) (readout n K.val r z) := /-impl-/ by
  obtain ⟨v, hv⟩ := hj.scene
  have h : Anchor v i x := ⟨hv, hj.deck, hx.1, hx.2⟩
  refine ⟨_, h.stereo, ?_⟩
  intro m w hw a K n₀ y hy δ hδ hδ'
  -- Bump isolation, and phase correction at y.
  obtain ⟨d, hd, hd', hz⟩ := h.width_for hδ hδ'
  let b : ℋ ℂ := a / tone K.val w (phase j i) y
  have hb : K.g.Dom b 1 :=
    Gauge.Dom.of_norm (by
      simpa only [b, tone, norm_div, Complex.norm_exp_ofReal_mul_I, div_one] using
        (Gauge.Dom.const (G := K.g) a).norm)
  -- Produce packet and apply reading lemma.
  have hy' : Cv (slot j i y) (j.beam i).o := h.label hy
  obtain ⟨p, r, hp, _, hp', _, hl⟩ := Pulse.play hj i ⟨by price only [hv.pos], le_rfl⟩
    hy' hd hd' (single_dom hb m) hv n₀ hw.ne'
  refine ⟨p.profile, ⟨hp.profile, hp.msg, hp'⟩, ?_⟩
  intro s hs'
  have read := fun (z : ℋ Pt) (hz : Cv z x) =>
    h.result hl hj hs hp hs' hb hd' hz
  refine ⟨fun z hz => (read z hz 0).1, fun n => ⟨?_, fun z hyz he => ?_⟩⟩
  · refine (cv_plane w a n h.phase_reg (h.amp_reg m) hy).perturb_bd
      (K := K) (b := -1/8) ?_ (by norm_num)
    simpa only [sig, envelope_center, one_smul, b, tone,
      div_mul_cancel₀ _ (Complex.exp_ne_zero _)] using (read y hy n).2
  · have hn := (read z hyz n).2
    have hv : Ev (envelope d (slot j i y) (slot j i z) = 0) := hz y z hy hyz he
    refine hn.congr (hv.mono fun e => ?_)
    have he' : unpack (0 : Ten ℝ) = 0 := rfl
    funext
    simp [sig, e, planeJet, HTape.pure, he']

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Carve
