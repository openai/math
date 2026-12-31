module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Carve.Pitch
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery.Game
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery.Provision
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcImplicit
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcInterpolate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDCoord
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcReprice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcTapeDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.GeoTensorSymBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.Charts.ChartRoundTrip
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.PolyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAxisAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Carve.Rinse
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondExteriorPatch
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery.Top
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.SecondFlightAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.Cost
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.NearVertices
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondPinnedBase
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SecondPinnedChanges
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondPinnedTransfer
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailUpgrade
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTubeAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondVenueAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.E5.Geometry
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI

/-!
# Corrected readings and soft exterior extension

The `Concert` assumption supplies a single job, its approximate solution
(from packet launch), and a correction via the finite-order pin. For
`m` high we run the tail upgrade on it, locally obtaining negligibility
of lab differences through the measured order (even above the pin's
regularity). So we can work out jet steering using the uncorrected play.

For the extension we use duty support on two kinds of sets:
* at the focus (or its echoes) we use time support;
* on the exterior seam the oscillations have spatially transverse phase,
  so we can use the associated thin spatial support at each exterior time.

We check precisely the hypotheses of the soft rinsing procedure, obtaining
new stable stations that both realize these readings and are soft changes
of the original.
For continuity in the disk construction we also two-point the
correction comparison: monitor-negligible differences give negligible
differences in these jets (`listens`).
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Carve

set_option autoImplicit false
set_option synthInstance.maxSize 512
open scoped Accelerate

open scoped Dominance EvRW Price

open Set Filter Topology
open Focus ER Veil Aug
open Tail Cyl

variable {c : Source.Config} {m : ℕ} {j : Job c} {v : j.Venue} {i : j.Id}
    {K N : Scale} {u : ℋ (Payload m)} {p q : ℋ (Play c)}

/-- Raw solution p with corrected solution q. -/
public structure Concert (m : ℕ) (v : j.Venue) (i : j.Id) (K N : Scale)
    (u : ℋ (Payload m)) (p q : ℋ (Play c)) : Prop extends Gig m v i K N u p where
  prov : Surgery.Provision j v K p q
  cost (y : ℋ (X 3)) :
    K.g.Sym ⊤ (q.profile - j.root.profile) y (fun _ => K.val) ((K.val^m)⁻¹)

variable [c.Ready]

local notation "k" => K.val
local notation "spot" => site j i
local notation "dr" => j.drift k
variable {H : Scale} {x : ℋ Pt} {x₀ : Pt}

section

variable {G : Gauge} {ℓ : ℕ∞}

public lemma sym_val {E F ι : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℋ (E → F)} {x : ℋ E} {s : ℋ ℝ} (hf : UCAt 0 f x) (hv : G.Dom (f x) s) :
    G.Sym 0 f x 1 s := by
  refine .along_mk hf ?_
  rintro (_|_) hw
  · exact hv
  · simp at hw

lemma fast_pull {f : ℋ TenF} {s : ℋ ℝ} {ψ : ℋ VecF}
    (hp : N.g.Drift (ℓ+1) ψ x 1 1)
    (hf : N.g.Sym ℓ f (ψ x) (fun _ => k) s) :
    N.g.Sym ℓ (pullTen ψ f) x (fun _ => k) s := by
  have hj : N.g.Sym ℓ (jac ψ) x (fun _ => k) 1 :=
    (hp.along_jac le_rfl).cost_iso K.one_dom
  have ha := hf.comp ((hp.lower le_self_add).raise_unit K.one_dom).fits_inv
  exact ((ha.along_unpack.pull hj).along_pack).mono (by dominance only)

lemma step {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℋ (Pt → F)}
    {y : ℋ Pt} {s : ℋ ℝ}
    (hf : ∀ z : ℋ Pt, Cv z x₀ → G.Sym 1 f z 1 1)
    (hx : Cv x x₀) (hy : Cv y x₀) (hd : G.Dom (y-x) s) :
    G.Dom (f y - f x) s := by
  refine (Gauge.dom_segment (s := 1) ?_).trans (by simpa using hd.norm)
  intro z hz
  have h := hf z (cv_segment hx hy hz)
  exact ⟨h.uc.diff le_rfl, fun i => h.along_bound [i] (by simp)⟩

end

/-! ## Listening through jet order -/

section
variable (h : Companion v K p q)
include h

lemma psi_cv (hx : Cv x x₀) : Cv (q.psi x) (j.base.psi x₀) :=
  (Surgery.cvjet_drift (h.sym_psi _) ((h.deck.psi _ trivial).lower le_top) hx).val

lemma phi_cv (hx : Cv x x₀) : Cv (q.phi x) (j.base.phi x₀) :=
  (Surgery.cvjet_drift (h.sym_phi _) ((h.deck.phi _ trivial).lower le_top) hx).val

lemma psi_site (hx : Cv x spot) : Cv (q.psi x) (j.vertex i) :=
  h.baseCharts.psi_phi (j.vertex i) ▸ psi_cv h hx

omit [c.Ready] in
lemma vertex (i : j.Id) : j.vertex i ∈ interior j.arena := by
  have h := h.guard
  refine (h.core i (h.core_iff.mpr ?_)).1
  rw [Job.vertex, Axis.localize_pos]
  have ht : 0 < v.T := by price only [h.pos, h.narrow]
  simpa [diamond, radius] using ht.le

lemma near_site (hx : Cv x spot) :
    Ev (q.psi x ∈ interior j.arena) :=
  (psi_site h hx).ev (isOpen_interior.mem_nhds (vertex h i))

end

/-- Lab metric bound one order past the jet, for use in interpolation.
For high jets this is where we use wedge regularity upgrade. -/
structure Readable (m : ℕ) (v : j.Venue) (i : j.Id) (K : Scale)
    (p q : ℋ (Play c)) : Prop extends Companion v K p q where
  lab {H : Scale} (hH : H.Bd 0 K.val) {x : ℋ Pt} (hx : Cv x (site j i)) :
    H.g.Sym ↑(m+1) q.g x 1 1

public abbrev listened (j : Job c) (p : Play c) := p.monitor j.base.toStage

namespace Readable

variable {p' q' : ℋ (Play c)}
  (h : Readable m v i K p q) (h' : Readable m v i K p' q')
  (hH : H.Bd 0 K.val)
  (he : H.Negl (listened j q' - listened j q))

include h h' hH he

lemma lab_negl (hx : Cv x spot) : H.Negl (q'.g x - q.g x) := by
  intro r
  let z : ℋ Pt := q.psi x
  have hd := (h'.displays.2.sub h.displays.2).bd.mp (he r).snd (z 0) (Ev.all trivial)
  obtain ⟨-, a, ha, hv⟩ := h.origin (z 0)
  have hm := (ChartsDelta.pair z hv (h.originCv _ ha) (h'.originCv _ ha)
    (boost hH (h.slotsK _)) (boost hH (h'.slotsK _)) hd).sub.val
  have hw := near_site h.toCompanion hx
  have hz : Cv z (j.vertex i) := psi_site h.toCompanion hx
  have hb := ((h'.displays.1.sub h.displays.1).bd.mp (he r).fst z
    (hw.mono fun h => ⟨(interior_subset h).1, trivial⟩)).val
  change H.g.Dom (q'.g (q'.phi z) - q.g (q.phi z)) _ at hb
  have ha := step (fun y hy => (h'.lab hH hy).lower (by norm_cast0; omega))
    (phi_cv h.toCompanion hz) (phi_cv h'.toCompanion hz) hm
  evrw [(h.solves.mono fun hs => (hs.charts.phi_psi x).symm)]
  exact .of_dom (by simpa using hb.sub ha)

lemma gap (r : ℝ) : H.g.Sym m (q'.g - q.g) spot 1 (H.val^r) := by
  have ha (x : ℋ Pt) (hx : Cv x spot) := (h'.lab hH hx).sub (h.lab hH hx)
  exact .along_mk ((ha _ cv_const).uc.lower (Nat.cast_le.mpr le_self_add)) fun w hw =>
    (sharpen cv_const hH ha (fun _ => h.lab_negl h' hH he)
      (Nat.lt_succ_of_le (Nat.cast_le.mp hw)) r).dom

end Readable

/-! ## The raw metric on the site monad -/

namespace Concert
open scoped Source.Config
variable (h : Concert m v i K N u p q)
include h

omit [c.Ready] in
lemma comp : Companion v K p q :=
  h.prov.companion

omit [c.Ready] in
public lemma host : PolyHost K j.base.toStage q := h.prov.correction.host

lemma site_base : CAt ⊤ j.base.g spot :=
  interior_subset (h.deck.lab ⟨_, interior_subset (vertex h.comp i), rfl⟩)

lemma phi_base : CAt ⊤ j.base.phi x₀ := h.deck.phi x₀ trivial
lemma psi_base : CAt ⊤ j.base.psi x₀ := h.deck.psi x₀ trivial

local notation "δ" => N.val⁻¹
local notation "size" => (a k ^ j.order)
local notation "err" => (size * a k ^ (1/4 : ℝ))
local notation "line" => v.center k (harp j k δ u) i
local notation "song" => Choir.lab v i k δ u
local notation "model" => (j.base.g + size • pullTen j.base.psi line)
local notation "fast" => (fun _ : Fin 4 => k)

lemma raw (hx : Cv x spot) : K.g.Sym ⊤ p.g x fast 1 := by
  have hz := psi_site h.comp.refl hx
  have ha := boost h.duty.slower (h.vertex_est hz (r := 0) (.inl le_rfl))
  have hb : K.g.Dom (fee K N 0) 1 := by simp only [fee, Real.rpow_zero]; dominance only
  have hd : K.g.Sym ⊤ j.base.pull (p.psi x) 1 1 :=
    (fixed_sym h.site_base (hz.post h.phi_base.continuousAt)).along_pull
      (fixed_sym h.phi_base hz).drift le_top
  have hg := fast_pull ((h.comp.full x).psi.lower le_top)
    ((ha.mono hb).along_add (hd.cost_iso K.one_dom))
  evrw [(h.comp.refl.solves.mono fun hs => (lab_round_trip hs.charts p.g).symm)]
  exact hg

lemma wave (hx : Cv x spot) : K.g.Sym ⊤ (pullTen j.base.psi line) x fast 1 := by
  have hz := hx.post h.psi_base.continuousAt
  rw [h.psi] at hz
  exact fast_pull ((fixed_sym h.psi_base hx).drift.lower le_top)
    (boost h.duty.slower (Choir.center_sym h.toStage h.duty h.ok hz))

lemma model_cost (hx : Cv x spot) :
    K.g.Sym ⊤ model x fast 1 ∧ K.g.Sym 1 model x 1 1 := by
  have hw := (Gauge.Sym.const (Gauge.Dom.refl (a := size))).smul (h.wave hx)
  have hb : K.g.Sym ⊤ j.base.g x 1 1 := fixed_sym h.site_base hx
  refine ⟨(hb.cost_iso K.one_dom).add (hw.mono ?_), (hb.lower le_top).add ?_⟩
  · unfold a; dominance only [h.big]
  · refine .along_mk (hw.uc.lower le_top) fun w hl => ?_
    have hl : w.length ≤ 1 := by exact_mod_cast hl
    refine (hw.bound_iso w le_top).trans ?_
    unfold a
    dominance only [hl, h.big]

lemma inside_cut (hx : Cv x spot) (hb : K.g.Dom (x - spot) k⁻¹) :
    Ev (radius ((j.beam i).a.localize (p.psi x)) ≤ a k ^ 3) := by
  have hz := psi_site h.comp.refl hx
  have hd : K.g.Dom (p.psi x - j.vertex i) k⁻¹ := by
    have hb' := step (fun y hy => fixed_sym (h.psi_base.lower le_top) hy) cv_const hx hb
    have ha : K.g.Dom dr k⁻¹ := by unfold Job.drift a; dominance only [h.big]
    simpa only [Pi.sub_apply, sub_add_sub_cancel, h.psi]
      using ((h.comp.full x).psi_sub.val.trans ha).add hb'
  have ha := Axis.GoodAt.localize_reg (x := j.vertex i) h.axis
  let y : ℋ (X 3) := X.tail ((j.beam i).a.localize (p.psi x))
  have hd : K.g.Dom y k⁻¹ := by
    have ht := X.contDiff_tail.contDiffAt.comp _ (CAt.lower ha (show 1 ≤ ⊤ from le_top))
    simpa [Job.vertex, Axis.localize_pos] using step (fun _ => fixed_sym ht) cv_const hz hd
  have he : Ev (Real.sqrt (Fintype.card (Fin 3)) * ‖y‖ ≤ a k ^ 3) := by
    unfold a
    dominance only [hd]
  exact he.mono fun hy => (len_le _).trans hy

/-- At order zero: transfer from aligned components to the lab model,
using the unit gradient to absorb movement of the argument. -/
lemma raw_value (hx : Cv x spot) (hb : K.g.Dom (x - spot) k⁻¹) :
    K.g.Dom ((p.g - model) x) err := by
  let z : ℋ Pt := p.psi x
  have hz : Cv z (j.vertex i) := psi_site h.comp.refl hx
  have ha := h.lead.center i z hz (h.inside_cut hx hb)
  have he : K.g.Sym 0 (pullTen p.phi p.g - pullTen j.base.phi model) z 1 err := by
    simp only [pullTen_add, pullTen_smul,
      h.comp.baseCharts.pull_phi_psi (by budget c []), ← sub_sub]
    exact sym_val (ha.uc.lower le_top) ha.val
  have A : K.g.Drift ⊤ j.base.phi z 1 1 := (fixed_sym h.phi_base hz).drift
  have d := h.comp.full z
  have ca : Cv (j.base.phi z) spot := hz.post h.phi_base.continuousAt
  have cb := phi_cv h.comp.refl hz
  have va := ((h.model_cost ca).2.lower (show 0 ≤ 1 by simp)).comp
    ((A.lower le_top).fits_one)
  have hb : K.g.Sym 0 (model ∘ p.phi - model ∘ j.base.phi) z 1 err := by
    have vb := ((h.model_cost cb).2.lower (show 0 ≤ 1 by simp)).comp
      ((d.phi.lower le_top).fits_one)
    refine sym_val (vb.sub va).uc ((step (fun _ hx => (h.model_cost hx).2) ca cb d.sub.val).trans ?_)
    unfold Job.drift a; dominance only
  have hc := h.comp.refl.solves.mono fun hs => hs.charts
  evrw [hc.mono fun hh => (hh.phi_psi x).symm]
  exact (he.along_transfer hb va d.phi A d.sub.drift (h.comp.full _).psi
    (hc.mono fun hh y => (hh.phi_reg y).diff (by budget c []))
    (hc.mono fun hh => hh.psi_phi) (hc.mono fun hh => hh.phi_psi)
    le_top (by unfold Job.drift a; dominance only)).val

lemma raw_error : K.g.Sym ⊤ (p.g - model) spot fast err := by
  have cv (x : ℋ Pt) (hd : K.g.Box fast (x-spot) 1) :
      Cv x spot ∧ K.g.Dom (x - spot) k⁻¹ := by
    have hb := (Gauge.Box.iso (Ev.all K.pos.ne')).mp hd
    have he : K.Bd (-1) (x - spot) := by dominance only [hb]
    exact ⟨Cv.perturb_bd cv_const he (by norm_num), by dominance only [he]⟩
  exact Gauge.renew_box (fun _ => Ev.all K.pos.ne')
    ⟨m+1, fun x hd => ((h.raw (cv _ hd).1).sub (h.model_cost (cv _ hd).1).1).mono
      (by unfold a; dominance only [h.order])⟩
    (fun _ hd => h.raw_value (cv _ hd).1 (cv _ hd).2)

/-! ## Lab control of the corrected metric

For low jets the companion estimates directly give one extra
derivative. For high jets use Carve.Jet's idea: the injection order
is then also high, giving access to wedge regularity upgrade. -/

public lemma around_lab (hx : Cv x spot) : Ev (x ∈ interior q.domain) := by
  evt [near_site h.comp hx, h.comp.solves, h.host.stage] with hw hs he
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [(hs.charts.psi_reg x).continuousAt (mem_interior_iff_mem_nhds.mp hw)] with y hy
  rw [hs.charts.mem_domain, he]; exact hy.1

lemma base_reg {x : ℋ Pt} (hx : Ev (x ∈ q.domain)) :
    Ev (CAt (mid c) j.base.g x) := by
  evt [h.prov.psi_domain hx, h.comp.solves] with hx hs
  apply h.deck.good.inner
  apply (hs.charts.psi_tube (by norm_num)).mp
  exact h.comp.inside hx

lemma base_pds (hx : Ev (x ∈ q.domain)) {w : List (Fin 4)} (hw : w.length ≤ mid c) :
    Ev (pds w (q.g - j.base.g) (q.phi (q.psi x)) =
      pds w q.g x - pds w j.base.g x) := by
  evt [h.comp.reg_g, h.base_reg hx, hx, h.comp.solves] with ha hb hx hs
  rw [hs.charts.phi_psi]
  have hw := Nat.cast_le (α := ℕ∞) |>.mpr hw
  exact pds_sub w ((ha _ hx).lower hw) (hb.lower hw)

lemma g_base {x : ℋ Pt} (hx : Ev (x ∈ q.domain)) (hm : c.W < m)
    (w : List (Fin 4)) (hw : w.length ≤ c.W) :
    Cv (pds w q.g x - pds w j.base.g x) 0 := by
  have hl : w.length < watch c := by budget c [hw]
  have hb := (h.comp.carve_duo (h.prov.psi_domain hx) h.big hl).2.along_bd w le_rfl
  rw [h.order] at hb
  push_cast at hb
  exact (hb.cv_of_neg (by price only [hw, hm])).congr_ev (h.base_pds hx (by budget c [hw]))

lemma slots_base (t : ℋ ℝ) (w : List Unit) (hw : w.length ≤ c.W) :
    Cv (pds w q.slots t - pds w j.base.slots t) 0 := by
  have hb := (h.comp.sym_slots t).along_bound w (by budget c [hw])
  have hz := (Scale.of_dom_bd hb (drift_mag K j).bd).cv_of_neg (by price only)
  exact hz.congr_ev (h.comp.solves.mono fun hs =>
    pds_sub w ((hs.reg.slots _ trivial).lower (by budget c [hw]))
      ((h.deck.slots _ trivial).lower le_top))

lemma nominal (hH : H.Bd 0 k) (hm : c.W < m) :
    Nominal H.g j.root j.D q := by
  have hn := h.deck.nominal H.g
  have hs : j.Scene := ⟨_, h.toSound⟩
  refine ⟨?_, hn.tidy, h.comp.guards, h.comp.inward, ?_, h.slots_base,
    fun _ hx => h.g_base hx hm, ?_, contained hs h.prov.box,
    h.prov.box.mono (fits_low h.deck.sound hs), ?_, ?_⟩
  · evt [h.comp.fixed] with he
    rw [he.2, he.1]
    exact ⟨rfl, h.deck.nest.rates, rfl, rfl, rfl⟩
  · evt [h.host.host, h.prov.zero] with hb hz
    exact ⟨hb.solves, hb.settings, hb.feed, hz⟩
  · intro y
    have hp := (h.cost y).mono (t := 1) (by dominance only [h.high])
    have hd := loosen hH hp
    simpa using! hd.add (show H.g.Sym ⊤ j.root.profile y 1 1 from hn.profile _)
  · intro t
    exact snap_of_host _ h.host.host (Scale.Bd.zero_iff.mp ((h.host.state t).boost hH))
      (Ev.all le_rfl)
  · evt [h.host.stage] with he; rw [he]; exact h.deck.nest.echo

lemma lab_high (hm : c.W < m) (hH : H.Bd 0 k) (hx : Cv x spot) : H.g.Sym ⊤ q.g x 1 1 := by
  have hy := (near_site h.comp hx).mono fun ha =>
    interior_mono (s := j.arena) inter_subset_left ha
  have hb := (h.nominal hH hm).crude h.deck.good hy
  have hr := j.ρ_local (G := H.g) h.deck.sound (interior_subset (vertex h.comp i)).2
    (psi_site h.comp hx) (-1)
  evrw [(h.comp.solves.mono fun hs => (hs.charts.phi_psi x).symm)]
  exact hb.cost_iso (by simpa only [Real.rpow_neg_one, one_div] using! hr)

lemma readable : Readable m v i K p q := by
  refine ⟨h.comp, ?_⟩
  intro H hH x hx
  by_cases hm : c.W < m
  · exact (h.lab_high hm hH hx).lower le_top
  have hw := (near_site h.comp hx).mono fun he => (interior_subset he).1
  have hg := (h.comp.carve_duo hw h.big (show m+1 < watch c by budget c [hm])).2
  evrw [h.comp.solves.mono fun hs => hs.charts.phi_psi x] at hg
  exact ((boost hH hg).mono (by dominance only [hH])).along_add
    (fixed_sym (h.site_base.lower le_top) hx)

/-! ## The steered jet -/

lemma error : K.g.Sym m (q.g - model) spot fast err := by
  have hp : Readable m v i K p p :=
    ⟨h.comp.refl, fun {_} hH {_} hx => (loosen hH (h.raw hx)).lower le_top⟩
  obtain ⟨L, hL, he⟩ := K.exists_bigger_negl (fun _ : Unit => listened j q - listened j p)
    (fun _ => h.comp.silent)
  exact ((spend (hp.gap h.readable hL (he ()) (-1)) (by
    unfold a; dominance only [hL])).cost_iso K.one_dom).along_trans (h.raw_error.lower le_top)

lemma site_song : Ev (CAt m song spot) :=
  (h.wave cv_const).along_unpack.uc m le_top

lemma site_error :
    K.g.Sym m (tensor q.g - tensor j.base.g - size • song) spot fast err := by
  simp only [sub_sub]
  exact h.error.along_unpack

public lemma reg : Ev (CAt m (tensor q.g) spot) := by
  evt [h.site_error.uc m le_rfl, h.site_song] with he hs
  simpa [tensor] using! (he.add (hs.const_smul (a k ^ j.order))).add
    ((CAt.unpack h.site_base).lower le_top)

omit h [c.Ready] in
lemma cv_gain {F : Type} [NormedAddCommGroup F] {x : ℋ F} {s : ℋ ℝ}
    (hx : K.g.Dom x s) (hs : K.g.Dom s (a k ^ (1/4:ℝ))) : Cv x 0 := by
  unfold a at hs; rw [cv_zero_iff]; dominance only [hx, hs]

/-- The steered jet as read on the corrected play. -/
public lemma jet (r : ℕ) (hr : r ≤ m) :
    Cv (k ^ (m-r) • (htape r (tensor q.g) spot - htape r (tensor j.base.g) spot) -
      Gate.Core.floorJet ((port v i).target u) hr) 0 := by
  have hq : K.g.Dom (htape r (tensor q.g - tensor j.base.g - size • song) spot)
      (err * k^r) := by
    refine Gauge.Dom.pi fun w => ?_
    simpa [htape] using h.site_error.bound_iso (List.ofFn w) (by simpa)
  have hc := cv_gain ((Gauge.Dom.refl (a := k^(m-r))).smul hq)
    (by unfold a; dominance only [hr, h.order])
  have hb := cv_gain (Choir.read h.toStage h.duty h.ok r hr) (by unfold a; dominance only)
  have hcv := hc.add hb
  rw [zero_add] at hcv
  refine Cv.congr_ev hcv ?_
  evt [h.site_song, h.size (K := K), h.reg] with hs hz hq
  have hr' : (r:ℕ∞) ≤ m := by exact_mod_cast hr
  have ha := hq.lower hr'
  have hd : CAt r (tensor j.base.g) spot := (CAt.unpack h.site_base).lower le_top
  have hs := hs.lower hr'
  change k ^ (m-r) •
    htape r (fun y => tensor q.g y - tensor j.base.g y - size • song y) spot + _ = _
  rw [htape_sub (ha.sub hd) (hs.const_smul _), htape_sub ha hd, htape_const_smul _ hs,
    hz, smul_sub, smul_smul,
    show k ^ (m-r) * (k^m)⁻¹ = (k^r)⁻¹ by
      field_simp [K.pos.ne']; rw [← pow_add, Nat.sub_add_cancel hr]]
  abel

/-- Continuity tool: negligible at a higher scale on the substantial
monitor output implies negligible there through jet order, even when
this is much higher than the monitor order. -/
public lemma listens {u' : ℋ (Payload m)} {p' q' : ℋ (Play c)}
    (h' : Concert m v i K N u' p' q') (hH : H.Bd 0 K.val)
    (he : H.Negl (listened j q' - listened j q)) :
    H.Negl (tape m (tensor q'.g) spot - tape m (tensor q.g) spot) := by
  intro r
  have hs : H.g.Sym m (tensor q'.g - tensor q.g) spot 1 (H.val^r) :=
    (h.readable.gap h'.readable hH he r).along_unpack
  exact .of_dom (hs.tape_difference h.reg)

/-! ## Duty estimates in lab coordinates -/

lemma psi_duty (hx : Cv x x₀) :
    N.g.Sym (watch c) q.psi x 1 1 := by
  have hb : N.g.Sym (watch c) j.base.psi x 1 1 :=
    fixed_sym (h.psi_base.lower le_top) hx
  exact (spend (h.comp.sym_psi x) (by unfold Job.drift a; dominance only [h.big])).along_add hb

variable {l : ℕ}

/-- Transfer the aligned estimate. After pulling out the approximate
metric increment via corrected chart, only drift- and correction-sized
errors remain, fitting even the favorable duty cost. -/
lemma trace_duty (hx : Ev (x ∈ q.domain)) (hl : l < watch c) (r : ℝ) :
    N.g.Sym l (q.g - j.base.g - pullTen q.psi (p.pull - j.base.pull)) x 1 (fee K N r) := by
  have hz := h.prov.psi_domain hx
  rw [show (fun [Cur] => q.g - j.base.g - pullTen q.psi (p.pull - j.base.pull)) =
    (fun [Cur] => q.g - pullTen q.psi (p.pull - j.base.pull) - j.base.g) from
      funext fun _ => sub_right_comm ..]
  evrw [h.comp.solves.mono fun hs => (hs.charts.phi_psi x).symm]
  refine spend (h.comp.drop hz (by exact_mod_cast hl.le) (by exact_mod_cast hl)
    h.comp.chart _ le_rfl ?_) ?_
  · refine (h.comp.pull_tiny hz hl _).congr ?_
    evt [h.comp.solves] with hs
    rw [pullTen_sub, hs.charts.pull_phi_psi (by budget c []), sub_sub, sub_add_cancel]
    exact EventuallyEq.rfl
  · unfold fee
    dominance only [h.big, h.duty.free r]

lemma vertex_duty (hx : Cv x spot) (hl : l < watch c)
    {r : ℝ} (hr : 0 ≤ r ∨ Ev (δ < |x 0 - j.tv i|)) :
    N.g.Sym l (q.g - j.base.g) x fast (fee K N r) := by
  have hv := h.vertex_est (psi_site h.comp hx) (r := r) (by simpa)
  have ht := h.trace_duty ((h.around_lab hx).mono fun h => interior_subset h) hl r
  exact (ht.cost_iso K.one_dom).along_add (fast_pull
    ((h.psi_duty hx).drift.lower (by exact_mod_cast hl)) (hv.lower le_top))

/-! ## Interior time softness -/

open MeasureTheory

omit h [c.Ready] in
lemma spike (N : Scale) (t₀ : ℝ) {L d : ℝ} (hL : 0 < L) (hd : 0 < d) :
    Ev (∃ w, Cheap d w ∧ ∀ t (n : ℤ), |t+n*L-t₀| ≤ N.val⁻¹ → N.val^(0.5:ℝ) ≤ w t) := by
  have he : Ev (⌈1/L⌉₊ * (N.val^(0.5:ℝ) * (2 * (2 * N.val⁻¹))) ≤ d) := by
    dominance only [hd]
  evt [he]
  have hp := inv_pos.mpr N.pos
  let b : ContDiffBump t₀ := ⟨_, 2 * N.val⁻¹, hp, by linarith only [hp]⟩
  have hv := Real.rpow_nonneg N.pos.le (0.5:ℝ)
  have hb : ∫ x, b x ≤ 2 * (2 * N.val⁻¹) := by
    refine (b.integral_le_measure_closedBall _).trans ?_
    rw [Measure.real, Real.volume_closedBall, ENNReal.toReal_ofReal (by positivity)]
  obtain ⟨w, hw, hb⟩ := wrap (d := d) (continuous_const.mul b.continuous)
    b.hasCompactSupport.mul_left (fun x => mul_nonneg hv b.nonneg) hL (by
      simp only [Pi.mul_apply, integral_const_mul]
      exact le_trans (by gcongr) he)
  refine ⟨w, hw, fun t n ht => le_trans (le_of_eq ?_) (hb t n)⟩
  rw [Pi.mul_apply, b.one_of_mem_closedBall (by rwa [Metric.mem_closedBall, Real.dist_eq]), mul_one]

omit [c.Ready] in
lemma period : Ev (q.L = j.root.L) :=
  h.host.stage.mono fun he => congrArg Aug.Stage.L he

lemma earlyHess (hx : Ev (x ∈ q.domain)) (r : ℝ)
    (hr : 0 ≤ r ∨ Ev (∀ n : ℤ, δ < |x 0 + n*j.root.L - j.tv i|)) :
    N.g.Dom (hes4 q.g x - hes4 j.base.g x) (N.val^r) := by
  have hw : 2 < watch c := by budget c []
  refine Gauge.Dom.pi fun a => .pi fun b => ?_
  change N.g.Dom (pds [a, b] q.g x - pds [a, b] j.base.g x) _
  have hm : 2 ≤ mid c := by budget c []
  evrw [← h.base_pds hx (w := [a, b]) hm]
  by_cases ha : Job.Away j.nodes (q.psi x)
  · refine .of_le ?_
    have hs := (h.comp.away_duo (h.prov.psi_domain hx) ha hw).2.along_bd [a, b] le_rfl
    unfold Presented.charge at hs
    dominance only [hs, h.big, h.duty.free r]
  obtain ⟨i', n, hn⟩ := Job.near_node ha
  rw [h.eq i'] at hn
  have hx' : Cv (j.echo n x) spot := by
    refine Cv.congr_ev (phi_cv h.comp hn) ?_
    evt [h.period, h.comp.solves] with hp hs
    rw [Job.echo, Job.echo, ← hp, hs.charts.phi_shift, hs.charts.phi_psi]
  have hd := (h.vertex_duty (r := r) hx' hw (hr.imp_right fun hr =>
    hr.mono fun hr => by simpa [Job.echo] using hr n)).bound_iso [a, b] (by simp)
  refine (hd.trans ?_).congr ?_
  · simp only [fee, List.length_cons, List.length_nil]
    dominance only [Ev.all K.pos]
  · evt [h.period, h.comp.solves] with hp hs
    have hq : Periodic q.g j.root.L := hp ▸ hs.periodic.g
    have hb : Periodic j.base.g j.root.L := h.deck.good.solves.periodic.g
    rw [hs.charts.phi_psi]
    exact Cyl.Periodic.int_mul (E5.periodic_pds (Function.Periodic.sub hq hb) _) n x

lemma fades :
    Fades q.domain (fun x => x 0) (fun x => dist (hes4 q.g x) (hes4 j.base.g x)) := by
  intro d hd
  obtain ⟨w, hw⟩ := Ev.exists_iff.mp (spike N (j.tv i) h.deck.good.pos (half_pos hd))
  refine Ev.exists_iff.mpr ⟨w+fun _ => d/2, Ev.and ?_ ?_⟩
  · exact hw.mono fun hw => hw.1.add (b := d/2)
      ⟨continuous_const, fun _ => by positivity, fun _ => by simp⟩ (by linarith only)
  refine Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => ?_
  simp only [dist_eq_norm, Pi.add_apply]
  by_cases hh : Ev (∀ n : ℤ, δ < |x 0 + n*j.root.L - j.tv i|)
  · have hd' : Ev (‖hes4 q.g x - hes4 j.base.g x‖ ≤ d/2) := by
      dominance only [h.earlyHess hx (-1) (.inr hh), hd]
    evt [hd', hw]
    exact hd'.trans (le_add_of_nonneg_left (hw.1.nonneg _))
  · have hv : Ev (‖hes4 q.g x - hes4 j.base.g x‖ ≤ N.val^(0.5:ℝ)) := by
      dominance only [h.earlyHess hx 0 (.inl le_rfl)]
    evt [hv, Ev.not_iff.mpr hh, hw] with hv hh hw
    push Not at hh
    obtain ⟨n, hn⟩ := hh
    exact (hv.trans (hw.2 _ n hn)).trans (le_add_of_nonneg_right (by positivity))

open Surgery

/-! ## Exterior collar transmission -/

section
omit h [c.Ready]
variable {f g : ℋ TenF} {s : ℝ}
variable {ℓ ℓ' : ℕ∞}

lemma pure (hf : N.g.Sym ℓ f x 1 (fee K N s)) : Duple K N ℓ f x s :=
  ⟨f, hf, by simp only [sub_self]; exact .zero⟩

lemma swap {d : ℕ} (hf : Duple K N d f x s)
    (he : Ev (JEq x d f g)) : Duple K N d g x s := by
  obtain ⟨a, ha, hf⟩ := hf
  have he := (he.and ha.uc.ev_nat).mono fun ⟨h, h'⟩ => h.sub (.refl h')
  exact ⟨_, ha, ⟨.of_ev (he.mono fun h => h.right), fun w hw _ =>
    (hf.bound w hw trivial).congr (he.mono fun h => h.jets w hw)⟩⟩

lemma transmit {ψ : ℋ VecF} (hf : Duple K N ℓ f (ψ x) s) (hl : ℓ' ≤ ℓ)
    (hp : N.g.Sym (ℓ'+1) ψ x 1 1)
    (he : N.g.Sym ℓ' (g - pullTen ψ f) x 1 (fee K N s)) : Duple K N ℓ' g x s := by
  obtain ⟨a, ha, hf⟩ := hf
  refine ⟨_, he.add ((ha.lower hl).along_pull hp.drift le_rfl), ?_⟩
  refine (fast_pull hp.drift (hf.lower hl)).congr (Ev.all ?_)
  exact Eventually.of_forall fun y => by simp only [pullTen_sub, Pi.sub_apply]; abel

lemma shift (t : Pt) (hf : Duple K N ℓ f (x+t) s)
    (he : Ev (∀ y, f (y+t) = f y)) : Duple K N ℓ f x s := by
  obtain ⟨a, ha, hf⟩ := hf
  refine ⟨_, ha.translate, hf.translate.congr ?_⟩
  exact he.mono fun e => Eventually.of_forall fun y => by simp [e]

lemma charge {b : Correct.Rig} {t : ℝ} (hf : Duple K N (b.q+2) f x s) (hs : s < t) :
    Charge b K N x f t := by
  obtain ⟨a, ha, hf⟩ := hf
  have send {z : ℋ TenF} (hz : N.g.Sym ↑(b.q+1) z x fast (fee K N s)) :
      Correct.Sym ↑(b.q+1) z x k (fee K N t) :=
    .of_iso_cost hz.uc fun w hw _ => .of_le (by
      have h := hz.bound_iso w hw
      unfold fee at *
      dominance only [h, hs, Ev.all K.pos])
  have hr : (((b.q+1:ℕ) : ℕ∞)+1) ≤ b.q+2 := by norm_cast
  have hl : ((b.q+1:ℕ) : ℕ∞) ≤ b.q+2 := le_trans le_self_add hr
  have hu := K.one_dom (P := N.g)
  refine Correct.sym_J (send ?_) (fun i => send ?_)
  · exact ((hf.lower hl).mono (by dominance only [hu])).along_add
      ((ha.lower hl).cost_iso hu)
  · refine ((((hf.pd i hr).mono (by dominance only [hu])).add (by
      simpa using (ha.pd i hr).cost_iso hu)).congr ?_)
    have h1 : ((1:ℕ):ℕ∞) ≤ b.q+2 := by norm_cast0; omega
    evt [(hf.uc.lower h1).ev_nat, (ha.uc.lower h1).ev_nat] with hf ha
    filter_upwards [hf.eventually (by simp), ha.eventually (by simp)] with y hy ha
    simpa using pd_add i (hy.differentiableAt (by simp)) (ha.differentiableAt (by simp))

end

variable {r : Rim} {f : ℋ TenF} {η : ℝ}
    (hp : Prepared j K 2.25 η q r f)
local notation "b" => r.rig j.root
include hp

omit hp [c.Ready] in
lemma reserve_eq : reserve j = 2.25 := ite_eq_right (by linarith only [h.big])

omit [c.Ready] in
lemma patternPatch : Patch j v K p q η r f := ⟨h.prov, h.reserve_eq.symm ▸ hp.toCollar⟩

lemma surf {s : ℝ} (hx : Cv x x₀) (hx₀ : x₀ ∈ r.collar)
    (hx' : Ev (x ∈ r.collar))
    (hd : Ev (r.back x ∈ q.domain) →
      Duple K N ⊤ (p.pull - j.base.pull) (q.psi (r.back x)) s) :
    Duple K N ((b).q+2) (r.trace f - (b).g) x s := by
  let d := (b).q + 2
  have hw : d < watch c := by change 6*c.M+2 < _; budget c []
  have hb := hp.good.reg_back _ (hp.good.collar_backSet hx₀)
  have hd' : Duple K N d (f - j.base.g) (r.back x) s := by
    have hc : Ev (r.back x ∈ r.core) := hx'.mono fun hx => hp.good.collar_core hx
    by_cases hq : Ev (r.back x ∈ q.domain)
    · refine swap (transmit (hd hq) le_top
        ((h.psi_duty (hx.post hb.continuousAt)).lower (by exact_mod_cast hw))
        (h.trace_duty hq hw s)) ?_
      evt [(h.patternPatch hp).fits hc hq, h.base_reg hq] with he hg
      exact (he.symm.sub (.refl hg)).lower (by budget c [hw])
    · have hg := (h.patternPatch hp).cavity (hc.and (Ev.not_iff.mpr hq))
      rw [h.reserve_eq] at hg
      refine pure (spend ((hg.lower (by budget c [hw])).sym) ?_)
      unfold fee
      dominance only [h.duty.free s]
  have hv : N.g.Sym (d+1) r.back x 1 1 :=
    fixed_sym (hb.lower le_top) hx
  rw [← show (d:ℕ∞) = (b).q+2 by simp [d]]
  refine transmit hd' le_rfl hv (Gauge.Sym.zero.congr ?_)
  evt [hx']
  have hh : 0.75 < rad x := by linarith only [hx'.1, hp.good.width, hp.good.lo]
  have continuous_rad : Continuous rad := by unfold rad; fun_prop
  filter_upwards [continuous_rad.continuousAt.eventually (eventually_gt_nhds hh)] with y hy
  rw [Pi.sub_apply, pullTen_sub]
  apply sub_eq_zero.mpr
  simp only [Pi.sub_apply, Rim.rig, Rim.metric, Rim.splice, ite_eq_right (not_le.mpr hy)]
  rfl

/-! ## Phase band for collar residual -/

section
omit h hp [c.Ready]

structure Lip (g : Ten ℝ) (x : Pt) (φ : ScalF) : Prop where
  reg : CAt 1 φ x
  ne : grad4 φ x ≠ 0
  null : (Mat.inv (unpack g)).bil (grad4 φ x) (grad4 φ x) = 0

lemma Lip.comp {g : Ten ℝ} {φ : ScalF} {ψ : VecF}
    (h : Lip g (ψ x₀) φ) (hp : CAt 1 ψ x₀) (hd : (jac ψ x₀).det ≠ 0) :
    Lip (pullSym (jac ψ x₀) g) x₀ (φ ∘ ψ) := by
  have ht : (jac ψ x₀).tp.det ≠ 0 := by rwa [Mat.det_tp]
  refine ⟨h.reg.comp x₀ hp, ?_, ?_⟩ <;>
    rw [pull_cov_grad hp.diff1 h.reg.diff1, pullCov]
  · intro he
    apply h.ne
    rw [← Mat.inv_mv_mv ht (grad4 _ _), he, Mat.mv_zero]
  · rw [unpack_pullSym, Mat.inv_pull, Mat.pull_bil, Mat.tp_inv, Mat.inv_mv_mv ht]
    exact h.null

lemma Lip.band {g : Ten ℝ} {φ : ScalF} (h : Lip g x₀ φ) (hg : Temporal (unpack g)) :
    Band x₀ φ := by
  refine ⟨h.reg, ?_⟩
  by_contra! hn
  have e : grad4 φ x₀ = pd 0 φ x₀ • dtCov := by
    ext i
    cases i using Fin.cases <;> simp [grad4, hn]
  have hq := h.null
  rw [e, Mat.bil_smul_left, Mat.bil_smul_right, smul_eq_mul, smul_eq_mul] at hq
  have hh : pd 0 φ x₀ = 0 := by simpa [hg.neg.ne] using hq
  exact h.ne (by rw [e, hh, zero_smul])

end

def lip (j : Job c) (i : j.Id) (n : ℤ) (x : Pt) :=
  (j.beam i).phase (j.echo n x) - j.tv i

local notation "front" => Beam.punct (j.beam i) j.G j.w

omit hp [c.Ready] in
lemma aligned (n : ℤ) (hx : j.echo n x₀ ∈ front) :
    Lip (j.base.pull x₀) x₀ (lip j i n) := by
  obtain ⟨hr, hb, ht⟩ := (h.beam_ok.eikonal hx).self_of_nhds
  have he := h.prov.toPresented.base_echo n x₀
  have hq : grad4 (lip j i n) x₀ = grad4 (j.beam i).phase (j.echo n x₀) := by
    funext i
    unfold grad4 pd lip Job.echo
    rw [fderiv_sub_const, fderiv_comp_add_right]
  refine ⟨?_, ?_, ?_⟩
  · unfold lip
    have hu : CAt 1 (j.echo n) x₀ := by unfold CAt Job.echo; fun_prop
    exact ((hr.lower le_top).comp x₀ hu).sub contDiffAt_const
  · rw [hq]; intro hz
    change (j.G _).inv.mv (grad4 _ _) 0 < 0 at ht
    simp [hz] at ht
  · rw [hq, ← he]; exact hb

local notation "face" => j.base.psi (r.back x₀)
local notation "face'" => q.psi (r.back x)

lemma band (n : ℤ) (hx : x₀ ∈ r.collar) (hz : j.echo n face ∈ front) :
    Band x₀ ((lip j i n ∘ j.base.psi) ∘ r.back) := by
  have hb := hp.good.collar_backSet hx
  have hl := (h.aligned n hz).comp (h.psi_base.lower le_top) (psi_det h.deck _)
  have he : pullSym _ (j.base.pull face) = j.base.g (r.back x₀) :=
    lab_cancel h.deck j.base.g _
  rw [he] at hl
  have ha := (h.patternPatch hp).atlas
  have hg := ha.g_temporal hb.1
  simp only [tensor, ha.g_new hb] at hg
  apply (hl.comp ((hp.good.reg_back _ hb).lower le_top) (hp.good.det_back hb)).band
  rw [pullSym_apply]; exact hg

variable (hx₀ : x₀ ∈ r.collar) (hx : Cv x x₀) (hx' : Ev (x ∈ r.collar))
include hx₀

omit h [c.Ready] in
lemma near : r.back x₀ ∈ r.near := hp.good.maps_back (hp.good.collar_backSet hx₀)

lemma pass : face ∈ j.D.punct :=
  h.prov.off_mark (hp.good.room _ (near hp hx₀)).ne'

include hx

omit h [c.Ready] in
lemma back_cv : Cv (r.back x) (r.back x₀) :=
  hx.post (hp.good.reg_back _ (hp.good.collar_backSet hx₀)).continuousAt

lemma face_cv : Cv face' face :=
  psi_cv h.comp (back_cv hp hx₀ hx)

lemma pass_arena (hq : Ev (r.back x ∈ q.domain)) : face ∈ j.arena :=
  ⟨h.deck.sound.isClosed_wedge.mem_of_tendsto (h.face_cv hp hx₀ hx) (h.prov.psi_domain hq),
   h.pass hp hx₀⟩

omit hx hx₀ in
lemma pass_outer (n : ℤ) (hx' : Ev (x ∈ r.collar)) (hq : Ev (r.back x ∈ q.domain)) :
    j.Outer (j.echo n face') := by
  have hb : Ev (r.back x ∈ r.near) := hx'.mono fun hx => near hp hx
  constructor
  · evt [h.prov.psi_domain hq, hb, h.prov.punct (h.patternPatch hp).atlas] with hw hb hu
    exact (j.echo_arena h.deck n).mpr ⟨hw, hu _ hb⟩
  · exact Job.Away.echo (hp.away _ hb) n

lemma pass_front (ha : face ∈ j.arena) (ho : j.Optic face')
    (ht : ∀ ε > 0, Ev (face' ∈ j.tubes ε)) :
    ∃ n, j.echo n face ∈ interior front := by
  have hw : j.w ≤ 32 * j.w := by linarith only [h.pos]
  have hl := half_lt_self h.pos
  have hu : face ∈ closure (j.tubes (j.w / 2)) :=
    isClosed_closure.mem_of_tendsto (h.face_cv hp hx₀ hx)
      ((ht _ (half_pos h.pos)).mono fun ht => subset_closure ht)
  obtain ⟨i', n, hn⟩ := h.tubes_closed h.deck (hl.le.trans hw) ⟨hu, h.pass hp hx₀⟩
  rw [h.eq i'] at hn
  exact ⟨_, h.punct_echo_interior h.deck hw hl hn ha (fun hm =>
    ho.2.1.limit_notMem (h.face_cv hp hx₀ hx) (Job.vertices_mono hl.le hm))⟩

lemma pass_lip (n : ℤ) (hn : j.echo n face ∈ front)
    (hb : Ev (N.val^(-0.95:ℝ) ≤ |lip j i n (j.base.psi (r.back x))|)) :
    Ev (δ < |(j.beam i).phase (j.echo n face') - j.tv i|) := by
  have hd : K.g.Dom (lip j i n face' - lip j i n (j.base.psi (r.back x))) dr :=
    step (fun _ => fixed_sym (h.aligned n hn).reg) ((back_cv hp hx₀ hx).post h.psi_base.continuousAt)
      (h.face_cv hp hx₀ hx) (h.comp.sym_psi _).val
  have he : Ev (|lip j i n face' - lip j i n (j.base.psi (r.back x))| ≤ δ) := by
    unfold Job.drift a at hd
    dominance only [hd, h.duty.slower, h.big, Ev.all N.pos]
  have hh : Ev (2 * δ < N.val^(-0.95:ℝ)) := by dominance only
  evt [hb, he, hh]
  change δ < |lip _ _ _ _|
  have hv := (abs_le.mp ((abs_abs_sub_abs_le_abs_sub _ _).trans he)).1
  linarith only [hv, hh, hb]

include hx'

lemma lit (n : ℤ) (hn : j.echo n face ∈ interior front)
    (s : ℝ) (hs : 0 ≤ s ∨ Ev (N.val^(-0.95:ℝ) ≤ |lip j i n (j.base.psi (r.back x))|)) :
    Duple K N ((b).q+2) (r.trace f - (b).g) x s := by
  refine h.surf hp hx hx₀ hx' (fun hq => ?_)
  have hc := h.face_cv hp hx₀ hx
  have he : Cv (j.echo n face') (j.echo n face) := hc.add cv_const
  have ha := h.pass_arena hp hx₀ hx hq
  have ha' := (j.echo_arena h.deck n).mpr ha
  refine shift _ ?_ (h.prov.toPresented.echo n)
  refine h.regular_est he ha' (h.pass_outer hp n hx' hq) fun _ _ => ?_
  exact ⟨interior_subset hn, he.ev (mem_interior_iff_mem_nhds.mp hn),
    hs.imp_right (h.pass_lip hp hx₀ hx n (interior_subset hn))⟩

lemma flat (hn : ¬ ∃ n, j.echo n face ∈ interior front) (s : ℝ) :
    Duple K N ((b).q+2) (r.trace f - (b).g) x s := by
  refine h.surf hp hx hx₀ hx' (fun hq => ?_)
  have hc := h.face_cv hp hx₀ hx
  have ha := h.pass_arena hp hx₀ hx hq
  exact h.regular_est hc ha (by simpa only [Job.echo_zero] using h.pass_outer hp 0 hx' hq)
    (fun ho ht => (hn (h.pass_front hp hx₀ hx ha ho ht)).elim)

omit hx₀ hx hx'

lemma tide : Tide b K N r (r.trace f) := by
  intro x
  by_cases hn : x ∈ r.collar ∧ ∃ n, j.echo n (j.base.psi (r.back x)) ∈ interior front
  · obtain ⟨hx, n, hn⟩ := hn
    refine ⟨_, h.band hp n hx (interior_subset hn), fun y hy hy' =>
      ⟨charge (h.lit hp hx hy hy' n hn 0 (.inl le_rfl)) (by norm_num),
        fun hb => charge (h.lit hp hx hy hy' n hn (-1) (.inr hb)) (by norm_num)⟩⟩
  refine ⟨(· 1), ⟨by unfold CAt; fun_prop, 0, by simp [pd_proj_coord]⟩, fun y hy hy' => ?_⟩
  have hx : x ∈ r.collar := (isClosed_Icc.preimage continuous_rad).mem_of_tendsto hy hy'
  have hf := h.flat hp hx hy hy' (fun he => hn ⟨hx, he⟩)
  exact ⟨charge (hf 0) (by norm_num), fun _ => charge (hf (-1)) (by norm_num)⟩

omit hp

/-- Soft exterior continuation. The returned station preserves
the site germ of the corrected metric via `Return.agree`. -/
public lemma finish :
    ∃ S : ℋ (Station c), Ev (Return j q S) ∧ ∀ ε : ℝ, 0 < ε → Ev (j.root.soft ε S) :=
  rinse_game (by budget c []) h.duty (Surgery.play h.prov h.big)
    h.fades (fun _ _ _ => h.tide)

end Concert

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Carve
