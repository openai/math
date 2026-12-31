module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Nominal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailDeck
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondNear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Host
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.ChartAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSafe -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.CropBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugInputAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.ShortAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.StateAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondHomeAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondPinnedTesting -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondStationCommit -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailRepairAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailSmoothAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondUniform -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.ThirdWedgeForgeAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.ThirdWedgeGoodWinds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.ThirdWedgePersist -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Winds.ThirdWedgeWindsAPI

-- internal

/-!
# Wedge regularity upgrade: station version

[V] H3.

Applies general theorems on baseline histories (`Nominal`), obtaining
all-orders estimates (`Clear`) at a given station. Includes convenience for
families near a reference station. For linear histories see `Runs`.

Main API:

* `Deck.clear`; classical conclusions `Deck.tail`, `Deck.lab` etc.
* `Good.exists_deck`, `Deck.persists`.
* `Deck.family`; more generally `Family.nominal_moving`, `Nominal.deck_clear`.

We want ambient regularity of the actual station fields through the
punctured wedge boundary. Use a thicker drum to get interior regularity
(`Deck.lab`), then `Nominal.clear_reg`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

noncomputable section

open scoped Source.Config

open Wedge Aug Set Tail
open Filter Topology -- internal

section
/-! ## Host on a nest

All fields restrict. Damping is inherited since fewer trajectories stay;
the outflow guard comes from `Nest.guards`. To keep the channel support,
observe that the room inside the inner horizon remains inside.
-/

variable {c : Source.Config} {s : Station c} {D : Drum}

namespace Tail.DeckProof

public lemma subset_stage : (s.deckPlay D).D ⊆ s.orbit.D := /-impl-/
  fun _ hx => (D.wedge_subset_full hx).1

public lemma subset_lab (I : Set ℝ) : (s.deckPlay D).lab I ⊆ s.orbit.lab I := /-impl-/
  Play.Crop.lab subset_stage I

public lemma guards (h : s.Nest D) : D.Guards (s.deckPlay D).aligned D.wedge := /-impl-/ by
  obtain ⟨δ, hd, hg⟩ := h.guards
  exact ⟨δ, hd, fun x hx => hg x (D.wedge_subset_full hx)⟩

variable {q : ℋ (Station c)} {G : Gauge}

public lemma snap_deck {D : ℋ Drum} {a : ℋ (Snap c ℂ)} {t w : ℋ ℝ}
    (h : SnapBd G (workHi c) (q.orbit.slice t) a w) :
    SnapBd G (workHi c) ((q.deckPlay D).slice t) a w := /-impl-/ by
  obtain ⟨v, hv, hb⟩ := h
  refine ⟨v, ?_, hb⟩
  evt [hv]
  exact ⟨hv.1.mono (Play.Crop.slice subset_stage t), hv.2⟩

end Tail.DeckProof

open Tail.DeckProof -- internal

variable [c.Ready]

public lemma Station.Nest.deck_host (h : s.Nest D) (hs : s.Good) :
    (s.deckPlay D).Host := /-impl-/ by
  obtain ⟨δ, hd⟩ := h.sturdy
  refine hs.host_on h.inside (hd.valid rfl hs.pos h.echo) ?_
  have hb : COn (c.N+1) (s.deckPlay D).aligned D.wedge := by
    intro x hx
    apply (hs.winds.aligned_reg x (subset_stage (s := s) hx)).lower
    budget c []
  obtain ⟨ε, hε, hsafe⟩ := Drum.Guards.stable h.sound (h.rates ▸ hs.source) hs.pos
    h.echo (DeckProof.guards h) hb hs.winds.aligned_echo
  exact ⟨ε, hε, Drum.SliceSafe.guard h.sound rfl h.rates.symm hε.le hε hsafe⟩

end

open Tail.DeckProof -- internal

/-! ## Preliminary bounds -/

public theorem Tail.Thicker.fitsLow {D E} (h : Thicker D E) {A : Type} [Zero A] {φ : X 3 → A}
    (hf : FitsLow D φ) : FitsLow E φ := /-impl-/ by
  unfold FitsLow
  rw [← h.same.2.1, ← h.same.2.2]
  exact hf

public theorem Tail.contained_of_compact {E : Type} [Zero E] {φ : ℋ (X 3 → E)}
    (G : Gauge) {B : Set (X 3)} (hc : IsCompact B) (ho : ∀ x ∈ B, X.tail x ≠ 0)
    (hs : Ev (tsupport φ ⊆ B)) : Contained G φ := /-impl-/ by
  have safe (x : ℋ (X 3)) (hx : Ev (x ∈ tsupport φ)) : G.Safe B x :=
    .of_compact hc ((hs.and hx).mono fun h => h.1 h.2)
  refine ⟨fun x hx => (safe x hx).dom, fun x hx => Gauge.Safe.dom_one_left ?_⟩
  exact (safe x hx).map X.continuous_tail.norm.continuousOn
    (fun _ hy => norm_pos_iff.mpr (ho _ hy))

public theorem Source.Valid.tail_contained {φ} (hφ : Source.Valid φ) (G : Gauge) :
    Contained G φ := /-impl-/ by
  exact contained_of_compact G hφ.compact hφ.offAxis (by evt []; exact subset_rfl)

public theorem Source.Valid.profile_sym {φ} (hφ : Source.Valid φ) (G : Gauge) (x : ℋ (X 3)) :
    G.Sym ⊤ φ x 1 1 := /-impl-/ by
  refine Gauge.Sym.of_fin fun n _ => ?_
  obtain ⟨r, hr⟩ := hφ.cBd n
  exact (Gauge.Sym.of_cb (Ev.all hr) x).mono (.const r)

public theorem Tail.snap_of_host {c : Source.Config} [c.Ready] {p : ℋ (Play c)}
    (G : Gauge) (hp : Ev p.Host) {t M : ℋ ℝ} (hM : G.Dom M 1)
    (hb : Ev ((level c).norm (high c) (p.state t) ≤ M)) :
    SnapBd G (workHi c) (p.slice t) (p.snap t).ofReal 1 := /-impl-/ by
  have kk : (workHi c : ℝ) ≤ high c := by
    exact_mod_cast (show workHi c ≤ high c by unfold workHi high; omega)
  have h := hp.mono fun hp => (hp.data_high t).holds hp.stage (by unfold high; omega)
  refine ⟨p.state t, h.mono (fun a => ⟨a.agree, a.has.lower kk⟩), .trans (.of_le ?_) hM⟩
  evt [hb, h]
  rw [Real.norm_of_nonneg (HScale.norm_nonneg _ _ _)]
  exact (h.has.norm_mono kk).trans (hb.trans (le_abs_self _))

public theorem Station.snap_of_dom {c : Source.Config} [c.Ready] {q : ℋ (Station c)}
    (G : Gauge) (hg : Ev q.Good)
    {M : ℋ ℝ} (hM : G.Dom M 1)
    (hm : Ev (∀ t, (level c).Bd (high c) (q.orbit.state t) M))
    (t : ℋ ℝ) : SnapBd G (workHi c) (q.orbit.slice t) (q.orbit.snap t).ofReal 1 := /-impl-/ by
  exact snap_of_host G (hg.mono fun h => h.host) hM (hm.mono fun h => (h t).norm_le)

public theorem Station.snap_of_bounded {c : Source.Config} [c.Ready] {q : ℋ (Station c)}
    (G : Gauge) (hg : Ev q.Good)
    (hb : ∃ M : ℝ, Ev (∀ t, (level c).Bd (high c) (q.orbit.state t) M))
    (t : ℋ ℝ) : SnapBd G (workHi c) (q.orbit.slice t) (q.orbit.snap t).ofReal 1 := /-impl-/ by
  obtain ⟨M, hm⟩ := hb
  exact Station.snap_of_dom G hg (.const M) hm t

/-! ## Nominality for families -/

namespace Tail.DeckProof

variable {c : Source.Config} {s : Station c} {D : Drum}

variable {q : ℋ (Station c)} {G : Gauge}

/-- Drum-independent controls for varying station near fixed reference. -/
public structure Family (G : Gauge) (s : Station c) (q : ℋ (Station c)) : Prop where
  cvg : Station.Cvg q s
  good : Ev q.Good
  rates : Ev (q.v = s.v)
  profile (x : ℋ (X 3)) : G.Sym ⊤ q.profile x 1 1
  contained : Contained G q.profile
  snap (t : ℋ ℝ) : SnapBd G (workHi c) (q.orbit.slice t) (q.orbit.snap t).ofReal 1

-- begin internal

lemma domain_tube [c.Ready] (hs : s.Good) : (s.deckPlay D).domain ⊆ Cyl.tube 1 :=
  hs.domain ▸ image_mono subset_stage

lemma cv_from_tape {ι E F : Type} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} {f g : ℋ (E → F)} {x : ℋ E} {w : List ι}
    (hw : w.length ≤ k)
    (h : ∀ ε > (0 : ℝ), Ev (dist (tape k g x) (tape k f x) ≤ ε)) :
    Cv (pds w f x - pds w g x) 0 := by
  refine Metric.nhds_basis_closedBall.tendsto_right_iff.mpr fun ε he =>
    show Ev (dist (pds w f x - pds w g x) 0 ≤ ε) from ?_
  evt [h ε he] with hh
  rw [dist_zero_right, ← dist_eq_norm, dist_comm]
  exact (dist_le_pi_dist _ _ ⟨w, hw⟩).trans hh

-- end internal

/-- Nominal hypotheses allowing a varying drum. -/
public lemma Family.nominal_moving [hc : c.Ready] {d : ℋ Drum} (hq : Family G s q)
    (hs : s.Good) (hn : Ev (q.Nest d))
    (hi : ∃ δ : ℝ, 0 < δ ∧ Ev (d.InwardImage q.orbit.phi δ))
    (ht : Tidy G d) (hf : Ev (FitsLow d q.profile)) :
    Nominal G s d (q.deckPlay d) := /-impl-/ by
  have near := (Station.cvg_iff hs hq.good).mp hq.cvg
  have hw : c.W ≤ Station.nearLevel c := by budget c [] [Station.nearLevel]
  refine ⟨?_, ht, ?_, hi, ?_, ?_, ?_, hq.profile, hq.contained, hf,
    fun t => snap_deck (hq.snap t), hn.mono (fun hn => hn.echo)⟩
  · evt [hq.cvg.period, hq.rates, hq.cvg.par, hn] with hl hr hp hn
    exact ⟨rfl, hn.rates.trans hr, hl, hr, congrFun hp .inner⟩
  · exact hn.mono fun hh => guards hh
  · evt [hn, hq.good] with hn hg
    have H := hn.deck_host hg
    exact ⟨H.solves, H.settings, H.feed, rfl⟩
  · exact fun t _ hj => cv_from_tape (hj.trans hw) fun _ he =>
      (near _ he).mono fun h' => h'.slots t
  · intro x hx js hj
    refine cv_from_tape (hj.trans hw) fun _ he => ?_
    evt [hx, hq.good, near _ he] with hx hg hh
    exact hh.inner x (domain_tube hg hx)

-- begin internal

lemma Family.nominal [c.Ready] (hq : Family G s q)
    (hs : s.Good) (h : s.Nest D) (hf : Ev (FitsLow D q.profile)) :
    Nominal G s D (q.deckPlay D) := by
  obtain ⟨hn, hi⟩ := h.persist hq.cvg hs hq.good hq.rates
  obtain ⟨_, hd⟩ := h.sturdy
  exact hq.nominal_moving hs hn hi (.const G hd) hf

lemma fixed_family [c.Ready] (hs : s.Good) : Family G s s := by
  have hg : Ev s.Good := Ev.all hs
  obtain ⟨M, hm⟩ := hs.host.state_bound
  refine ⟨?_, hg, Ev.all rfl, hs.profile.profile_sym G, hs.profile.tail_contained G,
    Station.snap_of_bounded G hg ⟨M, Ev.all hm⟩⟩
  refine (Station.cvg_iff hs hg).mpr fun ε he => ?_
  evt []
  constructor <;> simp [he.le]

lemma classic {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {b : ℝ} {f : X 4 → F} (h : s.Nest D) (hf : WSmooth ordinary D univ 1 b f) :
    ClassicalWSmooth D univ 1 b f := by
  obtain ⟨_, hd⟩ := h.sturdy
  exact hf.classic hd .univ (.one _ (le_refl 0) _)

-- end internal

end Tail.DeckProof

public section

variable {c : Source.Config} [c.Ready] {s : Station c}

namespace Station

variable {D : Drum}

/-! ## Obtaining decks -/

/-- Also fit an auxiliary profile (at the lower graph). -/
theorem Good.exists_deck_for (hs : s.Good) {φ} (hφ : Source.Valid φ) :
    ∃ D, s.Deck D ∧ Fits D s.profile ∧ FitsLow D φ := /-impl-/ by
  obtain ⟨D, hd, -, hp⟩ := hs.exists_home_deck hφ.compact hφ.offAxis zero_lt_one
  exact ⟨D, hd, fun x hx => (hp x (.inr hx)).2,
    fitsLow_of_packed hp hd.nest.sound subset_union_left⟩

/-- Choose a suitable drum, in particular without specifying widths. -/
theorem Good.exists_deck (hs : s.Good) : ∃ D, s.Deck D ∧ Fits D s.profile := /-impl-/ by
  obtain ⟨D, hd, hf, -⟩ := hs.exists_deck_for hs.profile
  exact ⟨D, hd, hf⟩

/-! ## Upgrade at a station -/

theorem Nest.nominal (h : s.Nest D) (hs : s.Good)
    (hf : FitsLow D s.profile) (G : Gauge := ordinary) :
    Nominal G s D (s.deckPlay D) := /-impl-/
  (fixed_family hs).nominal hs h (Ev.all hf)

namespace Deck

variable (h : s.Deck D)
include h

theorem host : (s.deckPlay D).Host := /-impl-/
  h.nest.deck_host h.good

omit [c.Ready] in
theorem sound : D.Sound := /-impl-/
  h.nest.sound

theorem nominal (G : Gauge := ordinary) : Nominal G s D (s.deckPlay D) := /-impl-/
  h.nest.nominal h.good h.fits G

theorem slots : COn ⊤ s.slots univ := /-impl-/
  fun t _ => contDiffAt_infty.mpr fun n =>
    Ev.const_iff.mp (((nominal h).full_slots h.good t).uc n le_top)

theorem charts : s.orbit.Charts ⊤ := /-impl-/
  { h.good.solves.charts with pose_reg := fun t => (slots h t trivial).fst.fst }

theorem play_charts : (s.deckPlay D).Charts ⊤ := /-impl-/ by
  obtain ⟨hv, hr, hp⟩ := charts h
  exact ⟨hv, hr, hp⟩

theorem phi : COn ⊤ s.orbit.phi univ := /-impl-/
  fun x _ => (charts h).phi_reg x

theorem psi : COn ⊤ s.orbit.psi univ := /-impl-/
  fun x _ => (charts h).psi_reg x

/-- A neighborhood of smoothness via a thicker wedge. -/
theorem lab :
    s.orbit.phi '' (D.wedge ∩ D.punct) ⊆ interior {x | CAt ⊤ (s.g .inner) x} := /-impl-/ by
  obtain ⟨E, he, hn⟩ := h.thicker
  have H := hn.nominal h.good (he.fitsLow h.fits) ordinary
  have hc := charts h
  have op : IsOpen (s.orbit.phi '' interior E.wedge) := hc.homeo.isOpenMap _ isOpen_interior
  refine (image_mono he.strict).trans (interior_maximal ?_ op)
  rintro _ ⟨x, hx, rfl⟩
  exact contDiffAt_infty.mpr fun n => Ev.const_iff.mp ((H.crude h.good (.all hx)).uc n le_top)

end Deck
end Station

/-- Upgrade of the actual fields, allowing varying drum: each single station
has regularity via its own thicker drum; this suffices in `clear_reg` and we
don't need estimates uniform over thicker drums. -/
theorem Tail.Nominal.deck_clear {G} {D : ℋ Drum} {q : ℋ (Station c)}
    (h : Nominal G s D (q.deckPlay D)) (hs : s.Good) (hq : Ev (q.Deck D)) :
    Clear G s.v D (q.deckPlay D) := /-impl-/ by
  refine h.clear_reg hs fun y hy => UCAt.of_ev ?_
  evt [hq, hy]
  exact interior_subset (hq.lab ⟨y, hy, rfl⟩)

namespace Station.Deck

variable {D : Drum} (h : s.Deck D)
include h

/-- All-orders estimates through the wedge. -/
theorem clear (G : Gauge := ordinary) : Clear G s.v D (s.deckPlay D) := /-impl-/
  (nominal h G).deck_clear h.good (Ev.all h)

theorem smooth : ClassicalWSmooth D univ 1 (Source.m s.v) s.orbit.G := /-impl-/
  classic h.nest (clear h ordinary).smooth

theorem tail : ClassicalWSmooth D univ 1 (order c) s.orbit.tail := /-impl-/
  classic h.nest (clear h ordinary).tail

/-! ## Families (fixed rates) -/

theorem persists {q : ℋ (Station c)} (hv : Cvg q s)
    (hq : Ev (q.Good ∧ q.v = s.v ∧ FitsLow D q.profile)) :
    Ev (q.Deck D) := /-impl-/ by
  have hg := hq.mono fun h' => h'.1
  have hr := hq.mono fun h' => h'.2.1
  obtain ⟨E, he, hn⟩ := h.thicker
  evt [hq, (h.nest.persist hv h.good hg hr).1, (hn.persist hv h.good hg hr).1] with hq hd hn'
  exact ⟨hq.1, hd, hq.2.2, E, he, hn'⟩

/-- Upgrade for the family given profile and snapshot bounds. -/
theorem family {q : ℋ (Station c)} {G : Gauge} (hv : Cvg q s)
    (hq : Ev (q.Good ∧ q.v = s.v ∧ FitsLow D q.profile))
    (hprof : ∀ x : ℋ (X 3), G.Sym ⊤ q.profile x 1 1)
    (hcont : Contained G q.profile)
    (hsnap : ∀ t : ℋ ℝ, SnapBd G (workHi c) (q.orbit.slice t) (q.orbit.snap t).ofReal 1) :
    Nominal G s D (q.deckPlay D) ∧ Clear G s.v D (q.deckPlay D) := /-impl-/ by
  have H : Family G s q :=
    ⟨hv, hq.mono fun hh => hh.1, hq.mono fun hh => hh.2.1, hprof, hcont, hsnap⟩
  have n := H.nominal h.good h.nest (hq.mono fun hh => hh.2.2)
  exact ⟨n, n.deck_clear h.good (h.persists hv hq)⟩

end Station.Deck

end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
