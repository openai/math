module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch.Quote
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch.Air
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bill.Nets
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch.Detour
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.EngineRun
import OAI.NumberTheory.Langlands.Price.Display
import OAI.NumberTheory.Langlands.Price.Scale
import OAI.NumberTheory.Langlands.Price.Compare
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Signal.Link
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Signal.Beacon
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.SquareMiss
import OAI.NumberTheory.Langlands.DG.DMap.DMapBasic
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Scalary.ScalaryIso

/-!
# Paying reimbursement quotes

* Drape the engine's bow to match the dressing of the billed bow.
* Plug into that engine. This pays sparks via the lamp at the cache.
* Combine with the airfare.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch

set_option autoImplicit false

/-! ## The detour -/

section
open _root_.CategoryTheory Detect.Signal Mountain LatticeModifications.Sweep

variable {X C : TriCat.{0}}

variable {P : ℝ → Price X} {Q : ℝ → Price C}
  {p : X ⥤ C} {q : C ⥤ X} {F : X ⥤ X} {r : ℝ}

lemma outfit
    (h : Scalary P F r) (t : Scalary Q (q ⋙ p) 1)
    (go : ∀ u, (P u).Display (Q u) p)
    (fro : ∀ u, (Q u).Display (P u) q) :
    Drapery Q (q ⋙ F ⋙ p) r := by
  have s (u) (hu : 1 ≤ u) : Show (Q u) (Q u) (q ⋙ F ⋙ p) r :=
    ⟨h.pos, ((fro u).scale h.pos 0).trans ((h.showAt u hu).display.trans (go u))⟩
  exact {
    pos := h.pos
    exact := (s 1 le_rfl).display.exact
    showAt := s
    charge := detour_charge h t (go 1)
    rank u _ z b _ _ f := detour_rank h t (go u).exact (fro u) z b f
  }

lemma lower_ready {G : Detect.Signal.Grid}
    (h : G.ready Q) (s : ∀ u, 1 ≤ u → (P u).Display (Q u) p) : G.ready P := by
  intro u hu
  have a := s u hu
  have b := s _ (one_le_mul_of_one_le_of_one_le hu G.base.le)
  have t := h u hu
  refine ⟨⟨fun _ _ v => b.ge_iff.mp (t.sends.ge (a.ge_iff.mpr v)),
    fun _ _ v => b.low_iff.mp (t.sends.low (a.low v))⟩, ?_, ?_⟩
  · intro v; rw [← b.mass, ← a.mass]; exact t.mass_le _
  · intro v; rw [← b.mass, ← a.mass]; exact t.mass_ge _

lemma junction {a : Bow X} {b : Bow C} {R : Price X} {S : Price C}
    (s : R.Display S p)
    (sq : ∀ {u v : X} (f : u ⟶ v), IsoArrow (p.map (a.act f)) (b.act (p.map f))) :
    Plug R a S b p 1 := by
  refine ⟨⟨one_pos, by rw [Price.scale_one]; exact s⟩, ?_⟩
  intro u v f
  obtain ⟨i, j, e⟩ := sq f
  exact ⟨i, C, S, 𝟭 _, Price.Display.refl S, j, e⟩

lemma dressed {a : Bow X} (e : TriCat.Exact F) {u v : X} (f : u ⟶ v) :
    (dress a F e).act f = F.map (a.act f) :=
  (F.map_comp _ _).symm

end

/-! ## Wiring -/

open DG _root_.CategoryTheory
open LatticeModifications Cache Sweep Detect Mountain Bill Replay
open Filter _root_.Topology MeasureTheory UpperHalfPlane

variable {W : Type} {X Y : Cast}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] {μ : Measure G}
  {L : Sweep.Grid}
variable [NormedAddCommGroup W] [NormedSpace ℝ W]
variable [Probe.PricingAPI]
  {i : Poster W L.d X} {j : Poster W L.d Y}
  {K : Set W} {b : Booth W (Jordan μ) Y.base.toDial}
  {p : Bridge X.base.toDial b.cache}
  {n : ℕ} {Ω : Jordan μ}

section
open Detect.Signal

abbrev tower (X : Cast) (u : ℝ) := X.H.P (imag u)

omit [Probe.PricingAPI] in
lemma tower_one (X : Cast) : tower X 1 = X.H.P I :=
  congrArg _ imag_one

namespace Pilot

variable (d : Pilot L i j K b p n Ω)

abbrev detour : b.cache.C.Obj ⥤ b.cache.C.Obj :=
  p.back.h ⋙ d.x.h ⋙ p.send.h

lemma outfit : Drapery (heights b.cache) d.detour d.rate := by
  rw [d.rate_line]
  exact Stitch.outfit d.claim.wearsX
    (d.fits.scalary.of_iso (p.back.hComp p.send))
    (fun _ => DMap.shows_one.mp (d.fits.send _))
    (fun _ => DMap.shows_one.mp (d.fits.back _))

abbrev flightBow :=
  dress (cashBow Ω d.lot.T) d.detour d.outfit.exact

include d in
lemma display (σ : Index) (u : ℝ) (hu : 1 ≤ u) :
    (tower X u).Display (heights b.cache u) (X.right σ ⋙ p.send.h) :=
  (d.left.bright.right σ _ (by rwa [imag_im (by linarith)])).trans
    (DMap.shows_one.mp (d.fits.send _))

lemma wire (σ : Index) (u : ℝ) (hu : 1 ≤ u) :
    Plug (tower X u) d.D.stage.bow
      (heights b.cache u) d.flightBow (X.right σ ⋙ p.send.h) 1 := by
  refine junction (d.display σ u hu) ?_
  intro v w f
  rw [flightBow, dressed]
  exact (joins (corner_act (d.matched.sync σ) f) (d.ticket _)).map p.send.h

include d in
lemma read (σ : Index) (w : W) :
    i.pay σ w = (b.house.fee w) ∘ (X.right σ ⋙ p.send.h).obj := by
  funext v
  exact (d.left.paid.compare σ w v).trans
    ((d.left.wages w) ▸ (d.fits.sent w _).symm)

lemma lights :
    ∃ s, Socket (tower X) b.terms.grid.g d.D.stage.bow d.radius s ∧
      ∀ f ∈ patrons L i K, Lamp (tower X) b.terms.grid d.D.stage.bow f s := by
  obtain ⟨s, e⟩ := d.engine
  have socket := e.drapedSocket d.outfit d.ok.meter
  refine ⟨_, socket.pull (d.wire 1), ?_⟩
  change Submodule.span ℝ _ ≤ lamps _ _ _ _
  rw [Submodule.span_le]
  rintro _ ⟨w, hw, σ, rfl⟩
  obtain ⟨ch, m, -, hb⟩ := d.ok.fees w
  have lamp := e.drapedLamp d.outfit ch hb
    (d.ok.backs.flare d.domain (d.ok.okay w) (d.ok.lights hw) _ _ d.opens.T)
  rw [d.read σ w]
  exact lamp.pull (d.wire σ) socket.toRate

lemma source : (X.H.P I).Sends (X.H.P I) d.D.stage.bow.A 0 := by
  obtain ⟨_, w, _⟩ := d.lights
  rw [← tower_one]; exact w.src 1 le_rfl

lemma sparks {ε c : ℝ} {k : ℕ}
    (hc : Signal.cost b.terms.grid.s ≤ c)
    (fit : d.radius * (256*k)^b.terms.grid.g ≤ 1) :
    Sparks (patrons L i K) d.D.stage.bow c ε k := by
  obtain ⟨_, w, m⟩ := d.lights
  intro f hf hb ht
  rw [← tower_one] at hb ht ⊢
  exact (m f hf).quick (lower_ready d.ok.grid (d.display 1)) w hb hc fit ht

end Pilot

end

/-! ## Quoting -/

variable {ε c : ℝ} {w : Watch} {k : ℕ}

omit [Probe.PricingAPI] in
lemma glove {F : X.H.Act ⥤ Y.H.Act}
    (hf : TriCat.Exact F)
    (m : ∀ k v, Drift (X.H.P (L.gap k)) (Y.H.P (L.gap k)) 1 ε v (F.obj v))
    (plain : ∀ v, X.plain v → Y.plain (F.obj v)) :
    Glove L X.portable Y.portable F ε := by
  have mass (k) v := (m k v).mass
  simp only [one_mul] at mass
  refine ⟨fun k _ => ⟨fun _ v => (m k v).lower, fun _ v => (m k v).upper⟩,
    fun k _ => mass k, fun B h => ⟨?_, h.2.image hf (mass 0)⟩⟩
  rintro _ ⟨v, hv, rfl⟩
  exact plain v (h.1 v hv)

lemma Pilot.quote (d : Pilot L i j K b p n Ω)
    (hc : Signal.cost b.terms.grid.s ≤ c)
    (fit : d.radius * (256*k)^b.terms.grid.g ≤ 1)
    (h : d.Placid ε)
    (pay : Freight (d.left.fare w (n+1)).port (d.right.fare w n).port
      d.D.stage.edge d.D.stage.bow c ε) :
    d.Quote w c ε k := by
  have m := d.matched
  refine ⟨⟨m.stageS, m.stageL, glove m.stageS h.stage m.plainS, pay.gap, ?_, pay.advance⟩,
    ⟨glove d.D.stage.bow.exactT h.cost m.plainT, pay.launch, d.source, ?_⟩, d.sparks hc fit, h⟩
  · intro C
    obtain ⟨a, -, -, b⟩ := pay.advance
    refine ⟨?_, (d.left.bright.coals C).image m.stageL b⟩
    rintro _ ⟨v, hv, rfl⟩
    exact m.plainL v ⟨hv.1, le_rfl⟩
  · intro v
    simpa only [Grid.gap, Complex.ofReal_one, one_mul] using (h.cost 0 v).charge

lemma offers (ok : b.badge.meter.OK)
    (hc : Signal.cost b.terms.grid.s ≤ c)
    (tickets : AirFare L b.badge w (dawn L) c) :
    Offers L i j K b p w c := by
  intro n hn k hk ε hp le
  obtain ⟨δ, pos, t⟩ := tickets n hn ε hp
  have kt : 0 < (256*(k:ℝ))^b.terms.grid.g := by positivity
  obtain ⟨r, pr, s⟩ := radius_cheap (p := p) (i := i) (j := j) (K := K)
    (lt_min (div_pos one_pos kt) (Real.rpow_pos_of_pos hp b.badge.meter.g)) ok
  refine ⟨min δ r, lt_min pos pr, fun Ω d h => ?_⟩
  obtain ⟨x, y⟩ := le_min_iff.mp (s d (d.tiny_mono h (min_le_right _ _)))
  apply d.quote hc ((le_div_iff₀ kt).mp x) (d.placid hp le y)
  have u := d.tiny_mono h (min_le_left _ _)
  refine t d.left.managed d.right.managed d.taut d.tied (d.tiedFoot 1) ?_ ?_ u.2.2
  · change (d.lot.line.a : ℝ) ≤ δ
    rw [d.opens.aperture]; exact u.1
  · change d.lot.line.offset ≤ δ
    rw [← d.offset_line]; exact u.2.1

public theorem office [Probe.FundingAPI] [DashAPI] : OfficeHours := by
  intro W _ _ G _ _ _ μ X Y L i j K b p w ok hw
  obtain ⟨C, r⟩ := air L (dawn L) ok.ready hw
  filter_upwards [eventually_ge_atTop C,
    eventually_ge_atTop (Signal.cost b.terms.grid.s)] with c h hc
  exact offers ok.ready.1 hc (r c h)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch
