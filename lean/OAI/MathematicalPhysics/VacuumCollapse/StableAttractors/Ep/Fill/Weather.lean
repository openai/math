module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Region.ThirdKitRulings
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.MacroWeather
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Margin.MacroMargin
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRaysScene
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonScales
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcReprice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcTapeDom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Epoch.EpochBundle -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRootPrice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.EpochSubpower -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthExteriorMarkers -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthMacroFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundrySpecs -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CoreModel.SecondWideAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Climate -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Foot -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Safety -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutHostAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeWorldAPI

-- internal

/-!
# Safe macro estimates

On a safe site we're in the chamber and inside the full tube. Thus climate gives,
among other things, low derivative bounds for the host and comparison
to the scene. Higher derivatives of both host and actual field are
controlled from exterior bands (annulus and exterior) or the macro
ribbon bounds (interior). For the host we combine low and high to
give the requested tame estimates for derivatives, taking a loss in
per-derivative price.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill

set_option autoImplicit false

open Fourth Filter Topology

/-- Forecast at safe macroscopic locations. In addition to the weather
bounds used for propagation, includes exact host agreement sufficiently
far from rulings, and the comparison to the scene metric. -/
public structure LocalForecast [Epoch] (R : Region) (x : ℋ (X 4)) : Prop where
  weather : Weather R K x
  away : Ev (Away R.rulings (shutter ^ (0.8 : ℝ)) x → R.actual =ᶠ[𝓝 x] R.host)
  zone : Ev (x ∈ R.scene.zone)
  shadow : H.Bd (-dr) (tape 1 R.scene.g x - tape 1 (ER.tensor R.host) x)

-- begin internal

namespace Forecast
open scoped Dominance Epoch Price

open scoped Accelerate
open Gauge Cyl ER Set

epoch_bundle Table where
  c := climate
  clear := clearSky
  safety := safe_macro
  vac := climate_vac
  u := uncutBook
  n := nominal
  w := wedges
  good := station_good
  steps := ladder
  marker := markersX

/-! ### Turning the host bounds into Soft -/
section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {x : ℋ (X 4)} {f : ℋ (X 4 → F)}

abbrev Slope (x : ℋ (X 4)) (f : ℋ (X 4 → F)) (c : ℝ) :=
  K.g.Sym ⊤ f x (fun _ => K.val ^ c) 1

lemma tame (sm : Ev (CAt ⊤ f x)) {c : ℝ} (s : Slope x f c) :
    K.Tame x c 0 f :=
  ⟨sm, by simpa using! s⟩

lemma soft [Epoch] {R : Region} {n : ℕ} (hn : n ≤ 3)
    (sm : Ev (CAt ⊤ f x)) (low : ordinary.Sym n f x (fun _ => 1) 1)
    (s : Slope x f (R.soft / 4)) :
    Soft R K x n f := by
  refine ⟨low.of_ordinary, fun w hw => ?_⟩
  apply tame (sm.mono fun h => h.pds w le_top)
  have base : K.g.Dom (pds w f x) 1 :=
    low.of_ordinary.bound_one w (by exact_mod_cast hw)
  refine ((s.pds w le_top).drift.reprice (fun _ => ?_) (fun _ => ?_)).sym base
  · dominance only [R.soft_pos]
  · simp only [List.map_const', List.prod_replicate]
    dominance only [R.soft_pos, hw.trans hn]

variable [Epoch]

lemma via_ribbon {g : ℋ (X 4 → F)} {b c : ℝ}
    (high : K.g.Sym ⊤ g x (fun _ => H.val ^ b) 1)
    (eq : Ev (f =ᶠ[𝓝 x] g)) (hc : a * b ≤ c) : Slope x f c :=
  (high.congr eq).cost fun _ => by simp only [H_pow]; dominance only [hc]

lemma via_band {n : ℕ} {b c : ℝ}
    (high : (View.all H (X 4)).Band n b 0 f)
    (hb : 0 ≤ b) (hc : a * b ≤ c) :
    Slope x f c := by
  apply via_ribbon (g := f) _ (.all EventuallyEq.rfl) hc
  have h := high.sym hb x trivial
  simp only [View.all, Real.rpow_zero, one_mul] at h
  exact ⟨h.uc, fun w hw _ => H_dom.mp (h.bound w hw)⟩

lemma soft_stable (R : Region) (hf : Stable f) : Soft R K x 2 f := by
  refine soft (by decide) (hf.smooth.mono fun h => h x trivial) ((hf.low x).lower le_top) ?_
  exact (hf.low x).of_ordinary.cost fun _ => by dominance only [R.soft_pos]

lemma null {u : ℋ (X 4 → F)} (hn : (View.of K uncut).Null u) (hx : Ev (x ∈ uncut))
    (w : List (Fin 4)) : K.Negl (pds w u x) :=
  fun c => .of_dom ((View.low_of.mp (hn w.length c) x hx).bound_one w le_rfl)

end

variable [Epoch]

lemma temporal {g : ℋ TenF} (h : Smooth g) (x : ℋ (X 4)) :
    Ev (TemporalAt ⊤ (tensor g) x) := by
  evt [h.smooth, h.temporal] with s t
  exact ⟨unpackCLM.contDiff.contDiffAt.comp _ (s x trivial), Eventually.of_forall t⟩

omit [Epoch] in
lemma bounded {E : Type} [SeminormedAddCommGroup E] {u : ℋ E} {C : ℝ}
    (h : Ev (‖u‖ ≤ C)) : K.Bd 0 u := by dominance only [h]

lemma size {g : ℋ TenF} (h : Smooth g) (x : ℋ (X 4)) :
    K.Bd 0 (temporalSize (tensor g x)) := by
  obtain ⟨C, h⟩ := h.size
  apply bounded (C := C)
  evt [h] with h
  rw [Real.norm_eq_abs, abs_of_nonneg (by unfold temporalSize Mat.lapse; positivity)]
  exact h x

variable [Table]

lemma domains (R : Region) : Ev (R.safe ⊆ (tube 1 ∩ R.chamber) ∩ R.scene.zone) := by
  obtain ⟨_, w⟩ := Table.w.geom
  obtain ⟨_, _, m⟩ := Table.marker.point
  evt [w, m] with w m
  intro x hx
  cases R with
  | interior =>
    have l : 58 ∈ levels := by norm_num [levels]
    have work := (w.level _ l).subset (((w.level _ l).punct x).mp hx).1
    have up (r : ℝ) (hr : 58 ≤ r) : x ∈ Ep.work r :=
      ⟨work.1, work.2.trans (mul_le_mul_of_nonneg_right hr w.delta.le)⟩
    exact ⟨⟨work.1, up 60 (by norm_num)⟩, up 100 (by norm_num)⟩
  | annulus =>
    have g : 0.5 ≤ startX .inner x := le_trans (by norm_num) hx.2.1
    refine ⟨⟨hx.1, hx.1, g⟩, hx.1, ?_⟩
    rwa [m.start_annulus, le_div_iff₀ m.delta_pos] at g
  | exterior =>
    exact ⟨⟨hx.1, hx.1⟩, hx.1⟩

variable {R : Region} {x : ℋ (X 4)}

lemma ord : (3 : ℕ∞) ≤ temperOrder := by
  have := Table.steps
  norm_cast
  unfold temperOrder
  price only

lemma book : UncutBook tuned := Table.u _ (.all tuned_norm)

lemma slopes (t : Ev (tube 1 ∈ 𝓝 x))
    (i : R = .interior → EuMacro tuned x ∧ Ev (x ∈ uncut)) :
    Slope x R.host (R.soft / 4) ∧ Slope x R.actual coarse := by
  have := Table.steps
  have exterior (s : Side) :
      Slope x s.region.host (s.region.soft / 4) ∧ Slope x (gX s) coarse := by
    refine ⟨via_band (Table.c.host_x s) (Epoch.tiny_pos _).le ?_,
      via_band (Table.c.actual_x s) (by norm_num) (by price only [a_pos])⟩
    cases s <;>
      simp only [Side.region, Region.soft, Region.mesh, Region.base, hostX] <;> price only
  cases R with
  | annulus => exact exterior .inner
  | exterior => exact exterior .outer
  | interior =>
    obtain ⟨macro', cut⟩ := i rfl
    constructor
    · refine via_ribbon (b := σI) (book.nice.host.high macro')
        ((Table.c.host_i.and t).mono fun p => p.1.eventuallyEq_of_mem p.2) ?_
      simp only [Region.soft, Region.mesh, Region.base, σI]
      price only
    · apply via_ribbon (b := 4) (g := gUNiceOn tuned) _ _ (by price only [a_pos])
      · simpa using book.nice.u.high macro'
      evt [Table.n.uncut_exact, cut] with eq hx
      exact (eq x hx).2

lemma scene (hx : Ev (tube 1 ∈ 𝓝 x)) :
    H.Bd (-dr) (tape 1 R.scene.g x - tape 1 (tensor R.host) x) := by
  have near := View.low_of.mp (Table.c.temper R).match_host x (hx.mono mem_of_mem_nhds)
  have close : H.g.Sym temperOrder (tensor R.host - R.scene.g) x
      (fun _ => 1) (H.val ^ (-0.03 : ℝ)) := by
    apply (near.clm unpackCLM).congr
    evt [Table.good, hx] with g hx
    filter_upwards [hx] with y hy
    have eq : R.scene.g y = station.G R.rulingSide y := by
      have w := g.bg.geometry.geo
      rw [← CoreModel.wide_eq w.good w.pos w.periodic _ hy]
      cases R <;> rfl
    change tensor _ y - _ = unpackCLM (_ - _)
    rw [eq, map_sub]
    rfl
  have := Table.steps
  apply Scale.Bd.mono (a := -0.03) _ (by unfold dr; price only)
  refine .of_dom (Sym.tape_difference ?_
    ((temporal (Table.c.temper R).host x).mono fun h => h.smooth.lower le_top))
  apply Sym.lower _ (le_trans (by decide) ord)
  simpa using! close.neg

lemma localForecast {δ : ℋ ℝ} (margin : Margin δ) (safe : Ev (R.safeAt δ x)) :
    LocalForecast R x := by
  obtain ⟨near, chamber, zone⟩ :
      Ev (tube 1 ∈ 𝓝 x) ∧ Ev (x ∈ R.chamber) ∧ Ev (x ∈ R.scene.zone) := by
    simp only [← Ev.and_iff]
    evt [margin.pos, safe, domains R] with p s d
    exact ⟨mem_of_superset (Metric.closedBall_mem_nhds _ p) (fun _ b => (d (s b)).1.1),
      (d (s.mem p.le)).1.2, (d (s.mem p.le)).2⟩
  have i (eq : R = .interior) : EuMacro tuned x ∧ Ev (x ∈ uncut) := by
    subst R; exact Table.safety _ margin _ safe
  refine ⟨?_, Ev.imp_iff.mpr (fun a => (Table.clear R δ margin x safe a).germ), zone, scene near⟩

  obtain ⟨host, actual⟩ := slopes near i
  have tube := near.mono mem_of_mem_nhds
  have t := Table.c.temper R
  obtain ⟨d, hd, lower⟩ := t.rho_pos
  obtain ⟨C, inv⟩ := t.inv
  have lo := lower.mono fun h => h x
  have norm := (inv.and tube).mono fun p => p.1 x p.2
  obtain ⟨_, _, resilience⟩ := t.resilient
  refine {
    le := Ev.all le_rfl
    center := tube.mono fun hx => (norm_le_len _).trans (le_trans hx (by norm_num))
    host := soft le_rfl (t.host.smooth.mono (· x trivial)) ((t.low x).lower ord) host
    aux := soft_stable _ t.aux
    temporal := temporal t.host x
    size := size t.host x
    rho_pos := lo.mono (hd.trans_le ·)
    smooth_rho := t.rho.smooth.mono fun s => s x trivial
    rho := ((t.rho.low x).lower le_top).of_ordinary
    rho_lo := by dominance only [lo, hd]
    drho := (t.drho.and tube).mono fun p => p.1 x p.2
    norms := ((t.norms.low x).lower le_top).of_ordinary
    norms_invX := bounded (C := C) (norm.mono And.left)
    norms_invC := bounded (C := C) (norm.mono And.right)
    damped := (resilience.and chamber).mono fun p => (p.1 x p.2).1.damped
    actual := tame (t.actual.smooth.mono (· x trivial)) actual
    temporal_actual := temporal t.actual x
    size_actual := size t.actual x
    vacC := ?_
    vacF := ?_ }
  · rintro w rfl
    exact null Table.vac.2 (i rfl).2 w
  · rintro w rfl
    exact null Table.vac.1 (i rfl).2 w

end Forecast

-- end internal

/-- The macro forecast is available. -/
public theorem localForecast : Usually (
    ∀ (R : Region) (δ : ℋ ℝ), Margin δ →
      ∀ x : ℋ (X 4), Ev (R.safeAt δ x) → LocalForecast R x) := /-impl-/
  Usually.mono Forecast.Table.usually fun _ _ _ margin _ => Forecast.localForecast margin

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill
