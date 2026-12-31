module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Paint.Edge
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdStationBounds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeUncutLocalLaw
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SixthChannelsStation
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSymAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondUniform
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds

/-!
# The cavity comparison and forcing estimate (EFill.2)

Internal implementation for `Third.Fill.Raw`.
On the whole tube we have enough derivatives to bound the wave
residual of the template in very high norms. At an Eulerian cavity
point x, move to its `origin` z in the stationary geometry
(corresponding aligned point). The residual there is very small,
by high-order agreement with the station (pinned template follows
the remainder; cusp vanishes; station solves; chart shift is cheap).
Since x is very close, we get the same smallness at x. In lower orders
the same reasoning shows the template itself is very close to the station.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Paint

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Epoch Price

open Wedge Cyl Set Filter Topology Gauge
open scoped Accelerate

open ER

epoch_bundle Nook where
  bounds := station_bounds
  edge := Edge.usually
  sensor := stationFIR
  window := wedge_readPatch

attribute [local instance] Nook.edge Edge.site Site.regular Nook.bounds

variable [Epoch] [Nook] {x : ℋ (X 4)}

lemma adm [Ladder] (hx : Here x) :
    K.g.Adm (tensor template x) ∧ K.g.Adm (tensor home x) := by
  obtain ⟨m, ht, h⟩ := (StationBounds.safe .inner x hx.unit).exists_cv
  change Temporal m at ht
  change Cv (tensor home x) m at h
  have go {f : ℋ TenF} (cv : Cv (tensor f x) m) : K.g.Adm (tensor f x) :=
    ⟨(cv.ev ht.eventually).mono (fun e => e (unpack_symm _)),
      (cv.post ht.temporalSize_cont).dom.of_ordinary⟩
  exact ⟨go (h.perturb_bd (.of_dom ((template_low hx).val.clm unpackCLM))
    (by norm_num)), go h⟩

abbrev law0 : ℋ Frozen := (station.law .inner).base

lemma data_twin (hx : Ev (x ∈ tube 1)) {k : ℕ∞} {d : ℋ ℝ} :
    K.g.Twin k law0.data law0.data x 1 d := by
  have a : K.g.Sym k law0.data x 1 1 :=
    Frozen.data_sym
      ((Sym.of_ordinary (StationBounds.aux .inner x hx)).lower le_top)
      (Sym.zero.congr (Nook.sensor.lam.mono fun e => EventuallyEq.of_eq e))
      (Sym.zero.congr (Nook.sensor.f.mono fun e => EventuallyEq.of_eq e))
  exact ⟨a, a, by simp only [sub_self]; exact Sym.zero⟩

variable [Ladder]

/-- Transfer jet smallness back from the stationary Eulerian point. -/
lemma return_small {f : ℋ TenF} {k : ℕ∞} (hx : Here x)
    (hk : k ≤ coat) (hf : ∀ y : ℋ (X 4), Here y → K.g.Sym (k+1) f y 1 1)
    (hz : K.g.Sym k f (origin x) 1 (K.val ^ accuracy)) :
    K.g.Sym k f x 1 (K.val ^ accuracy) := by
  have fits : K.g.Fits k origin x 1 1 :=
    (driftK ((φ_drift hx.inv.room).lower le_top)).fits_one.comp
      (driftK ((inv_drift hx).lower hk)).fits_one
  simpa using! (hz.comp fits).sub (shift hk hx hf)

/-- Order needed on the raw residual. -/
@[price_unfold] abbrev need : ℕ := root+480

section Cavity
open scoped VDom

variable {r : ℋ ℝ} (hr : Ev (r ∈ levels)) (cav : Ev (x ∈ work r \ wedge r))
include hr cav

omit [Ladder] in
lemma cavity_here : Here x := work_small hr (cav.mono fun i => i.1)

lemma off : Ev (origin x ∉ readPatch) := by
  obtain ⟨C, h⟩ := cache
  obtain ⟨b, bp, s⟩ := Nook.window
  have lt : Ev (dist x (origin x) < b) := by
    have d : K.Bd accuracy (dist x (origin x)) :=
      (chart_dist _).congr (maps.right.mono fun e => by rw [e x]; rfl)
    vdom [d, bp, accuracy_neg]
  evt [lt, s, h, hr, cav] with lt w h hr cav
  intro mem
  have p := w _ hr _ mem lt.le
  exact cav.2 (((h.level _ hr).punct x).mp p).1

lemma solves : Ev (law0.F home =ᶠ[𝓝 (origin x)] 0) := by
  have hz : Here (origin x) := (cavity_here hr cav).inv.phi
  evt [Site.good, Nook.sensor.patched, off hr cav, hz]
    with good patch away hz
  have nb : ∀ᶠ t in 𝓝 (origin x), t ∈ Cyl.tube 1 :=
    continuous_rad.continuousAt.eventually (ge_mem_nhds (lt_of_le_of_lt hz (by norm_num)))
  filter_upwards [nb, patch.closed.isOpen_compl.mem_nhds away] with t ht out
  rw [law0, ← patch.F_off out]
  exact good.bg.solved .inner t ht

/-- At the stationary image of the cavity: high-order agreement
of pinned template and aligned station components gives high-order
agreement also in Eulerian coordinates. -/
lemma at_source :
    K.g.Sym (need+2) (template - home) (origin x) 1 (K.val ^ accuracy) := by
  let z : ℋ (X 4) := origin x
  let y : ℋ (X 4) := ψ z
  have hz : Here z := (cavity_here hr cav).inv.phi
  have ey : Ev (y = chartInv x) := Site.good.mono fun g => g.solves.charts.psi_phi _
  obtain ⟨C, h⟩ := cache
  have hazy : Ev (gapX y ≤ ζ.val ^ (-haze)) := by
    evt [h, hr, cav, ey]
    rw [ey]
    exact ((h.cavity hr cav).small.trans (h.swell.trans clip_fits)).le
  have pin : K.g.Sym (need+2) (pinned - full) y 1 (K.val ^ accuracy) := by
    apply ((pinned_core hazy).lower (by norm_cast; price only)).congr
    evt [h, hr, cav, ey, (in_haze hazy).fits, clear] with h hr cav ey f c
    rw [ey] at f ⊢
    have gap := h.cavity hr cav
    exact EventuallyEq.rfl.sub (c _ hr _ _ gap.punct f gap.up.le).symm
  dsimp only [y] at pin
  have corr := pin.comp (driftK ((ψ_drift hz.room).lower le_top)).fits_one
  have move := inv_replace (k := need+2) (by norm_cast; price only) hz
    (fun _ hy => (pinned_K hy).lower (by norm_cast; price only))
  apply (move.add corr).congr
  evt [Site.good] with g
  exact Eventually.of_forall (by
    intro u
    have : full (ψ u) = home u := congrArg home (g.solves.charts.phi_psi u)
    simp [this, template])

/-- Bare reduced operator on template: very small through high orders
in the cavity. -/
lemma error :
    K.g.Sym need (law0.F template) x 1 (K.val ^ accuracy) := by
  have hx := cavity_here hr cav
  refine return_small hx (by norm_cast; price only) ?_ ?_
  · intro y hy
    have ad := (adm hy).1
    exact (Frozen.F_twin ((template_K hy).lower (by norm_cast; price only)).twin
      ad ad (data_twin hy.unit)).left
  have hz : Here (origin x) := hx.inv.phi
  obtain ⟨ad, ad'⟩ := adm hz
  have twin : K.g.Twin (need+2) template home (origin x) 1 (K.val ^ accuracy) := by
    have match_ := at_source hr cav
    have reg := (template_K hz).lower (l := need+2) (by norm_cast; price only)
    refine ⟨reg, ?_, match_⟩
    simpa using! reg.sub (match_.mono (by vdom [accuracy_neg]))
  apply (Frozen.F_twin twin ad ad' (data_twin hz.unit)).sub_sym.congr
  exact (solves hr cav).mono fun h => h.mono fun _ e => (sub_eq_self.mpr e).symm

/-- Through lower orders (available globally on the station) we
also transfer back the metric agreement. -/
lemma template_home :
    K.g.Sym quart (template-home) x 1 (K.val ^ accuracy) := by
  refine return_small (cavity_here hr cav) (by norm_cast; price only) ?_
    ((at_source hr cav).lower (by norm_cast; price only))
  intro y hy
  exact ((template_K hy).lower (by norm_cast; price only)).sub
    ((symK (home_sym hy.room)).lower (by norm_cast; price only))

end Cavity

/-! ## Output estimates -/

lemma cavity_low {r : ℋ ℝ} (hr : Ev (r ∈ levels)) :
    (View.of K (work r \ wedge r)).Low quart accuracy (template-home) :=
  View.low_of.mpr (fun _ => template_home hr)

lemma cavity_error {r : ℋ ℝ} (hr : Ev (r ∈ levels)) :
    (View.of K (work r \ wedge r)).Low need accuracy (law0.F template) :=
  View.low_of.mpr (fun _ => error hr)

lemma close80 (hx : Ev (x ∈ work 80)) :
    K.Bd accuracy ((pre-home) x) := by
  obtain ⟨C, geom⟩ := cache
  by_cases w : Ev (x ∈ wedge 80)
  · have e := (geom.and w).mono fun p =>
      p.1.edge level80 (by norm_num) (((p.1.level _ level80).wedge_mem _).mp p.2)
    refine (clip_close (work80 hx).unit e).congr ?_
    evt [geom, w]
    simp [geom.eq80 w]
  · have e := hx.and (Ev.not_iff.mpr w)
    refine (Scale.Bd.of_dom (template_home (.all level80) e).val).congr ?_
    evt [geom, e]
    simp [(geom.cavity_germ level80 e).eq_of_nhds]

lemma close : (View.of K (work 80)).Bd accuracy (pre-home) :=
  View.bd_of.mpr (fun _ => close80)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Paint
