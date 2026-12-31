module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.AccessTools
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.BeaconAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.EdgeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldFlashAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Damping.TransferAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Tangent
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.SphereChamber
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Signal.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Lite
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.CalTemporal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Cyc.CycDensity
import Mathlib.Tactic.ScopedNS
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Access to stations: persistence

See `Access` (Xa1 and Xf2, with the non-creased variant Ac-Ae). The key
issue is continuing a route on approach to a tangency. Pin rank
(a nonzero first variation along the vacuum locus) makes the split side
locally path-connected through splits with modest loss of derivatives;
gaining access to that side can neither stop nor restart.

Proof organization:

* `Floor.persists` and `Ground.stable`: stability at the lower
  regularity used along walks, given vacuum. Here "ground" means
  floor properties plus the geometry required of stages; not
  related to the wave unknown type `Ground`.
* `visits_path`: strict access is constant along continuous paths
  through split pins, by realizing them as walks. `relay` lemmas
  for repetition.
* `Verdict`: a local answer to the strict access test from the split
  side. The access invariant for stages, defined by approach from that
  side, agrees at active stages; use the rank to split.
* `Projects`, `Works`: retract near a stage from ambient periodic
  metrics to vacuum. With a loss of derivatives we get a C¹ map on
  the ambient spaces.
* `Stage.verdict`: the pin device composed with the retraction gives
  a C¹ height function on a neighborhood in the ambient space;
  splitting corresponds to positive height (near a ranked stage).
  It has nonzero derivative as witnessed by the rank curve itself:
  vacuum points are fixed! `pivot` paths to a common point give local
  connectedness on the positive side and so a verdict.
* `Ranked.smooth`: make a continuous rank witness at a high station
  with any rank witness; use density and the same retraction.
  `Stage.ranked_of_tangent`: make one from a high linearized solution
  detected by the pin device. We only need a solution through the cap
  edge (`Render.fixes_tangent`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal

set_option autoImplicit false
noncomputable section

section
open scoped Ultra.UPar
open Cyl Ultra Geometry Filter Set
open World.Signal (FlashAPI)
open Bichar (Phase)
open scoped Topology ContDiff FastInstances FastInstances.Elementwise
open scoped Matrix.Norms.Elementwise

variable {z : Zone} {p : ℕ} {g : Fabric} {e : Phase}

local notation "C" p:arg k:arg => Cyc p k (EAlg.Ten ℝ)

/-! ## Persistence in geometry -/

open World

theorem idx {n : ℕ} : (n : ℕ∞ω) ≤ ∞ := by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤)

theorem Zone.Proper.room (hz : z.Proper) : Render.coreLevel + Render.loss 2 ≤ z.θ.M := by
  rw [Render.coreLevel_eq, Render.baseLevel_eq, Render.loss_eq]
  upar at hz.valid.tower

theorem Zone.Proper.gap (hz : z.Proper) : z.θ.G + 5 ≤ z.θ.M := by
  upar at hz.valid.tower

theorem Zone.Proper.pinZone (hz : z.Proper) : PinZone rim stop z.K :=
  ⟨hz.compact, fun _ hx => hz.subset hx⟩

theorem Floor.edge (hg : Floor z p g) (hz : z.Proper) :
    EdgeSetup (ge g) (shift p) rim stop z.θ.G :=
  ⟨hg.period_pos, hg.period, by norm_num [rim], hg.setup hz,
    by upar at hz.valid.tower, fun x _ =>
      contDiffAt_back idx
        ((hg.cd.contDiffAt (place_ne .e x)).of_le (by exact_mod_cast hz.gap))⟩

section
variable {ι : Type} {l : Filter ι} {f : ι → Fabric}

theorem Floor.limit (hg : Floor z p g) (hz : z.Proper)
    (hf : ∀ᶠ i in l, Floor z p (f i)) (hc : TendsCOn z.θ.M l f g X) :
    EdgeLimit l (fun i => ge (f i)) (ge g) (shift p) rim stop z.θ.G where
  seed := hg.edge hz
  setup := hf.mono fun _ h => h.edge hz
  strong := by
    refine ⟨{x | 0.112 < rad (sp x)}, ?_, ?_, ?_, fun _ hx => hg.base.sliced_e (le_of_lt hx),
      hf.mono fun _ h _ hx => h.base.sliced_e (le_of_lt hx)⟩
    · exact isOpen_lt continuous_const (continuous_rad.comp continuous_sp)
    · exact fun _ hx => lt_of_lt_of_le (by norm_num [rim]) hx.1
    · exact ((tendsCOn_back idx hc .e).mono (subset_univ _)).of_le (by exact_mod_cast hz.gap)

variable [Damping.TransferAPI] [Render.UpgradeAPI] [FlashAPI]
variable [l.IsCountablyGenerated]

theorem Floor.persists (hg : Floor z p g) (hz : z.Proper)
    (ho : ∀ᶠ i in l, Echo p (f i) ∧ IsCd z.θ.M (f i) ∧ Render.Vac ceiling (f i))
    (hc : TendsCOn z.θ.M l f g X) :
    ∀ᶠ i in l, Floor z p (f i) := by
  have hr : ∀ᶠ i in l, Render.Reg ceiling p (f i) := by
    obtain ⟨ε, hε, hs⟩ := hg.reg.stable
    have hk : Render.coreLevel ≤ z.θ.M := le_trans (Nat.le_add_right ..) hz.room
    have ht := (cdGauge_tendsto_iff_echo hg.reg.hp
      (ho.mono fun _ h => ⟨h.2.1.at_zero, h.1⟩) hg.reg.cd hg.reg.echo).mpr
      (hc.of_le (by exact_mod_cast hk))
    filter_upwards [ho, ht ε hε] with i hi ht
    exact hs hi.1 ht hi.2.2
  have hb : ∀ᶠ i in l, Base (f i) ∧ Damping.Damped (101 * z.θ.M) (f i) := by
    refine eventually_iff_near.mpr fun i hi => ?_
    have ht := (hc.of_le (by exact_mod_cast hz.two_le_M : 2 ≤ (z.θ.M : ℕ∞ω))).reindex hi
    have he := hi.ev (hr.mono fun _ h => h.echo)
    have hb := Damping.Modeled.of_echo Damping.stableBase hg.base hg.reg.hp hg.reg.echo he ht
    exact ev_and.mpr ⟨hb.ev_base.mono (fun h => h.1), hg.damp.ev hg.reg.hp hg.reg.echo he ht⟩
  obtain ⟨d, hd, hflash⟩ := hg.flash
  have hs : ∀ᶠ i in l, Setup (ge (f i)) rim stop ∧
      Bichar.shift (shift p) (ge (f i)) = ge (f i) := by
    filter_upwards [ho, hb] with i hi hb
    have hx := hi.2.1.of_le (by exact_mod_cast hz.two_le_M : 2 ≤ (z.θ.M : ℕ∞ω))
    exact ⟨hb.1.setup_e (fun _ h => (hx.contDiffAt h).contDiffWithinAt)
        ⟨by norm_num [rim], by norm_num [rim]⟩ ⟨by norm_num [stop], by norm_num [stop]⟩,
      funext (hi.1.back .e)⟩
  have hf := hflash.periodic (hg.setup hz) hd hg.period_pos hs
    ((tendsCOn_back idx hc .e).mono (subset_univ _)).tendstoLocallyUniformlyOn
  obtain ⟨D, hD, room⟩ := hg.room
  have rooms : ∀ᶠ i in l, Signal.Room (ge (f i)) D := by
    let U := {x : V 4 | 0.112 < rad (sp x)}
    have o : IsOpen U := isOpen_lt continuous_const (continuous_rad.comp continuous_sp)
    have ht : TendsCOn 2 l (fun i => ge (f i)) (ge g) U :=
      ((tendsCOn_back idx hc .e).mono (subset_univ _)).of_le (by exact_mod_cast hz.two_le_M)
    have b := Bichar.baseLimit_of_symm o ht (fun _ hx => hg.base.sliced_e (le_of_lt hx))
      (fun _ _ => Eventually.of_forall fun _ => back_symm ..)
    exact room.periodic hg.period_pos (hs.mono fun _ h => h.2) (Bichar.plus_of_tends b ht).toWeak
      (fun _ hx => lt_of_lt_of_le (by norm_num) hx.1)
  filter_upwards [ho, hr, hb, hf, rooms] with i hi hr hb hf rooms
  exact ⟨hr, hi.2.1, hb.2, hb.1, ⟨d, hd, hf⟩, D, hD, rooms⟩

end

structure Ground (z : Zone) (p : ℕ) (g : Fabric) : Prop where
  floor : Floor z p g
  healthy : Healthy (ge g) (shift p) rim stop z.crease z.θ.G z.K
  strict : z.pinned = false → StrictEdge (ge g) rim stop z.θ.G

theorem Stage.ground (h : Stage z p g) : Ground z p g := ⟨h.floor, h.healthy, h.strict⟩

/-- The near-station conclusions used below (including at walk regularity). -/
structure Stable (z : Zone) (p : ℕ) (g : Fabric)
    {ι : Type} (l : Filter ι) (f : ι → Fabric) : Prop where
  ground : ∀ᶠ i in l, Ground z p (f i)
  split : (∃ e, Split z p g e) → ∀ᶠ i in l, ∃ e, Split z p (f i) e
  clear : Clear z p g → ∀ᶠ i in l, Clear z p (f i)
  sign {e : Phase} (ht : Tangency z p g e) {d : Pin.Device}
    (hd : d.Centered (ge g) (shift p) (Pin.cage z.K) e) :
    ∀ᶠ i in l, d.Signed (ge (f i)) (shift p) z.K ∧
      d.Armed (ge (f i)) (shift p) 1 (Pin.cage z.K)

section
variable {ι : Type} {l : Filter ι} {f : ι → Fabric}

theorem Stable.stage (h : Stable z p g l f) (ho : ∀ᶠ i in l, Output z p (f i)) :
    ∀ᶠ i in l, Stage z p (f i) :=
  (h.ground.and ho).mono fun _ h => ⟨h.1.floor, h.2.high, h.1.healthy, h.1.strict⟩

variable [Damping.TransferAPI] [Render.UpgradeAPI] [FlashAPI] [EdgeTransfer]
  [Pin.SignAPI] [Pin.DeviceAPI] [l.IsCountablyGenerated]

theorem Ground.stable (h : Ground z p g) (hz : z.Proper)
    (ho : ∀ᶠ i in l, Echo p (f i) ∧ IsCd z.θ.M (f i) ∧ Render.Vac ceiling (f i))
    (hc : TendsCOn z.θ.M l f g X) :
    Stable z p g l f := by
  have hf := h.floor.persists hz ho hc
  have he := (h.floor.limit hz hf hc).stability
  refine ⟨?_, fun ⟨_, hs⟩ => he.split hz.pinZone hs, he.clear hz.pinZone, ?_⟩
  · have hs : ∀ᶠ i in l, z.pinned = false → StrictEdge (ge (f i)) rim stop z.θ.G := by
      by_cases hp : z.pinned = false
      · exact (he.strict (h.strict hp)).1.mono fun _ hi _ => hi
      · exact .of_forall fun _ h' => (hp h').elim
    filter_upwards [hf, he.healthy hz.pinZone h.healthy, hs] with i hi he hs
    exact ⟨hi, he, hs⟩
  intro e ht d hd
  have hc₂ : TendsCOn 2 l f g X := hc.of_le (by exact_mod_cast hz.two_le_M)
  exact (h.floor.signed hz ht hd hf hc₂).and (h.floor.armed_near hz hd.toArmed hc₂)

theorem Stage.stable (h : Stage z p g) (hz : z.Proper)
    (ho : ∀ᶠ i in l, Output z p (f i)) (hc : TendsCOn z.U l f g X) :
    Stable z p g l f := by
  have hk : (z.θ.M : ℕ∞ω) ≤ z.U := by exact_mod_cast z.M_le_U
  exact h.ground.stable hz (ho.mono fun _ hi => ⟨hi.echo, hi.high.of_le hk, hi.vac⟩)
    (hc.of_le hk)

end

/-! ## Transport along split paths -/

variable {a : Root}
local notation "I" => Icc (0 : ℝ) 1

def Visits (z : Zone) (a : Root) (p : ℕ) (g : Fabric) : Prop :=
  ∃ e, Split z p g e ∧ Faces z a p g e

theorem Visits.faces (h : Visits z a p g) (he : Split z p g e) : Faces z a p g e := by
  obtain ⟨_, hs, hf⟩ := h
  exact hs.uniq _ he.toUp ▸ hf

section

variable [BeaconAPI] [EdgeFacts] [EdgeTransfer]

theorem visits_path (hz : z.Proper) (f : ℝ → Fabric)
    (hg : ∀ t ∈ I, Ground z p (f t))
    (hs : ∀ t ∈ I, ∃ e, Split z p (f t) e)
    (hc : ∀ t ∈ I, TendsCOn z.θ.M (𝓝[I] t) f (f t) X)
    (hv : Visits z a p (f 1)) : Visits z a p (f 0) := by
  choose! e he using hs
  have ce : ContinuousOn e I := by
    intro t ht
    have ht' := ((hg t ht).floor.limit hz
      (eventually_mem_nhdsWithin.mono fun t ht => (hg t ht).floor) (hc t ht)).stability
    exact ht'.upper hz.pinZone (hg t ht).healthy.crossing (he t ht).toUp
      (eventually_mem_nhdsWithin.mono fun t ht => (he t ht).toUp)
  have hp : ∀ᶠ ε in 𝓝[>] (0 : ℝ), z.crease = true →
      ∀ t ∈ I, Pilot (shift p) (ge (f t)) (buoy (e t) ε) := by
    by_cases hb : z.crease = true
    swap
    · exact .of_forall fun _ hh => (hb hh).elim
    have hK := hz.full hb
    have hy := buoy_compact (g := fun t => ge (f t)) (P := shift p) isCompact_Icc
      (fun t ht => ((tendsCOn_back idx (hc t ht) .e).mono (subset_univ _)).of_le
        (by exact_mod_cast hz.two_le_M))
      (fun t ht => hK ▸ (hg t ht).floor.pin_setup hz) ce (fun t ht => hK ▸ he t ht)
    exact hy.mono fun _ hy _ t ht => (hy t ht).1
  refine ⟨_, he 0 (left_mem_Icc.mpr zero_le_one), ?_⟩
  have hf := hv.faces (he 1 (right_mem_Icc.mpr zero_le_one))
  refine ⟨hf.twin, ?_⟩
  filter_upwards [hp, hf.walk] with ε hp hf
  refine (Walk.path (fun t => ⟨f t, buoy (e t) ε⟩) ?_ hc ?_).trans hf
  · intro t ht
    refine ⟨(hg t ht).floor, fun hb => ?_, fun hb => hp hb t ht⟩
    exact ((hg t ht).healthy.north _ (he t ht).toUp hb).strictEdge
      (hg t ht).floor.period_pos (hg t ht).floor.period (he t ht).lt
  · exact fun _ => continuous_buoy.comp_continuousOn (ce.prodMk continuousOn_const)

theorem visits_path_iff (hz : z.Proper) (a : Root) (f : ℝ → C p z.θ.M)
    (hg : ∀ t ∈ I, Ground z p (f t).val ∧ ∃ e, Split z p (f t).val e)
    (hc : ContinuousOn f I) : Visits z a p (f 0).val ↔ Visits z a p (f 1).val := by
  refine ⟨?_, visits_path hz (fun t => (f t).val)
    (fun t ht => (hg t ht).1) (fun t ht => (hg t ht).2) (fun t ht => Cyc.tends (hc t ht))⟩
  have hm : MapsTo (fun t => 1 - t) I I :=
    fun _ ht => ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
  have hc' : ContinuousOn (fun t => f (1 - t)) I :=
    hc.comp (continuousOn_const.sub continuousOn_id) hm
  simpa only [sub_zero, sub_self] using visits_path (a := a) hz (fun t => (f (1 - t)).val)
    (fun _ ht => (hg _ (hm ht)).1) (fun _ ht => (hg _ (hm ht)).2)
    (fun t ht => Cyc.tends (hc' t ht))

end

/-! ## Repetition -/

section
variable {n : ℕ}

theorem Output.relay (h : Output z p g) : Output z (p * n) g :=
  ⟨mul_comm n p ▸ h.echo.mul n, h.high, h.vac⟩

variable [Render.UpgradeAPI]

theorem Floor.relay (h : Floor z p g) (hn : 0 < n) : Floor z (p * n) g :=
  { h with reg := h.reg.of_dvd (Nat.mul_pos h.reg.hp hn) (dvd_mul_right p _) }

theorem Stage.relay [Pin.RootsAPI] (hg : Stage z p g)
    (ht : Tangency z p g e) (hn : 0 < n) :
    Stage z (p * n) g ∧ Tangency z (p * n) g e := by
  refine ⟨⟨hg.floor.relay hn, hg.high, ?_, hg.strict⟩, ?_⟩
  · rw [repeat_period]; exact hg.healthy.repeated ht hg.floor.period hn
  · rw [Tangency, repeat_period]; exact ht.repeated hg.floor.period hn

theorem Ranked.relay [Pin.RootsAPI] [Pin.DeviceAPI] (h : Ranked z p g)
    (hz : z.Proper) (hg : Stage z p g) (hn : 0 < n) :
    Ranked z (p * n) g := by
  obtain ⟨e, d, line, slope, h⟩ := h
  have ht := (hg.relay h.tangent hn).2
  obtain ⟨d', hd', -⟩ := ht.axis_device
  refine ⟨_, _, _, _, ht, hd', h.zero, h.output.mono (fun _ ho => ho.relay), h.secant, ?_⟩
  apply right_ne_zero_of_mul (a := e.2 ⬝ᵥ d'.dir)
  rw [h.secant.deriv_repeat hg.floor hz h.zero
    (h.output.mono fun _ ho => ⟨ho.echo, ho.high⟩) h.centered hd']
  rw [← h.centered.state_eq]
  exact mul_ne_zero (by positivity) (mul_ne_zero h.centered.sign_state.ne h.ne)

variable [BeaconAPI] {r : Root}

theorem Handle.relay (h : Handle z p r) (hn : 0 < n) : Handle z (p * n) r := by
  refine ⟨h.floor.relay hn, h.edge, fun hb => ?_⟩
  rw [repeat_period]
  exact (h.pilot hb).mul h.floor.period hn

theorem Walk.relay (h : Walk z p r a) (hn : 0 < n) : Walk z (p * n) r a := by
  induction h with
  | trans _ _ ih jh => exact ih.trans jh
  | path f hf hc hy => exact .path f (fun t ht => (hf t ht).relay hn) hc hy
  | jump hl hr he hand =>
    refine .jump (hl.relay hn) (hr.relay hn) he fun hb => ?_
    rw [repeat_period]
    exact (hand hb).mul (he ▸ hr.pilot hb) hl.floor.period hn

theorem TwinReach.relay (h : TwinReach z a p) (hn : 0 < n) : TwinReach z a (p * n) := by
  intro hc
  obtain ⟨D, hD, f, hf, ht, h⟩ := h hc
  exact ⟨D, hD, f, hf, fun d t => (ht d t).relay hn, h⟩

theorem Faces.relay (h : Faces z a p g e) (hn : 0 < n) : Faces z a (p * n) g e :=
  ⟨h.twin.relay hn, h.walk.mono fun _ hw => hw.relay hn⟩

variable [Pin.RootsAPI] [EdgeTransfer]

theorem Access.relay (h : Access z a p g)
    (hz : z.Proper) (hg : Stage z p g) (ht : Tangency z p g e) (hn : 0 < n) :
    Access z a (p * n) g := by
  obtain ⟨f, hc, hf⟩ := h
  have h₀ := (hg.relay ht hn).1
  have hf₁ (i) := (hf i).1.floor.relay hn
  have he := (h₀.floor.limit hz (.of_forall hf₁)
    (hc.of_le (by exact_mod_cast z.M_le_U))).stability
  obtain ⟨N, hN⟩ := eventually_atTop.mp (he.healthy hz.pinZone h₀.healthy)
  refine ⟨_, hc.reindex (tendsto_add_atTop_nat N), fun i => ?_⟩
  have hx := hN (i + N) (Nat.le_add_left ..)
  obtain ⟨gs, u, gu, gv⟩ := hf (i + N)
  refine ⟨⟨hf₁ _, gs.high, hx, gs.strict⟩, u, ?_, gv.relay hn⟩
  rw [repeat_period] at hx
  rw [Split, repeat_period]
  exact gu.repeated gs.floor.period hn hx.crossing

end

/-! ## Detuning and access verdicts -/

theorem frequently_rises {f : ℝ → ℝ} (h : deriv f 0 ≠ 0) :
    ∃ᶠ t in 𝓝[≠] 0, f 0 < f t := by
  refine frequently_nhdsWithin_iff.mpr ?_
  have hf : ∃ᶠ t in 𝓝 0, f 0 < f t := by
    by_contra! hn
    exact h (IsLocalMax.deriv_eq_zero hn)
  exact hf.mono fun _ ht => ⟨ht, by rintro rfl; exact lt_irrefl _ ht⟩

theorem rises {f : ℝ → ℝ} (h : 0 < deriv f 0) :
    ∀ᶠ t in 𝓝[>] 0, f 0 < f t := by
  have hd := (differentiableAt_of_deriv_ne_zero h.ne').hasDerivAt.tendsto_slope_zero
  filter_upwards [eventually_mem_nhdsWithin,
    (hd.eventually (eventually_gt_nhds h)).filter_mono (nhdsGT_le_nhdsNE 0)]
    with t (ht : 0 < t) h
  simpa [mul_pos_iff_of_pos_left, ht] using h

/-- Local verdict `P` for visits from the split side. -/
def Verdict (z : Zone) (a : Root) (p : ℕ) (g : Fabric) (P : Prop) : Prop :=
  ∀ᶠ x in 𝓝 (Cyc.lift p z.U g),
    Stage z p x.val → (∃ e, Split z p x.val e) → (Visits z a p x.val ↔ P)

theorem Stage.lift (h : Stage z p g) : (Cyc.lift p z.U g).val = g :=
  Cyc.val_lift h.floor.reg.hp h.output.echo h.high

variable {P : Prop}

theorem Stage.lift_tendsto (hg : Stage z p g)
    {ι : Type} {l : Filter ι} {f : ι → Fabric}
    (hf : ∀ᶠ i in l, Stage z p (f i)) (hc : TendsCOn z.U l f g X) :
    Tendsto (fun i => Cyc.lift p z.U (f i)) l (𝓝 (Cyc.lift p z.U g)) := by
    rw [Cyc.tendsto_iff hg.floor.reg.hp, hg.lift]
    refine fun x hx => (hc x hx).congr ?_ (.of_forall fun _ => rfl)
    filter_upwards [tendsto_fst.eventually hf] with y hy
    rw [hy.lift]

theorem Verdict.near (h : Verdict z a p g P) (hg : Stage z p g)
    {ι : Type} {l : Filter ι} {f : ι → Fabric}
    (hf : ∀ᶠ i in l, Stage z p (f i)) (hc : TendsCOn z.U l f g X) :
    ∀ᶠ i in l, Verdict z a p (f i) P :=
  (hg.lift_tendsto hf hc).eventually (eventually_eventually_nhds.mpr h)

theorem Verdict.here (h : Verdict z a p g P) (hg : Stage z p g) (hs : Split z p g e) :
    Visits z a p g ↔ P := by
  have hv := Eventually.self_of_nhds h
  rw [hg.lift] at hv
  exact hv hg ⟨_, hs⟩

theorem Verdict.recovers (h : Verdict z a p g P) (hg : Stage z p g)
    (ha : Access z a p g) : P := by
  obtain ⟨f, hc, hf⟩ := ha
  obtain ⟨i, hi⟩ := (h.near hg (.of_forall fun i => (hf i).1) hc).exists
  obtain ⟨hs, e, he, hv⟩ := hf i
  exact (hi.here hs he).mp ⟨e, he, hv⟩

section
variable [Damping.TransferAPI] [Render.UpgradeAPI] [FlashAPI] [EdgeTransfer]
  [Pin.SignAPI] [Pin.DeviceAPI]
  {d : Pin.Device} {line : ℝ → Fabric} {v : Fabric}

theorem Rank.close (h : Rank z p g e d line v)
    (hz : z.Proper) (hg : Stage z p g) :
    ∀ᶠ t in 𝓝[≠] 0, Stage z p (line t) ∧ d.Signed (ge (line t)) (shift p) z.K := by
  have ho := h.output.filter_mono (nhdsWithin_le_nhds (s := {0}ᶜ))
  have hs := hg.stable hz ho h.tends
  exact (hs.stage ho).and ((hs.sign h.tangent h.centered).mono fun _ h => h.1)

theorem Rank.forward (h : Rank z p g e d line v)
    (hz : z.Proper) (hg : Stage z p g)
    (hp : 0 < deriv (fun t => d.read (ge (line t)) (shift p)) 0) :
    ∀ᶠ t in 𝓝[>] 0, Stage z p (line t) ∧
      0 < d.read (ge (line t)) (shift p) ∧
      ∃ e', d.Bridge (ge (line t)) (shift p) z.K e' := by
  filter_upwards [(h.close hz hg).filter_mono (nhdsGT_le_nhdsNE 0), rises hp]
    with t ht hr
  rw [h.zero, h.centered.read_zero] at hr
  exact ⟨ht.1, hr, ht.2.pos hr⟩

theorem Verdict.access (h : Verdict z a p g P)
    (hz : z.Proper) (hg : Stage z p g) (ha : Active z p g) :
    Access z a p g ↔ P := by
  refine ⟨h.recovers hg, fun hp => ?_⟩
  rcases ha with ⟨e, he⟩ | ⟨e, d, line, slope, hr⟩
  · have hv := (h.here hg he).mpr hp
    exact (hv.faces he).access hg he
  have hc := hr.close hz hg
  have hn := h.near hg (hc.mono fun _ h => h.1) hr.tends
  have hf : ∃ᶠ t in 𝓝[≠] 0, Stage z p (line t) ∧ Visits z a p (line t) := by
    refine ((frequently_rises hr.ne).and_eventually (hc.and hn)).mono ?_
    rintro t ⟨ht, ⟨hs, hd⟩, hv⟩
    rw [hr.zero, hr.centered.read_zero] at ht
    obtain ⟨_, hb⟩ := hd.pos ht
    exact ⟨hs, (hv.here hs hb.split).mpr hp⟩
  obtain ⟨t, ht, hv⟩ := frequently_iff_seq_forall.mp hf
  exact ⟨_, hr.tends.reindex ht, hv⟩
end

/-! ## Projecting to the vacuum locus -/

open Render

abbrev Zone.V (z : Zone) : ℕ := 101 * z.θ.M

theorem Zone.le_V (z : Zone) : z.U ≤ z.V :=
  Nat.mul_le_mul_right _ (by decide)

theorem Zone.Proper.gapV (hz : z.Proper) : z.U ≤ z.V - loss 2 := by
  have := hz.room
  unfold Zone.V Zone.U
  omega

/-- Local retraction valid at the two levels needed for access. -/
def Projects (z : Zone) (p : ℕ) (g : Fabric)
    (proj : Fabric → Fabric) (fake : Fabric × Fabric → Fabric) : Prop :=
  ∀ k ∈ Icc z.U z.V, ∀ x : C p k, x.val = g →
    ∀ᶠ y in 𝓝 x, Retracts ceiling p 2 k proj fake y.val

theorem Stage.projects [RetractAPI] (hg : Stage z p g) (hz : z.Proper) :
    ∃ proj fake, Projects z p g proj fake := by
  have hr := hg.floor.reg
  have hc : (cdGauge z.U).Compact {g} :=
    (cdGauge_valid _).compact_singleton (hr.echo.cd_mem hr.hp hg.high)
  obtain ⟨ε, hε, proj, fake, h⟩ := RetractAPI.vac hr.hα hr.hp
    (show 1 ≤ 2 by decide) (hz.room.trans z.M_le_U) z.le_V hc
    (by rintro _ rfl; exact hr) (by rintro _ rfl; exact hg.floor.damp)
  refine ⟨proj, fake, fun k hk x hx => ?_⟩
  have ht := Cyc.tendsto_gauge_iff.mp ((Cyc.lower hk.1).continuous.tendsto x)
  simp only [Cyc.val_lower, hx] at ht
  exact (ht ε hε).mono fun y hy => h k hk _ y.echo y.isCd ⟨_, rfl, hy⟩

section
variable {proj : Fabric → Fabric} {fake : Fabric × Fabric → Fabric}
  {j k : ℕ} {x : C p k}

def patch (j : ℕ) (proj : Fabric → Fabric) (x : C p k) : C p j :=
  Cyc.lift p j (proj x.val)

structure Works (j : ℕ) (proj : Fabric → Fabric) (x : C p k) : Prop where
  cd : ContDiffAt ℝ 1 (patch j proj) x
  near : ∀ᶠ y in 𝓝 x,
    (patch j proj y).val = proj y.val ∧ Vac ceiling (patch j proj y).val ∧
      (Vac ceiling y.val → (patch j proj y).val = y.val)

theorem Works.here (h : Works j proj x) (hv : Vac ceiling x.val) :
    (patch j proj x).val = x.val := h.near.self_of_nhds.2.2 hv

theorem Projects.works (h : Projects z p g proj fake) (hx : x.val = g)
    (hk : k ∈ Icc z.U z.V) (hj : j ≤ k - loss 2) :
    Works j proj x := by
  have hn := h k hk x hx
  obtain ⟨cd, he⟩ := hn.self_of_nhds.through (by decide : 1 < _) hj
  exact ⟨cd, (he.and hn).mono fun _ ⟨he, h⟩ => ⟨he, he.symm ▸ h.reg.vac,
    fun hv => he.trans (h.fixes hv)⟩⟩

theorem Projects.walk (h : Projects z p g proj fake) (hz : z.Proper)
    {x : C p z.U} (hx : x.val = g) :
    Works z.θ.M proj x := by
  apply h.works hx ⟨le_rfl, z.le_V⟩
  have := hz.room
  unfold Zone.U
  omega

theorem Projects.top (h : Projects z p g proj fake) (hz : z.Proper)
    {x : C p z.V} (hx : x.val = g) :
    Works z.U proj x :=
  h.works hx ⟨z.le_V, le_rfl⟩ hz.gapV

end

/-! ## Pivoting within the positive side -/

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {F : E → ℝ}

open AffineMap

theorem tendsto_line (x v : E) : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by
  have hc : Continuous (fun t : ℝ => x + t • v) := by fun_prop
  simpa using hc.tendsto 0

def Upward (F : E → ℝ) (x : E) : Prop :=
  ContDiffAt ℝ 1 F x ∧
    ∃ v : E, ∀ᶠ z in 𝓝 (x, v), 0 ≤ fderiv ℝ F z.1 z.2

theorem upward_const (b : ℝ) : Upward (fun _ => b) x :=
  ⟨contDiffAt_const, 0, .of_forall (by simp)⟩

theorem upward (hd : ContDiffAt ℝ 1 F x) {v : E}
    (h : fderiv ℝ F x v ≠ 0) : Upward F x := by
  obtain ⟨v, hv⟩ : ∃ v, 0 < fderiv ℝ F x v :=
    h.lt_or_gt.elim (fun h => ⟨-v, by simpa⟩) (fun h => ⟨v, h⟩)
  have ht : ContinuousAt (fun z : E × E => fderiv ℝ F z.1 z.2) (x, v) :=
    ((hd.continuousAt_fderiv one_ne_zero).comp continuousAt_fst).clm_apply continuousAt_snd
  exact ⟨hd, v, (ht.eventually (eventually_gt_nhds hv)).mono fun _ h => h.le⟩

theorem Upward.pivot (h : Upward F x) {P : E → Prop} (hs : ∀ᶠ y in 𝓝 x, P y) :
    ∃ a, ∀ᶠ y in 𝓝 x, ∀ t ∈ I, P (lineMap y a t) ∧ F y ≤ F (lineMap y a t) := by
  obtain ⟨hd, v, hv⟩ := h
  obtain ⟨u, hu, w, hw, huv⟩ := mem_nhds_prod_iff.mp hv
  obtain ⟨r, hr, hf⟩ := Metric.mem_nhds_iff.mp
    (inter_mem hs (inter_mem hu (hd.eventually (by decide))))
  have hb := Metric.ball_mem_nhds x hr
  have ht := (tendsto_line x v).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  obtain ⟨ε, hε, ha⟩ := (eventually_mem_nhdsWithin.and (ht.eventually_mem hb)).exists
  change 0 < ε at hε
  let a := x + ε • v
  have hn : Tendsto (fun y => ε⁻¹ • (a - y)) (𝓝 x) (𝓝 v) := by
    have hc : ContinuousAt (fun y => ε⁻¹ • (a - y)) x := by fun_prop
    simpa [ContinuousAt, a, hε.ne'] using hc
  refine ⟨a, ?_⟩
  filter_upwards [hb, hn.eventually_mem hw] with y hy hy'
  have hl : MapsTo (lineMap y a) I (Metric.ball x r) :=
    (convex_ball _ _).mapsTo_lineMap hy ha
  have hd' {t} (ht : t ∈ I) :
      HasDerivAt (F ∘ lineMap y a) (fderiv ℝ F (lineMap y a t) (a - y)) t := by
    have hc : ContDiffAt ℝ 1 F (lineMap y a t) := (hf (hl ht)).2.2
    exact (hc.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t hasDerivAt_lineMap
  have hm : MonotoneOn (F ∘ lineMap y a) I := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc ..)
      (fun _ ht => (hd' ht).continuousAt.continuousWithinAt)
      (fun _ ht => (hd' (interior_subset ht)).hasDerivWithinAt) ?_
    intro t ht
    have h : 0 ≤ fderiv ℝ F (lineMap y a t) (ε⁻¹ • (a - y)) :=
      @huv (_, _) ⟨(hf (hl (interior_subset ht))).2.1, hy'⟩
    simpa [mul_nonneg_iff_of_pos_left, hε] using h
  intro t ht
  refine ⟨(hf (hl ht)).1, ?_⟩
  simpa using hm (left_mem_Icc.mpr zero_le_one) ht ht.1

end

/-! ## Local verdicts -/

section
variable {proj : Fabric → Fabric} {x : C p z.U}
  {d : Pin.Device} {line : ℝ → Fabric} {v : Fabric}

def height (proj : Fabric → Fabric) (d : Pin.Device) {k : ℕ} (y : C p k) : ℝ :=
  d.read (ge (proj y.val)) (shift p)

theorem Rank.height_coeff [Pin.DeviceAPI]
    (h : Rank z p x.val e d line v) (hz : z.Proper) (hg : Stage z p x.val)
    (hw : Works z.θ.M proj x) :
    ContDiffAt ℝ 1 (height proj d) x ∧ ∃ w, fderiv ℝ (height proj d) x w ≠ 0 := by
  have hc : ContDiffAt ℝ 1 (height proj d) x := by
    have hd : ContDiffAt ℝ 1 (fun y => d.read (ge y.val) (shift p)) (patch z.θ.M proj x) := by
      have h₁ := h.centered.toArmed
      have h₂ := hg.floor.cage_sliced hz
      rw [← hw.here hg.output.vac] at h₁ h₂
      exact (h₁.cyc_cd_shot hz.two_le_M h₂).snd
    refine (hd.comp _ hw.cd).congr_of_eventuallyEq ?_
    filter_upwards [hw.near] with y hy
    rw [Function.comp_apply, hy.1, height]
  obtain ⟨ℓ, he, hv⟩ := h.secant.lift hg.floor.reg.hp
    (h.output.mono fun _ ho => ⟨ho.echo, ho.high⟩)
  have h₀ : ℓ 0 = x := Cyc.ext (he.self_of_nhds.trans h.zero)
  subst x
  have hd := (hc.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt 0 hv.hasDerivAt
  have heq : (fun t => d.read (ge (line t)) (shift p)) =ᶠ[𝓝 0] height proj d ∘ ℓ := by
    filter_upwards [he, h.output, hv.continuousAt.eventually hw.near] with t ht ho hn
    rw [← ht] at ho ⊢
    rw [Function.comp_apply, height, ← hn.1, hn.2.2 ho.vac]
  exact ⟨hc, _, (hd.congr_of_eventuallyEq heq).deriv ▸ h.ne⟩

section
variable [Damping.TransferAPI] [UpgradeAPI] [FlashAPI] [EdgeTransfer] [Pin.SignAPI]
  [Pin.DeviceAPI]

theorem Works.positive (hw : Works z.θ.M proj x)
    (hz : z.Proper) (hg : Stage z p x.val) (ha : Active z p x.val) :
    ∃ F : C p z.U → ℝ, Upward F x ∧ ∀ᶠ y in 𝓝 x, Ground z p (patch z.θ.M proj y).val ∧
      ((∃ e, Split z p (patch z.θ.M proj y).val e) ↔ 0 < F y) := by
  have ht := Cyc.tends hw.cd.continuousAt
  rw [hw.here hg.output.vac] at ht
  have hs := hg.ground.stable hz
    (hw.near.mono fun _ hy => ⟨Cyc.echo _, Cyc.isCd _, hy.2.1⟩) ht
  rcases ha with hs₀ | ⟨e, d, line, v, h⟩
  · exact ⟨_, upward_const 1,
      hs.ground.and ((hs.split hs₀).mono fun _ hy => iff_of_true hy zero_lt_one)⟩
  obtain ⟨hc, w, hw'⟩ := h.height_coeff hz hg hw
  refine ⟨_, upward hc hw', hs.ground.and ?_⟩
  filter_upwards [hs.sign h.tangent h.centered, hw.near] with y hy hn
  rw [split_iff_read_pos hy.1, hn.1, height]

open AffineMap in
theorem Works.walk (hw : Works z.θ.M proj x)
    (hz : z.Proper) (hg : Stage z p x.val) (a : Root) (hp : z.pinned = false) :
    ∀ᶠ y in 𝓝 x, Vac ceiling y.val →
      (Walk z p ⟨x.val, 0⟩ a ↔ Walk z p ⟨y.val, 0⟩ a) := by
  have ht := Cyc.tends hw.cd.continuousAt
  rw [hw.here hg.output.vac] at ht
  have hs := hg.ground.stable hz
    (hw.near.mono fun _ hy => ⟨Cyc.echo _, Cyc.isCd _, hy.2.1⟩) ht
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp
    (hs.ground.and (hw.cd.eventually (by decide)))
  have path {u v} (hu : u ∈ Metric.ball x r) (hv : v ∈ Metric.ball x r) :
      Walk z p ⟨(patch z.θ.M proj u).val, 0⟩ ⟨(patch z.θ.M proj v).val, 0⟩ := by
    have hf : MapsTo (lineMap u v) I (Metric.ball x r) :=
      (convex_ball _ _).mapsTo_lineMap hu hv
    let f : ℝ → Root := fun t => ⟨(patch z.θ.M proj (lineMap u v t)).val, 0⟩
    suffices Walk z p (f 0) (f 1) by simpa [f]
    refine .path f (fun t ht => ?_) (fun t ht => ?_) (fun _ => continuousOn_const)
    · have h := (hb (hf ht)).1
      exact ⟨h.floor, fun _ => h.strict hp, by simp [(hz.unpinned hp).2]⟩
    · exact Cyc.tends (((hb (hf ht)).2.continuousAt.comp
        lineMap_continuous.continuousAt).continuousWithinAt)
  have hx : x ∈ Metric.ball x r := Metric.mem_ball_self hr
  filter_upwards [Metric.ball_mem_nhds x hr, hw.near] with y hy hn
  intro hv
  rw [← hn.2.2 hv, ← hw.here hg.output.vac]
  exact ⟨(path hy hx).trans, (path hx hy).trans⟩

theorem Stage.walk_near [RetractAPI] (hg : Stage z p g)
    (hz : z.Proper) (a : Root) (hp : z.pinned = false)
    {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {f : ι → Fabric}
    (ho : ∀ᶠ i in l, Output z p (f i)) (hc : TendsCOn z.U l f g X) :
    ∀ᶠ i in l, Walk z p ⟨g, 0⟩ a ↔ Walk z p ⟨f i, 0⟩ a := by
  obtain ⟨_, _, proj⟩ := hg.projects hz
  have hw := proj.walk hz hg.lift
  have hs := (hg.stable hz ho hc).stage ho
  have hw' := hw.walk hz (by rw [hg.lift]; exact hg) a hp
  filter_upwards [hs, (hg.lift_tendsto hs hc).eventually hw'] with i hi hw'
  rw [hg.lift, hi.lift] at hw'
  exact hw' hi.output.vac

variable [BeaconAPI] [EdgeFacts]
open AffineMap

theorem Works.verdict (hw : Works z.θ.M proj x)
    (hz : z.Proper) (hg : Stage z p x.val) (ha : Active z p x.val) (a : Root) :
    ∃ P, Verdict z a p x.val P := by
  obtain ⟨F, hF, hs⟩ := hw.positive hz hg ha
  obtain ⟨b, hb⟩ := hF.pivot (hs.and (hw.cd.eventually (by decide)))
  refine ⟨Visits z a p (patch z.θ.M proj b).val, ?_⟩
  rw [Verdict, Cyc.lift_val]
  filter_upwards [hw.near, hs, hb] with y hn hy hb
  intro hg he
  rw [← hn.2.2 hg.output.vac] at he ⊢
  have hf := hy.2.mp he
  have hp (t) (ht : t ∈ I) : Ground z p (patch z.θ.M proj (lineMap y b t)).val ∧
      ∃ e, Split z p (patch z.θ.M proj (lineMap y b t)).val e :=
    ⟨(hb t ht).1.1.1, (hb t ht).1.1.2.mpr (hf.trans_le (hb t ht).2)⟩
  have hv := visits_path_iff hz a _ hp fun t ht =>
    ((hb t ht).1.2.continuousAt.comp lineMap_continuous.continuousAt).continuousWithinAt
  simpa using hv

theorem Stage.verdict [RetractAPI] (hg : Stage z p g)
    (hz : z.Proper) (ha : Active z p g) (a : Root) :
    ∃ P, Verdict z a p g P := by
  obtain ⟨_, _, h⟩ := hg.projects hz
  have he := hg.lift
  rw [← he] at hg ha ⊢
  exact (h.walk hz he).verdict hz hg ha a

end

/-! ## Continuous rank witnesses -/

section
variable {k : ℕ} {X₀ : C p k}

/-- Project a curve, making an actual rank witness if the read is seen. -/
theorem Works.witness (hw : Works z.U proj X₀)
    (hg : Stage z p X₀.val)
    (he : Tangency z p X₀.val e) (hd : d.Centered (ge X₀.val) (shift p) (Pin.cage z.K) e)
    {ℓ : ℝ → C p k} (h₀ : ℓ 0 = X₀) (hc : ContDiffAt ℝ 1 ℓ 0)
    (hr : deriv (fun t => d.read (ge (proj (ℓ t).val)) (shift p)) 0 ≠ 0) :
    ∃ line v, Rank z p X₀.val e d line v ∧
      ∀ᶠ t in 𝓝 0, TendsCOn z.θ.M (𝓝 t) line (line t) X := by
  subst X₀
  have ht := hw.cd.comp _ hc
  have hs := Secant.of_cyc (ht.differentiableAt one_ne_zero).hasDerivAt le_rfl
  have hn := hc.continuousAt.eventually hw.near
  refine ⟨_, _, ⟨he, hd, hw.here hg.output.vac, ?_, hs, ?_⟩, ?_⟩
  · exact hn.mono fun _ h => ⟨Cyc.echo _, Cyc.isCd _, h.2.1⟩
  · refine ne_of_eq_of_ne (EventuallyEq.deriv_eq ?_) hr
    filter_upwards [hn] with t ht
    rw [Function.comp_apply, ht.1]
  · filter_upwards [ht.eventually (by decide)] with t ht
    exact (Cyc.tends ht.continuousAt).of_le (by exact_mod_cast z.M_le_U)

end

theorem Ranked.smooth [RetractAPI] [Pin.DeviceAPI]
    (h : Ranked z p g) (hz : z.Proper) (hg : Stage z p g)
    (hc : IsCd z.V g) :
    ∃ e d line slope, Rank z p g e d line slope ∧
      ∀ᶠ t in 𝓝 0, TendsCOn z.θ.M (𝓝 t) line (line t) X := by
  obtain ⟨x, rfl⟩ : ∃ x : C p z.V, x.val = g :=
    ⟨_, Cyc.val_lift hg.floor.reg.hp hg.output.echo hc⟩
  obtain ⟨e, d, line, v, h⟩ := h
  obtain ⟨proj, fake, hp⟩ := hg.projects hz
  have hx := Cyc.val_lower x z.le_V
  have hw := hp.walk hz hx
  obtain ⟨hf, hd⟩ := (hx.symm ▸ h : Rank z p _ e d line v).height_coeff hz (hx.symm ▸ hg) hw
  obtain ⟨w, hw'⟩ := (Cyc.denseRange_lower hg.floor.reg.hp z.le_V).exists_mem_open
    (isOpen_ne_fun (fderiv ℝ (height proj d) (Cyc.lower z.le_V x)).continuous continuous_const) hd
  refine ⟨_, _, (hp.top hz (x := x) rfl).witness hg h.tangent h.centered
    (ℓ := fun t => x + t • w) (by simp) (by fun_prop) ?_⟩
  have hh := HasDerivAt.deriv ((hf.differentiableAt one_ne_zero).hasFDerivAt.hasLineDerivAt
    (Cyc.lower z.le_V w))
  simp only [height, Cyc.val_add, Cyc.val_smul, Cyc.val_lower] at hh ⊢
  exact ne_of_eq_of_ne hh hw'

end

/-!
## Rank from a genuine vacuum tangent

A linearized solution through the edge of the cap can provide a
rank witness. This follows because the local retraction to the
vacuum locus preserves such a tangent, losing some derivatives.
See `Cal.Access`.
-/

section
variable [Pin.DeviceAPI] [RetractAPI]
  {d : Pin.Device}

public theorem Stage.ranked_of_tangent (hg : Stage z p g) (hz : z.Proper)
    (ht : Tangency z p g e) (hd : d.Centered (ge g) (shift p) (Pin.cage z.K) e)
    (hh : IsCd (101 * z.θ.M) g) {v : Fabric}
    (he : Echo p v) (hvh : IsCd (101 * z.θ.M) v)
    (hv : Cap ceiling (gravLin g v))
    (hn : d.dRead (ge g) (shift p) (ge v) ≠ 0) :
    Ranked z p g := by
  have hpos := hg.floor.reg.hp
  obtain ⟨x, rfl⟩ : ∃ x : C p z.V, x.val = g := ⟨_, Cyc.val_lift hpos hg.output.echo hh⟩
  obtain ⟨v, rfl⟩ : ∃ y : C p z.V, y.val = v := ⟨_, Cyc.val_lift hpos he hvh⟩
  obtain ⟨proj, fake, hp⟩ := hg.projects hz
  have hw := hp.top hz (x := x) rfl
  let f (t : ℝ) := patch z.U proj (x + t • v)
  have lim := tendsto_line x v
  have hf : HasDerivAt f (Cyc.lower z.le_V v) 0 := by
    refine fixes_tangent (hz.two_le_U.trans z.le_V) (by decide) hz.gapV ?_
      (lim.eventually (hp _ ⟨z.le_V, le_rfl⟩ x rfl)) ?_ ?_
    · simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
    · simpa using hg.floor.reg
    · exact ⟨he, hvh, by simpa using hv⟩
  have h₀ : (f 0).val = x.val := by simpa [f] using hw.here hg.output.vac
  refine ⟨_, _, _, _, ht, hd, h₀, ?_, Secant.of_cyc hf le_rfl, ?_⟩
  · exact (lim.eventually hw.near).mono fun _ h => ⟨Cyc.echo _, Cyc.isCd _, h.2.1⟩
  · rw [← h₀] at hg hd hn
    rwa [(hd.toArmed.dRead_cyc hz.two_le_U (hg.floor.cage_sliced hz) rfl hf).deriv,
      Cyc.val_lower]

end

/-! ## Assembly -/

public theorem makeAccessAPI [Damping.TransferAPI] [UpgradeAPI] [RetractAPI] [FlashAPI]
    [EdgeTransfer] [Pin.SignAPI] [Pin.DeviceAPI] [Pin.RootsAPI] [BeaconAPI] [EdgeFacts] :
    AccessAPI where
  persists hg hz _ _ _ _ ho ht := (hg.stable hz ho ht).stage ho
  split_near hg hz _ _ _ _ ho ht := (hg.stable hz ho ht).split
  clear_near hg hz _ _ _ _ ho ht := (hg.stable hz ho ht).clear
  local_access hg hz a ha _ _ _ _ ho ht := by
    have hs := (hg.stable hz ho ht).stage ho
    obtain ⟨_, h⟩ := hg.verdict hz ha a
    filter_upwards [hs, h.near hg hs ht] with i hi hv
    exact fun ha' => (h.access hz hg ha).trans (hv.access hz hi ha').symm
  faces {_ _ _ a _} ha hz hg hs := by
    obtain ⟨_, h⟩ := hg.verdict hz hs.active a
    exact ((h.here hg hs).mpr (h.recovers hg ha)).faces hs
  axis_device _ _ _ ht := ht.axis_device
  stays_centered hg hz _ ht _ hd _ _ _ _ ho hc :=
    ((hg.stable hz ho hc).sign ht hd).mono fun _ hi _ he => he.centered hi.2 hi.1
  repeat_walk h _ := h.relay
  local_walk := Stage.walk_near
  repeat_stage {z _ _ _ _} hg hz ht hn := by
    by_cases hp : z.pinned = true
    · have h := hg.relay (ht hp) hn
      exact ⟨h.1, fun _ => h.2⟩
    refine ⟨⟨hg.floor.relay hn, hg.high, ?_, hg.strict⟩, fun h => (hp h).elim⟩
    rw [(hz.unpinned (Bool.eq_false_iff.mpr hp)).1]
    exact healthy_empty
  repeat_ranked h := h.relay
  repeat_access h := h.relay
  shot_diff hg hz _ _ h₀ hc h := h.shot_diff hg.floor hz h₀ hc
  deriv_repeat hg hz _ _ _ _ _ h₀ hc h := h.deriv_repeat hg.floor hz h₀ hc
  continuous_line := Ranked.smooth
  detune := Rank.forward

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Cal.makeAccessAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal
