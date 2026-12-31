module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Studio.ThirdWedgeUncutPress
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRootPrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PoseAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcOnFiber
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Spool
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI

/-!
# The pages of the uncut book (except the equations)

Uniform regularity, periodicity, matching to the station, high jets on
the macro region and low jets everywhere. The change from smoothing is
negligible at these resolutions. Also the analogous estimate for two
settings of the knob; here we use plotted estimates for the waves
between the two uncut drafts.

* `Picture`: frame, yielding chart estimates too.
* `Film`: host or total metric, modulo negligible differences (`Translucent`).
  We prove the estimates for raw and smooth together.
* `Seal.book` combines estimates into `UncutBook`, given the equations (Gallery).
* `Seal.shine`: an additional result on smoothing closer to the axis.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Studio

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Dominance

open ER Wedge Ribbon Function Filter Topology
open Source (ChartWay)
open scoped Accelerate FastAdditive

variable [Epoch]

/-! ## Frame and maps -/

abbrev face (z : ℝ → Source.Frame cfg) (t : ℝ) := (z t).1

/-- Frame control: periodic, ordinary bounds at low order, all standard orders at
slow speed and matching to station. -/
structure Picture (z : ℋ (ℝ → Source.Frame cfg)) : Prop where
  period : Ev (Function.Periodic z Δ)
  low (t : ℋ ℝ) : ordinary.Sym kHost z t (fun _ => 1) 1
  high (t : ℋ ℝ) : K.g.Sym ⊤ z t (fun _ => RI) 1
  close (t : ℋ ℝ) : K.g.Sym ⊤ (z - station.frame) t (fun _ => RI) (ε 0.55)

variable [Climate] [Ladder]

theorem Seal.picture {k : ℋ Knob} (h : Seal k) : Picture (uframeOn k) where
  period := h.trial.periodic.mono fun p => p.frame
  low t := (h.seat.low_slots t).fst.lower (WithTop.coe_le_coe.mpr host_wide)
  high t := (h.seat.slots t).fst
  close t := (h.seat.start.slots t).fst.mono (ε_mono (by norm_num))

namespace Picture
variable {z w : ℋ (ℝ → Source.Frame cfg)} (h : Picture z)
include h

omit [Climate] in
theorem clear : ClearAll RI (face z) :=
  ⟨fun t => ⟨Modest.ri, (h.close t).fst.mono (by unfold ε salt; dominance only)⟩⟩

omit [Climate] [Ladder] in
theorem per (σ : ChartWay) : Ev (Cyl.Periodic (σ.map (face z) - id) Δ) := by
  evt [h.period] with p
  have q : Function.Periodic (face z) Δ := fun t => congrArg Prod.fst (p t)
  intro x
  simp [shift_echo σ q]

/-- Frame and both associated charts. -/
theorem book : MapBook z (Source.chart (face z)) (Source.unchart (face z)) := by
  have c := h.clear
  have le := WithTop.coe_le_coe.mpr (host_wide.trans wide_pose)
  have speed (σ : ChartWay) (x : ℋ (X 4)) : MapSpeed (σ.map (face z)) x :=
    ⟨((c.at_ _).ground σ).lower (WithTop.coe_le_coe.mpr host_wide), (c.at_ _).drift σ⟩
  have b := ClearAll.base Modest.ri
  exact {
    near := c.nearby
    valid := c.valid
    left := c.left
    right := c.right
    periodic := h.period
    periodic_chart := h.per .fwd
    periodic_inv := h.per .back
    low := h.low
    high := h.high
    close := h.close
    speed_chart := speed .fwd
    speed_inv := speed .back
    low_chart := fun _ => ((c.at_ _).low .fwd).lower le
    low_inv := fun _ => ((c.at_ _).low .back).lower le
    high_chart := fun _ => (c.at_ _).offset .fwd
    high_inv := fun _ => (c.at_ _).offset .back
    close_chart := fun _ => (c.at_ _).change .fwd (b.at_ _) (h.close _).fst
    close_inv := fun _ => (c.at_ _).change .back (b.at_ _) (h.close _).fst
  }

theorem change (g : Picture w) (σ : ChartWay) {x : ℋ (X 4)}
    (d : Evap ⊤ (z-w) (x 0)) : Evap ⊤ (σ.map (face z) - σ.map (face w)) x :=
  Evap.of_rate (show K.Modt RI by dominance only) fun a =>
    (h.clear.at_ _).change σ (g.clear.at_ _) ((d.power a).fst.cost fun _ => Modest.ri.lo)

end Picture

namespace Seal
variable {k : ℋ Knob} (h : Seal k)
include h

/-- `gloss` applied to the frame (lift to spacetime, then slice back). -/
theorem dry_frame (t : ℋ ℝ) :
    Ev (CAt ⊤ (uframeNiceOn k) t) ∧ Evap ⊤ (uframeNiceOn k - uframeOn k) t := by
  let g : ℋ (X 4 → Source.Frame cfg) := fun y => uframeOn k (y 0)
  let L : ℝ →L[ℝ] X 4 := (X.consEquiv 3).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ _ _)
  have hi : ∀ y : ℋ (X 4), K.g.Sym ⊤ g y (fun _ => RI) 1 := by
    intro y
    exact (h.picture.high _).comp (x := y) (f := fun y => y 0) (Modest.ri.time_fits y)
  have step : Ev (CAt ⊤ (gloss g) (L t)) ∧ Evap ⊤ (gloss g - g) (L t) :=
    Evap.dry_smooth (fun y _ => ⟨_, by dominance only, hi y⟩) gloss_smooth gloss_negl
  obtain ⟨a, b⟩ := step
  constructor
  · evt [a] with a
    exact a.comp t L.contDiff.contDiffAt
  · refine Evap.of_power fun u => ?_
    have i : K.g.Drift ⊤ id t (fun _ => 1) 1 := Gauge.Drift.id
    apply ((b.power u).comp (f := fun y => L y) (x := t) (i.clm L).fits_one).congr
    evt []
    refine Eventually.of_forall fun y => ?_
    change gloss g (L y) - uframeOn k y = gloss g (L y) - uframeOn k (X.cons y (0 : X 3) 0)
    rw [X.cons_zero]

theorem picture_nice : Picture (uframeNiceOn k) where
  period := by
    evt [h.picture.period] with p
    let g : X 4 → _ := fun y => uframeOn k (y 0)
    have pg : Function.Periodic g (X.cons Δ 0) := fun y => by
      simp [g, p _]
    intro t
    change gloss g (X.cons (t + Δ) 0) = _
    simpa only [← X.cons_add, add_zero] using! gloss_periodic pg (X.cons t 0)
  low t := by
    simpa using (((h.dry_frame t).2.ord (by dominance only)).lower le_top).add (h.picture.low t)
  high t := Evap.via (h.dry_frame t).2 (h.picture.high t) Modest.ri.lo (by dominance only)
  close t := Evap.via (by simpa using (h.dry_frame t).2)
    (h.picture.close t) Modest.ri.lo (by unfold ε; dominance only)

theorem sky {x : ℋ (X 4)} (m : EuMacro k x) : Sky x :=
  (h.picture.clear.at_ _).sky m.1 m.2

theorem smooth_pose :
    Ev (COn ⊤ (uframeNiceOn k) Set.univ) ∧
    Ev (COn ⊤ (chartNiceOn k) Set.univ) ∧ Ev (COn ⊤ (chartInvNiceOn k) Set.univ) := by
  simp only [← Ev.and_iff]
  have s := Ev.forall_iff.mpr fun t => (h.dry_frame t).1
  evt [s, h.picture_nice.clear.valid] with s v
  exact ⟨fun t _ => s t, fun x _ => Source.chart_reg (s _).fst (v _),
    fun x _ => Source.unchart_reg (s _).fst (v _)⟩

end Seal

/-! ## Resolution -/

/-- Resolution of interest (with reserve over `kHost`). -/
def Resolution (x : ℋ (X 4)) (n : ℕ∞) := n ≤ kPage ∨ Sky x

omit [Climate] [Ladder] in
theorem Resolution.page (x : ℋ (X 4)) : Resolution x kPage := .inl le_rfl

omit [Climate] in
theorem host_page' : (kHost : ℕ∞) ≤ kPage :=
  WithTop.coe_le_coe.mpr ((Nat.le_add_right ..).trans host_page)

omit [Climate] in
theorem Resolution.host (x : ℋ (X 4)) : Resolution x kHost := .inl host_page'

/-- Negligible at these resolutions. -/
def Translucent (G : ℋ TenF) :=
  ∀ ⦃x : ℋ (X 4)⦄ ⦃n : ℕ∞⦄, Resolution x n → Evap n G x

omit [Climate] [Ladder] in
theorem translucent_self (G : ℋ TenF) : Translucent (G-G) := by
  intro x n _
  simp only [sub_self]
  exact Evap.zero

/-- Periodic output modulo translucent change. -/
structure Film (G base : ℋ TenF) : Prop where
  period : Ev (Cyl.Periodic G Δ)
  dry : Translucent (G-base)

/-! ### Host estimates -/

namespace Seal
open scoped EvRW
variable {k : ℋ Knob} (h : Seal k) {G U : ℋ TenF} {x : ℋ (X 4)} {n : ℕ∞}
include h

theorem host_mellow : Mellow (gHostOn k) := by
  simp only [host_eq]
  exact h.seat.mellow

theorem global_wide (x : ℋ (X 4)) :
    ordinary.Sym kWide (gHostOn k) x (fun _ => 1) 1 := by
  simp only [host_eq]
  exact h.seat.low_global x

theorem global_sky (m : Sky x) :
    K.g.Sym ⊤ (gHostOn k) x (fun _ => RI) 1 := by
  simp only [host_eq]
  exact h.seat.high_global m

theorem roll_host : Film (gHostOn k) (gHostOn k) where
  period := by
    simp only [host_eq]
    exact (Ev.imp_iff.mp h.seat.per) h.trial.periodic
  dry := translucent_self _

theorem nice_host : Film (gHostNiceOn k) (gHostOn k) where
  period := h.roll_host.period.mono fun p => narrow_periodic p
  dry := by
    simp only [gHostNiceOn, host_eq]
    rintro x n (m | m)
    · exact (h.seat.glaze x).2.lower m
    · exact (h.seat.frost m).lower le_top

theorem smooth_host : Ev (COn ⊤ (gHostNiceOn k) Set.univ) := by
  simp only [gHostNiceOn, host_eq]
  exact Ev.forall_iff.mpr fun x => (h.seat.glaze x).1.mono fun a _ => a

theorem film_mellow (f : Film G (gHostOn k)) : Mellow G where
  close x := Evap.via (by simpa using f.dry (.page x))
    (h.host_mellow.close x) (by dominance only) (by unfold ε; dominance only)

/-- At `Sky`, agreement with local host in lab coordinates, modulo negligible. -/
theorem film_dry (f : Film G (gHostOn k)) (m : Sky x) :
    Evap ⊤ (G - (uDraftOn k).lab) x := by
  apply (f.dry (.inr m)).congr
  simp only [host_eq]
  evt [h.seat.global_germ m] with e
  exact EventuallyEq.rfl.sub e.symm

/-- Host bounds including station linearized prediction. -/
theorem hostBook (f : Film G (gHostOn k)) : HostBook k G where
  periodic := f.period
  regular := (h.film_mellow f).reg
  low x := ((h.film_mellow f).low x).lower host_page'
  close_tube x m := (((h.film_mellow f).tube x m).lower host_page').mono
    (ε_mono (a := 0.55) (by norm_num))
  close_tensor x := (((h.film_mellow f).wide x).lower host_page').mono
    (ε_mono (a := 0.55) (by norm_num))
  high m := Evap.via (f.dry (.inr (h.sky m))) (h.global_sky (h.sky m)) Modest.ri.lo
    (by dominance only)
  high_close {x} m := by
    have hd : K.g.Sym ⊤ ((uDraftOn k).lab - station.g .inner) x
        (fun _ => RI) (ε 0.55) := by
      evrw [← Climate.fw.lab]
      exact (h.seat.start.lab_diff (h.sky m)).mono (ε_mono (by norm_num))
    exact Evap.via (by simpa using h.film_dry f (h.sky m)) hd Modest.ri.lo (by dominance only)
  predict {_} r {_} m :=
    Evap.via (by simpa using! h.film_dry f (h.sky m))
      (h.engines.predict_lab h.seat h.knob h.solution r (h.sky m))
      Modest.ri.lo (by dominance only)

/-! ### Total metric (after adding waves) -/

omit [Climate] [Ladder] h in
theorem paid (x : ℋ (X 4)) : (uReel k).Paid 1 x :=
  fun _ _ _ j => Fin.elim0 j

/-- Wave addition, with room for smoothing. -/
theorem wave (m : n ≤ kWide ∨ Sky x) :
    K.g.Sym n (uWavesOn k) x (fun _ => H.val ^ 4) (ε 0.75) := by
  have hi := m.imp_left (·.trans (WithTop.coe_le_coe.mpr wide_rem))
  simp only [waves_eq]
  have a := (h.recorded.filled.signal h.reels hi).onFiber
  exact (a.cost (fun _ => by unfold Reel.speed; dominance only)).mono
    (by unfold Reel.gain ε; dominance only)

theorem total_bound (m : n ≤ kWide ∨ Sky x) :
    K.g.Sym n (gUOn k) x (fun _ => H.val ^ 4) 1 := by
  simp only [total_eq]
  refine Gauge.Sym.add ?_ ((h.wave m).mono (by unfold ε; dominance only))
  rcases m with m | m
  · exact ((Gauge.Sym.of_ordinary (h.global_wide x)).lower m).cost (fun _ => by dominance only)
  · exact ((h.global_sky m).lower le_top).cost (fun _ => by dominance only)

theorem roll_u : Film (gUOn k) (gUOn k) where
  period := by
    simp only [total_eq]
    evt [h.roll_host.period, h.periodic] with a b
    exact Function.Periodic.add a b.2
  dry := translucent_self _

theorem u_glaze (r : Resolution x n) :
    Ev (CAt ⊤ (gUNiceOn k) x) ∧ Evap n (gUNiceOn k - gUOn k) x :=
  dry_narrow (r := H.val ^ 4) (by dominance only) fun y hy => h.total_bound (by
    rcases r with m | m
    · exact .inl ((add_le_add_left m 1).trans (by rw [← page_wide, Nat.cast_add, Nat.cast_one]))
    · exact .inr (m.near (by unfold Fleck; dominance only [hy])))

theorem smooth_u : Ev (COn ⊤ (gUNiceOn k) Set.univ) :=
  Ev.forall_iff.mpr fun x => (h.u_glaze (.page x)).1.mono fun a _ => a

theorem nice_u : Film (gUNiceOn k) (gUOn k) where
  period := h.roll_u.period.mono fun p => narrow_periodic p
  dry _ _ m := (h.u_glaze m).2

theorem ink_total (f : Film U (gUOn k)) (r : Resolution x n) :
    K.g.Sym n U x (fun _ => H.val ^ 4) 1 :=
  Evap.via (f.dry r) (h.total_bound (r.imp_left (·.trans (WithTop.coe_le_coe.mpr page_le))))
    (by dominance only) (by dominance only)

theorem ink_noise (g : Film G (gHostOn k)) (f : Film U (gUOn k)) (r : Resolution x n) :
    K.g.Sym n (U-G) x (fun _ => H.val ^ 4) (ε 0.75) := by
  refine Evap.via ?_ (h.wave (r.imp_left (·.trans (WithTop.coe_le_coe.mpr page_le))))
    (by dominance only) (by unfold ε; dominance only)
  apply ((f.dry r).sub (g.dry r)).congr
  evt []
  rw [total_eq]
  have e : U - G - uWavesOn k = U - (gHostOn k + uWavesOn k) - (G - gHostOn k) := by abel
  exact EventuallyEq.of_eq e

theorem ink_temp (f : Film U (gUOn k)) : Tempered U where
  value x := by
    have a : K.g.Dom (U x - gHostOn k x) (ε 0.5) :=
      (h.ink_noise h.roll_host f (.page x)).val.trans (ε_mono (by norm_num))
    simpa using a.add (h.host_mellow.temp.value x)

/-- Total metric `U` and its approximation `G`. -/
theorem uBook (g : Film G (gHostOn k)) (f : Film U (gUOn k)) : UBook k G U where
  periodic := f.period
  regular := (h.ink_temp f).u_reg fun x =>
    h.ink_total f (.inl (le_page (by norm_num)))
  compact := (h.ink_temp f).compact
  low x := h.ink_total f (.host x)
  low_noise x := h.ink_noise g f (.host x)
  high m := h.ink_total f (.inr (h.sky m))

end Seal

/-! ## Stability -/

namespace Seal
variable {k l : ℋ Knob} (h : Seal k) (g : Seal l) (d : K.Negl (k-l))
include h g d

/-- To get evaporation, compare nearby settings' drafts at any prescribed precision
and show a symbol bound at that precision minus a fixed loss. Representatives
of regular parts need not work at all precisions simultaneously. -/
theorem via_couple {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ∞} {f : ℋ (E → F)} {x : ℋ E} {loss : ℝ}
    (R : ℋ ℝ) (hr : K.Modt R)
    (est : ∀ {b} {B C : ℋ TenF}, CoupleCase b l k (uDraftOn l, B) (uDraftOn k, C) →
      K.g.Sym n f x (fun _ => R) (ε (b - loss))) :
    Evap n f x := by
  refine Evap.of_rate hr (fun v => Gauge.Sym.mono ?_ (ε_asK v))
  let b := max 0.60 (-v/a + loss)
  have ds : K.Negl (l-k) := by simpa using d.neg
  have s := h.engines.stable g.knob h.knob ds g.solution h.solution b
  obtain ⟨B, C, p⟩ := passage h.ok g.solution.toAdmits h.solution.toAdmits (le_max_left ..) s
  exact (@est b B C ⟨p, g.solution.periodic, h.solution.periodic, g.knob, h.knob, ds⟩).mono
    (ε_mono (le_sub_iff_add_le.mpr (le_max_right ..)))

theorem stable_frame (t : ℋ ℝ) : Evap ⊤ (uframeOn k - uframeOn l) t :=
  h.via_couple g d RI (by dominance only) fun p => (p.slots t).fst

theorem stable_host : Translucent (gHostOn k - gHostOn l) := by
  simp only [host_eq]
  rintro x n (m | m)
  · exact h.via_couple g d 1 (by dominance only) fun p => (p.low_global x).lower m
  · exact h.via_couple g d RI (by dominance only) fun p => (p.high_global m).lower le_top

/-- Stability of the waves from a linking plot. -/
theorem stable_wave : Translucent (uWavesOn k - uWavesOn l) := by
  intro x n r
  simp only [waves_eq]
  refine h.via_couple g d (loss := 4) Reel.speed (by unfold Reel.speed; dominance only) fun p => ?_
  obtain ⟨m, hl⟩ := h.linked p
  have hy : (kPage : ℕ∞) + 1 ≤ kRem := by exact_mod_cast page_wide.le.trans wide_rem
  have hc := r.imp_left fun hn => (add_le_add_left hn 1).trans hy
  exact hl.diff_signal h.workshop h.reels g.recorded.filled h.recorded.filled hc

theorem stable_u : Translucent (gUOn k - gUOn l) := by
  simp only [total_eq, add_sub_add_comm]
  intro x n m
  exact (h.stable_host g d m).add (h.stable_wave g d m)

end Seal

/-! ## Closer to the axis

The bounds above, at `Sky`, work even with tiny power displacements of
the pose. Here is a statement for all non-negligible separations from the
axis *in the actual chart*; smoothability to any order, though not with
the uniform speed from the macro region. This is useful e.g. to verify
the matching of two smoothing procedures.
-/

/-- Wedge-100 interior. -/
abbrev Bay (k : ℋ Knob) (x : ℋ (X 4)) :=
  Ev (chartInvOn k x ∈ interior (drum 100).wedge)

namespace Seal
variable {k : ℋ Knob} (h : Seal k) {x y : ℋ (X 4)}
include h

theorem back_fit (x : ℋ (X 4)) {s : ℋ ℝ} (b : K.g.Dom RI s) :
    K.g.Fits ⊤ (chartInvOn k) x (fun _ => s) (fun _ => s) :=
  (h.picture.clear.at_ _).larger_fits .back b

theorem germ (m : Bay k x) : Ev (gHostOn k =ᶠ[𝓝 x] (uDraftOn k).lab) := by
  simp only [host_eq]
  exact h.seat.bay_germ m

/-- In wedge 95 with visible distance (non-negligible), there is room to move
into `Bay` with distance still visible. -/
theorem bay_margin (m : EuInside k x) (n : ¬ K.Negl ‖(drum 95).rel (chartInvOn k x)‖)
    (d : K.Negl (y-x)) : Bay k y ∧ ¬ K.Negl ‖(drum 100).rel (chartInvOn k y)‖ := by
  let p : ℋ (X 4) := chartInvOn k x
  let q : ℋ (X 4) := chartInvOn k y
  change ¬ K.Negl ‖(drum 95).rel p‖ at n
  have b : ordinary.Dom (q-p) ‖y-x‖ := by
    have c := Climate.rim.unchart_dist_dom h.picture.clear.nearby y x
    simp only [dist_eq_norm] at c
    exact c.of_norm
  have e := slide95 (x := p) (y := q) m (fun j => by dominance only [n, b, d])
  exact ⟨e.1, show ¬ K.Negl ‖(drum 100).rel q‖ by dominance only [n, e.2]⟩

/-- In the active region visible distance gives visible `ρ`. -/
theorem rho_live {x : ℋ (X 4)} (a : Ev (x ∈ spool.slow.active))
    (n : ¬ K.Negl ‖spool.slow.rel x‖) : ¬ K.Negl (spool.slow.ρ x) := by
  let d : ℋ ℝ := spool.slow.ρ x
  have v : K.g.Dom (spool.slow.v x) d := (h.ok.good Climate.rim).v_dom a
  have w : Weights rates := Climate.rate.weights
  have d0 : Ev (0 ≤ d) := by evt []; exact w.rho_nonneg _
  have q : Ev (‖spool.slow.rel x‖ ≤
      max ‖spool.slow.v x‖ (max (d ^ αs rates 0) (d ^ αs rates 1))) := by
    evt []
    rw [Drum.norm_rel]
    exact max_le_max le_rfl ((norm_le_len _).trans (w.rho_compare _).2)
  intro (t : K.Negl d)
  apply n
  dominance only [d0, q, t, v, (w 0).1, (w 1).1]

/-- Hence the punctured estimate gives some polynomial speed. -/
theorem alive_host (m : Bay k x)
    (n : ¬ K.Negl ‖(drum 100).rel (chartInvOn k x)‖) :
    ∃ r : ℋ ℝ, K.Modt r ∧ K.g.Sym ⊤ (gHostOn k) x (fun _ => r) 1 := by
  let p : ℋ (X 4) := chartInvOn k x
  have pm : Ev (p ∈ spool.slow.wedge) := m.mono fun a => interior_subset a
  have hm : 0 ≤ Source.m rates := le_trans (by positivity) rem_depth
  have g := h.ok.good Climate.rim
  obtain ⟨d, hd, d0, d1, q⟩ : ∃ d : ℋ ℝ, (¬ K.Negl d) ∧ Ev (0 < d) ∧ K.g.Dom d 1 ∧
      (Ev (p ∈ spool.slow.active) → K.g.Dom d (spool.slow.ρ p)) := by
    by_cases a : Ev (p ∈ spool.slow.active)
    · have b := h.rho_live a n
      have c := g.rho_le (a.mono fun u => u.1)
      have d0 : Ev (0 ≤ spool.slow.ρ p) := by evt []; exact Climate.rate.weights.rho_nonneg _
      exact ⟨_, b, by dominance only [b, d0], by dominance only [c, d0], fun _ => by dominance only⟩
    · exact ⟨1, by dominance only, by dominance only, by dominance only, fun t => (a t).elim⟩
  have t : K.g.Sym ⊤ (uDraftOn k).host p (fun _ => RI/d) 1 :=
    (h.seat.host p).sym_punct g pm d0 d1 q hm
  refine ⟨RI/d, by dominance only [hd], ?_⟩
  exact (t.comp (f := chartInvOn k) (x := x) (h.back_fit x (by dominance only [d0, d1]))).congr
    (h.germ m)

/-- Smoothing accurate off the negligible tube. -/
theorem shine (m : EuInside k x) (n : ¬ K.Negl ‖(drum 95).rel (chartInvOn k x)‖) :
    Evap ⊤ (gHostNiceOn k - gHostOn k) x := by
  refine (dry_narrow_aux ?_).2
  intro y d
  obtain ⟨pm, pn⟩ := h.bay_margin m n d
  simpa using h.alive_host pm pn

end Seal

/-! ## Collecting pages -/

/-- Both low and macro resolutions of the vacuum estimates. -/
structure Radiance (k : ℋ Knob) (U : ℋ TenF) : Prop where
  low {x : ℋ (X 4)} : EuInside k x → UVacuum U x (kHost - 5 : ℕ)
  high {x : ℋ (X 4)} : EuMacro k x → UVacuum U x ⊤

omit [Epoch] [Climate] [Ladder] in
private theorem dry_triangle {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g u v : ℋ (E → F)} {x : ℋ E} {k : ℕ∞}
    (h : Evap k (f-g) x) (h' : Evap k (g-u) x) (h'' : Evap k (v-u) x) :
    Evap k (f-v) x := by simpa using (h.trans h').sub h''

namespace Seal
variable {k : ℋ Knob} (h : Seal k)
include h

theorem couple {z w : ℋ (ℝ → Source.Frame cfg)} {G U : ℋ TenF}
    (p : Picture z) (q : Picture w) (e : ∀ t : ℋ ℝ, Evap ⊤ (z-w) t)
    (a : Translucent G) (b : Translucent U) :
    UCouple k (z-w) (ChartWay.fwd.map (face z) - ChartWay.fwd.map (face w))
      (ChartWay.back.map (face z) - ChartWay.back.map (face w)) G U :=
  ⟨e, fun _ => p.change q .fwd (e _), fun _ => p.change q .back (e _),
    fun x => a (.host x), fun x => b (.host x),
    fun m => a (.inr (h.sky m)), fun m => b (.inr (h.sky m))⟩

/-- Whole book, given approximate vacuum on both raw and nice. -/
theorem book (a : Radiance k (gUOn k)) (b : Radiance k (gUNiceOn k)) : UncutBook k where
  raw := ⟨h.picture.book, h.hostBook h.roll_host, h.uBook h.roll_host h.roll_u, a.low, a.high⟩
  nice := ⟨h.picture_nice.book, h.hostBook h.nice_host, h.uBook h.nice_host h.nice_u, b.low, b.high⟩
  smooth_uframe := h.smooth_pose.1
  smooth_chart := h.smooth_pose.2.1
  smooth_chartInv := h.smooth_pose.2.2
  smooth_gHost := h.smooth_host
  smooth_gU := h.smooth_u
  smooth := h.couple h.picture_nice h.picture (fun t => (h.dry_frame t).2)
    h.nice_host.dry h.nice_u.dry
  stable {l} hl d :=
    have g : Seal l := ⟨h.toStudioOK, hl⟩
    h.couple h.picture g.picture (h.stable_frame g d) (h.stable_host g d) (h.stable_u g d)
  stable_nice {l} hl d :=
    have g : Seal l := ⟨h.toStudioOK, hl⟩
    h.couple h.picture_nice g.picture_nice
      (fun t => dry_triangle (h.dry_frame t).2 (h.stable_frame g d t) (g.dry_frame t).2)
      (fun _ _ m => dry_triangle (h.nice_host.dry m) (h.stable_host g d m) (g.nice_host.dry m))
      (fun _ _ m => dry_triangle (h.nice_u.dry m) (h.stable_u g d m) (g.nice_u.dry m))
  host_visible := h.shine

end Seal

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Studio
