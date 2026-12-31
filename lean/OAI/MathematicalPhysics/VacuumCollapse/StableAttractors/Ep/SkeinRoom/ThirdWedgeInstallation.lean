module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdStationBounds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SkeinRoom.ThirdWedgeSetup
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeInversion
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondReadyAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundrySpecs -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.ShortAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailUpgrade -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeReadPatch -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeRimsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.HCones -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Displacement -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SixthChannelsStation

-- internal

/-!
# Installation for slow inversion

ESlow uses drum 100 at the installed station. This combines Foundry
with the extra rim, giving a classical Deck (including actual extension
regularity at punctured boundary), and also Clear at subpower precision.
This last application of H3 uses Nominal hypotheses for station itself,
available in spite of the varying drum: the Snap bound on the entire
cylinder costs only an arbitrary function of station.

Here and other implementation files, namespace `SkeinRoom`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SkeinRoom

set_option autoImplicit false

noncomputable section

open scoped Dominance Epoch

open Wedge Cyl ER Aug Gauge Set Topology Filter Function
open scoped Accelerate

-- begin internal

epoch_bundle Crate where
  rims_here := rims
  access := nearby_readPatch
  stock := station_bounds
  fir := stationFIR
  extra := rims_extra
  ladder_here := ladder
  ready_here := ready
  good := rates_good
  station_ok := station_good
  period := station_period
  rate := station_rates
  cvg := station_cvg
  mail := station_mail
  flat := flatStation_good

attribute [local instance] Crate.ready_here Crate.ladder_here

namespace Crate
open scoped EvRW
variable [Epoch] [Crate]

/-- The rim width can beat an arbitrary station-dependent threshold
while itself only costing subpower. -/
theorem width_all {P : Station cfg → ℝ → Prop}
    (h : ∀ s : Station cfg, s.Good → ∃ a, ∀ b ≥ a, P s b) :
    Ev (P station rimWidth) := by
  choose! a ha using h
  evt [station_ok, le_slow 1 (fun v ↦ ⌈a (stationAt (v 0))⌉₊), rims_here.widthSlow 1] with hs hw he
  exact ha station hs rimWidth ((Nat.le_ceil _).trans ((Nat.cast_le.mpr hw).trans he))

/-- The profile support fits, even on this varying drum. -/
theorem capture : Ev (∀ x ∈ tsupport station.profile,
    ‖x‖ ≤ rimWidth ∧ 1 ≤ rimWidth * ‖X.tail x‖ ∧
      -0.05 * rimWidth * rho rates (X.tail x) ≤ x 0) := by
  apply width_all (P := fun s w ↦ ∀ x ∈ tsupport s.profile,
    ‖x‖ ≤ w ∧ 1 ≤ w * ‖X.tail x‖ ∧ -0.05 * w * rho rates (X.tail x) ≤ x 0)
  intro s hs
  let F (x : X 3) :=
    max ‖x‖ (max (1 / ‖X.tail x‖) (-20 * x 0 / rho rates (X.tail x)))
  have r x hx := good.weights.rho_pos.mpr (hs.profile.offAxis x hx)
  have t x hx := norm_pos_iff.mpr (hs.profile.offAxis x hx)
  have cf : ContinuousOn F (tsupport s.profile) := by
    have ht : ContinuousOn X.tail (tsupport s.profile) :=
      (continuous_pi fun _ ↦ continuous_apply _).continuousOn
    unfold F
    apply ContinuousOn.sup (by fun_prop)
    apply ContinuousOn.sup
    · exact ContinuousOn.div continuousOn_const ht.norm fun x h ↦ (t x h).ne'
    · exact ContinuousOn.div (by fun_prop)
        (good.weights.rho_reg.continuous.comp_continuousOn ht) fun x h ↦ (r x h).ne'
  obtain ⟨c, hc⟩ := hs.profile.compact.bddAbove_image cf
  refine ⟨c, fun b hb x hx ↦ ?_⟩
  have h : F x ≤ b := (hc ⟨_, hx, rfl⟩).trans hb
  simp only [F, max_le_iff, div_le_iff₀ (t x hx), div_le_iff₀ (r x hx)] at h
  exact ⟨h.1, h.2.1, by linarith only [h.2.2]⟩

omit [Epoch] [Crate] in
theorem level100 : 100 ∈ levels := by norm_num [levels]

theorem deck_ok : Ev (station.Deck (drum 100)) := by
  obtain ⟨C, hC⟩ := extra
  evt [hC, period, rate, station_ok, capture, rims_here.widthPos] with ex hp hv hs hf hw
  rcases ex with ⟨h, h₁, hp₁⟩
  have make {a b} (ha : a ∈ levels)
      (hg : WellPlayed C station.orbit.pose b (drum b))
      (hh : RimPair C a b (drum a) (drum b)) :
      station.Nest (drum b) := {
    rates := hv.symm
    sturdy := ⟨_, hg.sturdy⟩
    inward := ⟨_, inv_pos.mpr (zero_lt_one.trans_le h.one_le), hg.inward _ h.station_near⟩
    guards := hg.guards h.delta
    echo := by rw [hp]; exact h.echo b
    inside := fun x hx ↦ hh.wedge (h.drum_inside a ha x hx)
    strict := fun x hx he ↦ hh.strict ⟨h.drum_inside a ha x hx, he⟩ }
  have h0 : 99 ∈ levels := by norm_num [levels]
  refine ⟨hs, make h0 (h.drum level100) (h.drum_pair h0 level100 (by norm_num)),
    fun x hx ↦ (hf x hx).2.2, drum 101,
    ⟨⟨rfl, rfl, rfl⟩, ?_, le_refl _, hp₁.strict⟩,
    make level100 h₁ hp₁⟩
  change 0.01 * 100 * rimWidth ≤ 0.01 * 101 * rimWidth
  linarith only [hw]

theorem anchored : Ev Anchored := by
  evt [station_ok, period, rate, deck_ok] with h ht hv hd
  exact ⟨h, ht, hv, hd, hd.host⟩

/-- Verify estimates on this station family. Use width for the snap cost too,
by the high state bound on the full station before restriction. -/
theorem family : Tail.DeckProof.Family K.g flatStation station := by
  exact {
    cvg := cvg
    good := station_ok
    rates := rate
    profile := by
      obtain ⟨g, _, he, hg, -⟩ := mail 0
      change Ev (g = station.profile) at he
      evrw [← he]
      exact hg
    contained := {
      bounded x hx := by
        have he : Ev (‖x‖ ≤ rimWidth) := by evt [capture, hx] with h hx; exact (h _ hx).1
        dominance only [he, rims_here.widthMag]
      off x hx := by
        have he : Ev (1 ≤ rimWidth * ‖X.tail x‖) := by evt [capture, hx] with h hx; exact (h _ hx).2.1
        dominance only [he, rims_here.widthMag]
    }
    snap := by
      have hw : K.g.Dom rimWidth 1 := by dominance only [rims_here.widthMag]
      refine Station.snap_of_dom _ station_ok hw
        (width_all (P := fun s M ↦ ∀ t, (s.orbit.state t).Bd (high cfg) M) ?_)
      intro s hs
      obtain ⟨M, hM⟩ := hs.host.state_bound
      exact ⟨M, fun b hb t ↦ (hM t).mono hb⟩
  }

theorem nominal : Tail.Nominal K.g flatStation (drum 100) deck := by
  obtain ⟨C, hC⟩ := rims_here.point
  refine family.nominal_moving flat (deck_ok.mono fun h ↦ h.nest) ?_
    (Spool.plain_ok.good rims_here).toTidy (deck_ok.mono fun h ↦ h.fits)
  have hc := Ev.const_iff.mp (hC.mono fun h ↦ h.one_le)
  exact ⟨C⁻¹, inv_pos.mpr (zero_lt_one.trans_le hc),
    hC.mono fun h ↦ (h.drum level100).inward _ h.station_near⟩

theorem setup : Setup :=
  ⟨ready_here, stock, fir, ladder_here, good, rims_here, access, flat, cvg, anchored, nominal,
    nominal.deck_clear flat deck_ok⟩

end Crate

-- end internal

public section

variable [Epoch]

/-- Inverse loss applied to a weight. -/
@[expose] def charge (w : ℋ (ℝ → ℝ)) : ℋ (ℝ → ℝ) := fun t ↦ slowLoss * w t

theorem step_charge {w : ℋ (ℝ → ℝ)} (h : K.g.StepEnv w) :
    K.g.StepEnv (charge w) := /-impl-/ by
  exact h.const_mul (Ev.all (Real.rpow_pos_of_pos H.pos _))

variable [Setup]

/-- Extend a split field to full space in lab coordinates, preparing
to apply low solvers. Provides another size envelope for unit cost at
high order. Both `period` and `agree` use Ev-internal total functions. -/
structure Relay {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Spool) (w v : ℋ (ℝ → ℝ)) (j : ℕ) (f g : ℋ (X 4 → E)) : Prop where
  weight : K.g.StepEnv v
  enlarge (t : ℋ ℝ) : K.g.Dom (w t) (v t)
  shrink (t : ℋ ℝ) : K.g.Dom (v t * S.R ^ (10 * cfg.r)) (charge w t)
  reg (x : ℋ (X 4)) : K.g.Sym j g x 1 (v (x 0))
  agree : Ev (EqOn (g ∘ deck.phi) f deck.D)
  period : Ev (Cyl.Periodic f Δ → Cyl.Periodic g Δ)
  bounded : Ev ((∃ b, ∀ t, w t ≤ b) → ∃ r, CBd j g r)

theorem step_envelope {v : ℋ (ℝ → ℝ)} (hv : K.g.StepEnv v) :
    Tail.Envelope K.g rates.κ univ v := /-impl-/ by
  refine ⟨hv.pos.mono (fun h t _ ↦ (h t).le), fun he ↦ ?_⟩
  simpa only [Pi.one_apply, one_mul, mul_one] using
    (hv.past (he.mono fun h ↦ h.1)).mul_real ((Tail.Envelope.one _ Setup.good.pos.le _).past he)

/-- Coordinate changes with subpower cost, globally in space and time. -/
theorem chart_drifts (x : ℋ (X 4)) :
    K.g.Drift ⊤ deck.phi x 1 1 ∧ K.g.Drift ⊤ deck.psi x 1 1 := /-impl-/ by
  apply Source.chart_drift ((Setup.clear.slots (x 0)).fst.fst)
  have := Setup.stock
  obtain ⟨n, hn, h⟩ := StationBounds.pose_safe (x 0)
  exact ⟨n, fun f ↦ (hn f).of_ordinary, h⟩

/-- The scale charged here for low derivatives, plus another fixed
power for later high derivatives, fits well within the fixed loss.
Critical: this lift preserves the envelope at the *same* time, by
past-directed CK and time-preserving chart change. -/
theorem relay {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {S : Spool} {w : ℋ (ℝ → ℝ)} {f : ℋ (X 4 → E)} {k : ℕ∞} {j : ℕ} {n : ℝ}
    (hs : S.Ok) (hw : K.g.StepEnv w)
    (hf : Split K.g S.slow k n w f)
    (hj : (j : ℝ) + 1 ≤ n) (hm : j ≤ root + 15000) :
    ∃ v : ℋ (ℝ → ℝ), ∃ g : ℋ (X 4 → E), Relay S w v j f g := /-impl-/ by
  let v : ℋ (ℝ → ℝ) := fun t ↦ S.R ^ j * w t
  let g : ℋ (X 4 → E) := Tail.extend deck.D f ∘ deck.psi
  have hr : Ev (1 ≤ S.R) := hs.one_le
  have hv : K.g.StepEnv v :=
    hw.const_mul (hr.mono fun h ↦ pow_pos (zero_lt_one.trans_le h) _)
  have hd : Ev (Tail.Repairable deck.D) := Setup.nominal.tidy.wedge.1
  have reg (x : ℋ (X 4)) : K.g.Sym j g x 1 (v (x 0)) := by
    have h := hf.sym_extend (hs.good Setup.rims)
      (fun _ _ e ↦ hw.past (e.mono fun h ↦ sub_nonneg.mp h.1)) hj (deck.psi x)
    simp only [Play.psi_time] at h
    exact (spend h hr).comp ((chart_drifts x).2.lower le_top).fits_one
  refine ⟨v, g, hv, ?_, ?_, reg, ?_, ?_, ?_⟩
  · intro t
    apply Dom.of_le
    evt [hr]; unfold v
    rw [Real.norm_eq_abs, abs_mul]
    exact le_mul_of_one_le_left (abs_nonneg _) ((one_le_pow₀ hr).trans (le_abs_self _))
  · intro t
    have : Ladder := Setup.ladder
    have hn : K.g.Dom (S.R ^ (j + 10 * root)) slowLoss := by
      refine (hs.rate.pow _).trans ?_
      unfold RSolver σSolver slowLoss
      dominance only [hm]
    simpa [cfg, pow_add, charge, v, mul_right_comm] using hn.mul_right (w t)
  · evt [hd, Setup.anchored] with hd ha
    intro x hx
    simp only [comp_apply, g, ha.host.solves.charts.psi_phi]
    exact hd.eqOn _ hx
  · evt [hd, Setup.anchored] with hd ha
    rw [← show deck.L = Δ from ha.period]
    intro hp x
    simp only [g, comp_apply, ha.host.solves.charts.psi_shift_one]
    exact hd.periodic (fun y ↦ (ha.host.stage.periodic_D y).to_iff) hp _
  · evt [budget_sup (b := fun x ↦ v (x 0)) reg, hr, hw.pos] with h hr hp
    rintro ⟨b, hb⟩
    apply h
    refine ⟨S.R ^ j * b, fun x ↦ ?_⟩
    unfold v
    have h0 := pow_pos (zero_lt_one.trans_le hr) j
    rw [abs_of_pos (mul_pos h0 (hp _))]
    exact mul_le_mul_of_nonneg_left (hb _) h0.le

end

/-- Putting together Foundry, rim construction and deck upgrade. -/
public theorem Setup.usually : Usually Setup := /-impl-/
  Crate.usually.mono fun _ ↦ Crate.setup

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SkeinRoom
