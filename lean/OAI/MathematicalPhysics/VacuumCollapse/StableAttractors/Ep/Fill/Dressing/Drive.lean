module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Dressing.Deck
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdFillEquipment
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.XPair.XExportDefs
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdFillInstallDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.XPair.Connect
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Test.SolverTheorems
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPull
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.SolverFrame
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPullEq
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneSmooth
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinLocality
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Installation of the exterior solutions

Identification with the tapes of the final trial, and transfer of
the degree of exactness of equations and readings.

* `install_x`: X regions carry the final ribbon data;
  input to `Fill.installed`. In particular the region playback
  is `song` in our notation and `host` is the finished host.
* `Mirror`: transfer to the installed frozen operator.
  `finished_residual`, `finished_inlet`: transfer of deck estimates.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Dressing

set_option autoImplicit false
open scoped Accelerate FastAdditive

open scoped Dominance
open ER Ribbon Cyl Set Filter Topology

variable [Epoch]

section
variable [Cur]

lemma pad_link : macroX = deck.pad := XPair.pad_eq
lemma emission : gX = emit pilot := XPair.actual_eq
lemma actual_link (s : Side) : s.region.actual = emit pilot s := by
  cases s <;> exact congrFun emission _
lemma host_link (s : Side) : s.region.host = mellow pilot s := XPair.host_eq s

lemma visible_x (s : Side) : s.region.visible = s.region.chamber := by cases s <;> rfl
lemma loom_x (s : Side) : s.region.loom = wall.loom pilot := by cases s <;> rfl
lemma seen_x (s : Side) : s.region.seen = seen pilot s := by cases s <;> rfl

lemma played_x (s : Side) :
    s.region.played = song pilot .inner := by
  rw [song, hear_inner]
  cases s <;> rfl

lemma playback_x (s : Side) :
    s.region.playback = song pilot s := by
  unfold Region.playback
  rw [played_x]
  cases s with
  | inner => rfl
  | outer =>
    funext y
    by_cases m : maps .outer y
    · rw [song, song, hear_outer _ _ m]
      exact ite_eq_left m
    · rw [song, song, hearTen, listen, ite_eq_right m]
      rw [(inFrame_linear _).map_zero]
      exact ite_eq_right m

omit [Epoch] [Cur] in
lemma bring_x (s : Side) (g : TenF) (y : X 4) (m : maps s y) :
    s.region.bring g y = pullTen (toMaster s) g y := by
  cases s
  · exact congrFun (pullTen_id g).symm y
  · exact ite_eq_left m

end

lemma chamber_docked {y : ℋ (X 4)} {s : Side} (h : Ev (y ∈ s.region.chamber)) :
    Docked y s := by
  cases s
  · exact docked (h.mono fun h => h.1) (h.mono fun h => h.2)
  · exact ⟨h, by intro k; cases k⟩

section
variable [Underway]

lemma reed_x (s : Side) : s.region.reed = wall.reed pilot := by
  cases s <;> simp only [Region.reed, Screen.reed, pilot_slope] <;> rfl

lemma test_x (s : Side) (i : ℋ Kit.Lens) : s.region.test i = wall.test pilot i := by
  rw [Region.test, reed_x]
  cases s <;> rfl

lemma rig_x (s : Side) (i : ℋ Kit.Lens) (hi : Ev i.Ok) : Rig s.region i := by
  have r := pilot_ok.rig hi
  have p := pilot_ok.prod hi
  constructor
  · cases s <;> intro h <;> cases h
  all_goals simp only [test_x, reed_x]
  · cases s <;> exact fun _ => r.outer
  · cases s <;> exact r.loaded
  · cases s <;> exact p
  · cases s <;> exact r.incoming
  · cases s <;> exact r.graph
  · cases s <;> exact r.graph.strong p.test p.geometry r.incoming
  · cases s <;> exact r.dispersed

lemma missed (s : Side) :
    Ev (∀ x ∈ tube 1, x ∉ seen pilot s →
      (pilot.g + payload pilot) s x = pilot.g s x) := by
  refine Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => Ev.imp_iff.mpr fun ho => ?_
  evt [pilot_ok.off_song hx ho] with h
  rw [Pi.add_apply, Pi.add_apply, payload, h.self_of_nhds,
    Pi.zero_apply, smul_zero, add_zero]

omit [Underway] in
lemma crossed [Cur] {s : Side} {y : X 4} (m : rad y ∈ Ioo 0 1.5)
    (h : cross s y ∈ seen pilot s.other) : y ∈ seen pilot s := by
  cases s
  · refine ⟨trivial, ?_⟩
    have e : toMaster (Side.inner.other) (cross .inner y) = toMaster .inner y :=
      cross_cross (s := .inner) m
    rw [← e]
    exact h.2
  · exact ⟨m, h.2⟩

variable [Ladder]

/-- If the stencil is clear of the pockets, finishing the emission
and host gives literally the same result (the cocycle copies are clear
too; the support statement uses this). -/
lemma off_x (s : Side) :
    Ev (∀ x ∈ tube 1, Disjoint (Metric.closedBall x glossRad) s.region.seen →
      s.region.actual x = s.region.host x) := by
  have small : Cv glossRad 0 := (glossRad_negl (-1)).cv_of_neg (by norm_num)
  evt [pilot_ok.packaged.there pilot_ok, pilot_ok.cocycle, small.ev (gt_mem_nhds zero_lt_one),
    missed s, missed s.other] with p g sm h k
  rw [actual_link, host_link, seen_x]
  intro x hx d
  refine glazed_congr _ p g sm hx fun y hy => ?_
  have miss := disjoint_left.mp d hy
  refine ⟨fun cy => h y cy miss, fun o b => k _ ?_ ?_⟩
  · change rad (cross s y) ≤ 1
    rw [rad_cross (rad_on_belt b)]
    linarith only [o]
  · exact fun h => miss (crossed (rad_on_belt b) h)

abbrev brought (s : Side) : ℋ TenF :=
  s.region.bring s.region.loom.G

lemma host_jets {y : ℋ (X 4)} {s : Side}
    (hy : Ev (y ∈ s.region.chamber ∩ s.region.seen)) (n : ℕ) :
    Ev (JEq y n (pilot.g s) (brought s)) := by
  have a := chamber_docked (hy.mono fun h => h.1)
  have ho : Ev (y ∈ seen pilot s) := by
    evt [hy]
    rw [← seen_x]
    exact hy.2
  obtain ⟨l, x, v⟩ := pilot_ok.entered a.quay ho
  evt [v.maps, v.focus, v.base, v.cyl, v.aligned a, v.base_g n le_top,
    (pilot_ok.raw_seat s v.cyl).blot.uc n le_top] with m f b cy eq g₀ g
  have r : CAt n (pullTen (focusAt s l) (cabin pilot l).G) y :=
    cAt_pullTen ((focus_reg m l).lower le_top) (by rwa [f])
  refine (jets_on_cyl cy g r (eq.mono fun z h cz => (h cz).1)).trans (.of_eq r ?_)
  filter_upwards [maps_nhds m] with z mz
  rw [brought, bring_x _ _ _ mz, loom_x]
  exact (recenter s z l _ _ b mz).1

lemma bring_null (s : Side) :
    (View.of H (s.region.chamber ∩ s.region.seen)).Null
      (s.region.host - brought s) := by
  intro n c y hy
  change Ev (y ∈ s.region.chamber ∩ s.region.seen) at hy
  have cy := (chamber_docked (hy.mono fun h => h.1)).cyl
  have j : Ev (JEq y n (mellow pilot s - pilot.g s) (s.region.host - brought s)) := by
    evt [host_jets hy n, (pilot_ok.finish_seat s cy).blot.uc n le_top] with j m
    rw [host_link]
    exact (JEq.refl m).sub j
  have b := pilot_full.change s n c y cy
  exact ⟨UCAt.of_ev (j.mono fun h => h.right), fun v hv m =>
    (b.bound v hv m).congr (j.mono fun h => h.jets v hv)⟩

lemma read_null (s : Side) :
    (View.of H s.region.chamber).Null
      (s.region.actual - s.region.host - s.region.playback) := by
  apply null_from_blot
  intro y hy c
  have h := chamber_docked hy
  apply ((pilot_ok.skin h 0 c).sub (mellow_blot s h.cyl 0 c)).congr
  evt []
  rw [actual_link, host_link, playback_x]
  filter_upwards with z
  simp only [Pi.sub_apply, Pi.add_apply]
  abel

theorem install_x (s : Side) : Installed s.region where
  pose := by
    evt [pilot_ok.run.pose] with h
    rwa [loom_x]
  rig := rig_x s
  sound := by cases s <;> exact pilot_ok.sound
  echo := by
    evt [pilot_ok.run.echo] with e
    intro i h j
    cases s <;> exact e j j rfl i h
  periodic := by
    evt [pilot_ok.period_song .inner] with p
    rwa [played_x]
  host := by
    cases s
    · exact bring_null .inner
    · exact bring_null .outer
  read := by
    cases s
    · exact read_null .inner
    · exact read_null .outer
  off := by
    evt [off_x s] with f
    rw [visible_x]
    intro x hx
    apply f x
    cases s
    · exact hx.1
    · exact hx
  chamber := read_null s _ _
  chamber_host := bring_null s _ _
  chamber_read := (read_null s _ _).restrict (View.of_sub (.all fun hy => hy.1))
  amplitude := by
    apply View.bd_of.mpr
    intro y hy
    have cy := (chamber_docked (hy.mono fun h => h.1)).cyl
    apply ((pilot_ok.emit_close s).bd.of_val y cy).congr
    evt [host_jets hy 0] with j
    rw [Pi.sub_apply, Pi.sub_apply, actual_link, j.value]

end

/-! ## The installed frozen operator -/

section
variable [Cur]

/-- Same values at this point. -/
structure Mirror (s : Side) (y : X 4) : Prop where
  F (g : TenF) : s.region.frozen.F g y = (stationX s).F g y
  C (g : TenF) : s.region.frozen.C g y = (stationX s).C g y
  linF (g h : TenF) : s.region.frozen.linF g h y = (stationX s).linF g h y
  cF (g : TenF) (v : VecF) : s.region.frozen.cF g v y = (stationX s).cF g v y

lemma mirror_point {s : Side} {y : X 4}
    (h : s.region.frozen.a =ᶠ[𝓝 y] (stationX s).a) : Mirror s y := by
  have d : s.region.frozen.data y = (stationX s).data y :=
    Frozen.data_congr_at h rfl rfl
  have i (g : TenF) : s.region.frozen.input g y = (stationX s).input g y :=
    Frozen.input_congr_at .rfl d
  exact
    { F := fun g => Frozen.F_eq_of_input (i g)
      C := fun g => (congrArg Inp.localC (i g) :)
      linF := fun _ _ => Frozen.linF_congr_at .rfl d .rfl
      cF := fun g _ => by unfold Frozen.cF; rw [i g] }

end

lemma mirror (c : Climate) (s : Side) {y : ℋ (X 4)} (hy : Ev (rad y < 1)) :
    Ev (∀ᶠ z in 𝓝 y, Mirror s z) := by
  evt [c.aux_x s, hy] with e hy
  have g : s.region.frozen.a =ᶠ[𝓝 y] (stationX s).a :=
    (continuous_rad.continuousAt.eventually (ge_mem_nhds hy)).mono fun _ h => e h
  exact (eventually_eventually_nhds.mpr g).mono fun _ h => mirror_point h

lemma cv_width : Cv widthX 0 := by
  apply Scale.Bd.cv_of_neg (K := H) (b := -υX)
  · unfold widthX
    dominance only
  · exact neg_neg_of_pos (Epoch.tiny_pos _)

section
variable [Underway] (c : Climate)
include c

lemma zone_mirror (s : Side) {a : ℝ} {b : ℋ ℝ} {y : ℋ (X 4)}
    (hy : Ev (y ∈ zoneX s a b)) (ha : 0.15 ≤ a) (hb : Cv b 0) :
    Ev (∀ᶠ z in 𝓝 y, Mirror s z) :=
  mirror c _ (by
    evt [hy, zone_short s ha hb] with hy h
    exact (h _ hy).trans_lt (by norm_num))

lemma finished_residual (s : Side) :
    (View.of H (zoneX s 0.8 macroX)).Low lowX (- (lowX : ℝ))
      (s.region.frozen.F (gX s)) := by
  intro y hy
  change Ev (y ∈ zoneX _ _ _) at hy
  apply (Underway.win.solves s y (by evt [hy]; rwa [← pad_link])).congr
  evt [zone_mirror c _ hy (by norm_num) c.aperture.1] with g
  rw [emission]
  exact g.mono fun _ h => h.F _

variable [Ladder]

lemma finished_inlet :
    (View.of H sector).Low depth (-2 * lowX) (gX .inner - gStar) ∧
    (View.of H sector).Low depth (-2 * lowX)
      (Region.annulus.frozen.C (gX .inner)) := by
  constructor
  · apply inlet_low.1.congr
    evt []
    rw [emission]
  · intro y hy
    apply (inlet_low.2 y hy).congr
    have m : Ev (rad y < 1) := by
      obtain ⟨_, p⟩ := passes
      change Ev (y ∈ sector) at hy
      evt [p, hy]
      exact (p.entry_inner .inner (hy.1.trans (by norm_num)) (hy.2.2.trans (by norm_num))).trans_lt
        (by norm_num)
    evt [mirror c .inner m] with g
    rw [emission]
    exact g.mono fun _ h => h.C _

omit c in
lemma clear_force {s : Side} {f : ℋ TenF}
    (h : Ev (∀ x, f x ≠ 0 → s.region.actual x = s.region.host x))
    (y : ℋ (X 4)) (hy : OnDeck y s) (hn : Ev (f y ≠ 0)) :
    H.Negl (emit pilot s y - pilot.g s y) := by
  intro b
  apply (mellow_blot s hy.cyl 0 b).kval.congr
  evt [h, hn]
  rw [Pi.sub_apply, ← host_link, ← actual_link, h y hn]

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Dressing
