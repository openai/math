module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery.Rim.ExteriorAtlas
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsRepeat
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowCap
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsLaw
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsPanelBody
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.E5.CapOnly
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEWaveAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationHigh
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SecondERegBase
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SecondEGap
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SecondAugChannelPatch
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMist
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinLocality
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD

/-!
# Equations in the enlarged chart ([V] N2)

* Localization infrastructure on a cylinder (`Contact`): sensors and actuators
  live in a specified set and its repeats. No scale channels. Off that set the
  local equation is bare (freeze coefficients with zero feedback).
* In an atlas enlarge exterior equations: they're unchanged on old cylinder
  (`F_old`); compatible with inner on enlarged overlap (`chart_F`). Indeed
  on each side of overlap, we are off all actuation and the bare equations
  correspond by the Stow pullback results.
* Thus base metric solves the enlarged equation (`g_solves`).

Stability through enlargement in Escape; gluing solutions in Seam.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery

set_option autoImplicit false

open Set Filter
open scoped Topology

open Cyl ER

variable {x : X 4}

/-! ## Localization -/

/-- Localization to W within the anchor slab. -/
structure Contact (s : Settings) (L : ℝ) (W : Set (X 4)) : Prop where
  pos : 0 < L
  window : ∀ x ∈ W, x 0 ∈ Ioo 0 (0+L)
  scale : s.scale = []
  channels : ∃ d > 0, s.Channels ⊤ W d

namespace Contact

variable {s : Settings} {L : ℝ} {W : Set (X 4)}

lemma inner {h : Horizon} (hs : s.Inner 0 L h) (hp : 0 < L) :
    Contact s L (room 0 L h) :=
  ⟨hp, fun _ hx => hx.1, hs.scale, hs.channels⟩

lemma cap {h : Horizon} (hs : s.Cap 0 L h) (hp : 0 < L) :
    Contact s L (tailRoom 0 L h) :=
  ⟨hp, fun _ hx => hx.1, hs.scale, hs.channels⟩

variable (c : Contact s L W)
include c

lemma seamed : ∃ d, s.Seamed ⊤ W d 0 L :=
  let ⟨d, _, h⟩ := c.channels
  ⟨d, c.pos, c.window, h, by simp [Settings.ScaleEnds, c.scale]⟩

/-- Localize further to a compact subset, by compact support of all sensors
and actuators. -/
lemma compact : ∃ B ⊆ W, IsCompact B ∧ Contact s L B := by
  obtain ⟨d, hd, h⟩ := c.channels
  exact ⟨_, h.patch_subset, h.patch_compact, c.pos,
    fun _ e => c.window _ (h.patch_subset e), c.scale, d, hd, h.on_patch⟩

lemma inter {d : ℝ} {Z} (g : s.Channels ⊤ Z d) : Contact s L (W ∩ Z) := by
  obtain ⟨e, he, h⟩ := c.channels
  exact ⟨c.pos, fun _ hy => c.window _ hy.1, c.scale, e, he,
    h.of_patch (subset_inter h.patch_subset g.patch_subset)⟩

/-- Agreeing as germs on the contact region suffices to identify all readings,
even with the channel that reads the constraint. -/
lemma freeze_eq {g g' : TenF}
    (he : ∀ x ∈ repeatSet L W, g =ᶠ[𝓝 x] g') :
    (s.repeated 0 L).freeze g = (s.repeated 0 L).freeze g' := by
  obtain ⟨d, h⟩ := c.seamed
  exact h.freeze_congr_global Subset.rfl he

private lemma mist (hx : x ∉ repeatSet L W) : (s.repeated 0 L).Mist x := by
  obtain ⟨_, _, h⟩ := c.channels
  apply h.mist_repeated c.scale
  intro n he
  exact hx ⟨-n, _, he, by rw [Int.cast_neg, neg_mul, tick_neg, add_neg_cancel_right]⟩

lemma data_bare (hx : x ∉ repeatSet L W) (g) :
    ((s.repeated 0 L).freeze g).data x = s.base.data x :=
  (c.mist hx).data g

lemma bare_any (hx : x ∉ repeatSet L W) (g u) :
    ((s.repeated 0 L).freeze g).F u x = s.base.F u x :=
  Frozen.F_congr_at .rfl (c.data_bare hx g)

lemma bare (hx : x ∉ repeatSet L W) (g) : (s.repeated 0 L).F g x = s.base.F g x :=
  c.bare_any hx g g

private lemma for_chart {D : Set (X 4)}
    (hn : ∀ x ∈ D, x ∉ repeatSet L W) (hr : s.RegBase ⊤ D) (hl : s.Lambda = 0)
    (hf : ∀ x ∈ D, s.f x = 0) (g : TenF) :
    ((s.repeated 0 L).freeze g).Bare s D s.ell 0 where
  reg := hr.ell.lower (by simp)
  a _ hx := (c.mist (hn _ hx)).a g
  lam _ hx := by rw [← hl]; exact (c.mist (hn _ hx)).lam g
  f _ hx := ((c.mist (hn _ hx)).f g).trans (hf _ hx)

end Contact

namespace Rim.Atlas
open scoped Source.Config

variable {c : Source.Config} {s : Station c} {r : Rim} (h : r.Atlas s)
include h

local notation "GM" => (r.metric s.toCoreModel)
local notation "OP" => (r.law s.toBackground)
local notation "IP" => (s.law Side.inner)
local notation "OLD" => (s.law Side.outer)

lemma pos : 0 < s.L := h.bg.geometry.geo.pos

lemma small (hx : x ∈ repeatSet s.L (tailRoom 0 s.L (s.H .outer))) : rad x < 0.26 := by
  obtain ⟨n, y, hy, rfl⟩ := hx
  exact lt_of_eq_of_lt (rad_echo .inner (n*s.L) y) (h.small_gap hy.2)

lemma lin_bare (g u : TenF) (hx : 0.5 ≤ rad x) :
    (OP).linF g u x = ((OP).freeze g).linF g u x := by
  have hm := (Contact.cap h.cap h.pos).mist
      (fun h' => (lt_trans (h.small h') (by norm_num)).not_ge hx)
  unfold Law.linF Frozen.linF Frozen.varF
  rw [Frozen.input_congr_at .rfl (hm.var g u)]

/-! ## Same equations on the original cylinder -/

lemma aux_reg (g : TenF) : COn ⊤ ((OP).freeze g).a (tube r.B) := by
  rw [h.cap.freeze_a]
  exact h.settingsReg.cOn_a

lemma tube_sub : tube 1 ⊆ tube r.B :=
  fun _ hx => (tube_mem.mp hx).trans h.Bgt.le

lemma input_old {g g'} (hg : COn 2 g (tube 1)) (hg' : COn 2 g' (tube 1))
    (he : EqOn g g' (tube 1)) :
    EqOn (((OP).freeze g).input g) (((OLD).freeze g').input g') (tube 1) := by
  have ha := h.cap
  have hb := h.bg.setup.cap
  have hi := h.settingsReg.mono h.tube_sub
  have ho := h.smooth .outer
  have ht := tube_thick one_pos
  rw [ha.only.freeze, hb.only.freeze]
  refine input_eqOn ht hg hg' ?_ ?_ he ?_ ?_ ?_
  · exact hi.cOn_a.lower le_top
  · exact ho.cOn_a.lower le_top
  · intro x hx
    have hell := grad4_eqOn ht (hi.ell.lower (by simp)) (ho.ell.lower (by simp)) h.ell_old hx
    unfold Settings.base
    dsimp only
    rw [hell, h.conn_old hx, h.T_old hx, h.b_old hx]
  · dsimp only
    rw [Settings.lam_zero ha.periodic.Lambda, Settings.lam_zero hb.periodic.Lambda]
    exact fun _ _ => rfl
  · obtain ⟨_, hc⟩ := (Contact.cap ha h.pos).seamed
    have e : (OP).cap g = (OLD).cap g' :=
      hc.cap.congr (he.mono (fun _ hx => (h.small hx).le.trans (by norm_num)))
    dsimp only
    rw [e]
    exact fun _ _ => rfl

/-- On radius ≤1, same nonlinear operator (even when metrics just agree
on this closed cylinder). -/
lemma F_old {g g'} (hg : COn 2 g (tube 1)) (hg' : COn 2 g' (tube 1))
    (he : EqOn g g' (tube 1)) : EqOn ((OP).F g) ((OLD).F g') (tube 1) :=
  fun _ hx => Frozen.F_eq_of_input (h.input_old hg hg' he hx)

lemma lin_old {g g'} (hg : COn 2 g (tube 1)) (hg' : COn 2 g' (tube 1))
    (he : EqOn g g' (tube 1)) (u : TenF) :
    EqOn ((OP).linF g u) ((OLD).linF g' u) (tube 1) := by
  intro x hx
  unfold Law.linF Frozen.varF
  rw [h.input_old hg hg' he hx, h.cap.only.varFreeze, h.bg.setup.cap.only.varFreeze]
  rfl

/-! ## Same equations on the enlarged overlap -/

lemma gap_in_repeat
    (hx : x ∈ repeatSet s.L (room 0 s.L (s.H .inner))) :
    gap (s.H .inner) x < 0 := by
  obtain ⟨n, y, hy, rfl⟩ := hx
  rw [(gap_periodic (h.bg.geometry.geo.horPeriodic _)).int_mul n y]
  exact hy.2.1

lemma aux_inner (g : TenF) : COn ⊤ ((IP).freeze g).a (tube 1) :=
  h.bg.setup.inner.freeze_a h.pos (h.smooth _) g

/-- On the enlarged overlap (even on any closure-of-interior subset),
equivalence of the outer and inner equations at corresponding points. -/
lemma chart_F {D : Set (X 4)} {f g : TenF}
    (hd : D ⊆ r.backSet) (ht : D ⊆ closure (interior D))
    (hf : ∀ x ∈ D, CAt 2 f (r.back x)) (hg : COn 2 g D)
    (hf' : ∀ x ∈ D, Temporal (tensor f (r.back x)))
    (hg' : ∀ x ∈ D, Temporal (tensor g x))
    (he : EqOn g (pullTen r.back f) D) (hx : x ∈ D) :
    (OP).F g x = 0 ↔ (IP).F f (r.back x) = 0 := by
  let D' := r.back '' D
  have hs : D' ⊆ r.near := by
    rintro _ ⟨y, hy, rfl⟩
    exact h.maps_back (hd hy)
  have db : D ⊆ tube r.B := fun _ hx => (hd hx).1
  have di : D' ⊆ tube 1 := fun _ hx => (hs hx).1
  have a := (Contact.cap h.cap h.pos).for_chart (fun _ hx hh =>
    (lt_trans (h.small hh) (by norm_num)).not_ge (hd hx).2)
    (h.settingsReg.mono db) h.cap.periodic.Lambda
    (fun _ hx => (h.f_near (le_trans (by norm_num) (hd hx).2)).eq_of_nhds) g
  have b := (Contact.inner h.bg.setup.inner h.pos).for_chart (fun _ hx hh =>
    lt_asymm (h.gap_in_repeat hh) (h.room _ (hs hx)))
    ((h.smooth _).mono di) h.bg.setup.inner.periodic.Lambda
    (fun _ _ => congrFun h.bg.setup.inner.f _) f
  refine (a.corresponds b ht (mapsTo_image r.back D)
    (fun _ hy => (h.reg_back _ (hd hy)).lower le_top) (fun _ hy => h.det_back (hd hy))
    (h.conn_new.mono hd) (h.T_new.mono hd) (h.b_new.mono hd) (h.ell_new.mono hd)
    ⟨hg, fun _ hy => (h.aux_reg _ _ (db hy)).lower le_top, hg'⟩
    ⟨?_, fun _ hy => (h.aux_inner _ _ (di hy)).lower le_top, ?_⟩ he).F_zero hx
  · rintro _ ⟨y, hy, rfl⟩
    exact hf y hy
  · rintro _ ⟨y, hy, rfl⟩
    exact hf' y hy

variable [c.Ready]

lemma g_solves (x : X 4) (hx : x ∈ tube r.B) : (OP).F GM x = 0 := by
  have lk : (2 : ℕ∞) ≤ Aug.mid c := by budget c []
  have hg := h.g_reg.lower lk
  have hs := h.toStationGood.mid
  rcases le_total (rad x) 1 with hx' | hx'
  · rw [h.F_old (fun _ hy => hg _ (h.tube_sub hy)) ((hs _).lower lk) h.g_old hx']
    exact h.bg.solved _ _ hx'
  · have hb : x ∈ r.backSet := ⟨hx, le_trans (by norm_num) hx'⟩
    exact (h.chart_F Subset.rfl h.thick
      (fun _ hy => (hs _).lower lk _ (h.maps_back hy).1)
      (fun _ hy => hg _ hy.1)
      (fun _ hy => by
        have hd := h.bg.geometry.geo.good.good .inner _ (h.maps_back hy).1
        exact hd.eventually_temporal.self_of_nhds)
      (fun _ hy => h.g_temporal hy.1)
      h.g_new hb).mpr (h.bg.solved _ _ (h.maps_back hb).1)

end Rim.Atlas

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery
