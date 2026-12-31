module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.Campaign
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.GraftDock
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Head.Chord
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.Cipher

/-!
# Docking the transition waves

For annular solves using the wide G packet, we merge its oscillators
with further ones. In preparation, we show how the oscillators (even
of a long-band-only packet) form a dock. In all trimmed solves here
we retain the same part, TT on pure channels.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre

set_option autoImplicit false

@[expose] public section
noncomputable section

open Axis ZoomCalc E.Engine

variable [Zoom]

private theorem nylon_zero {α : Type} [Finite α] : Nylon (0 : Kernel α) where
  linear _ _ := (0 : MF →ₗ[KC] MF).isLinear
  lifts _ := LiftsOn.const 0
  joint _ := LiftsOn.const 0

private theorem pathed_zero {α : Type} [Finite α] : Pathed (0 : Kernel α) := by
  refine ⟨Empty, inferInstance, Empty.elim, fun k _ y _ => ?_⟩
  exact (Finset.sum_eq_zero fun i => Empty.elim i).symm

namespace Skin
variable [Request] [Design] [Forecast] {m : Menu} {s : Skin m}
variable {k : Head.Score m K} {η : K} {y z : K4 → KC}

theorem breadth_zero : s.breadth k η 0 := by
  intro x _
  rw [show s.strip k η 0 = 0 from funext fun _ => mul_zero _]
  exact Hol.const _

theorem breadth.sub (hy : s.breadth k η y) (hz : s.breadth k η z) :
    s.breadth k η (y - z) := by
  intro x hx
  rw [show s.strip k η (y - z) = s.strip k η y - s.strip k η z from
      funext fun _ => mul_sub ..]
  exact (hy x hx).sub (hz x hx)

theorem breadth.smul (hy : s.breadth k η y) (c : KC) :
    s.breadth k η (c • y) := by
  intro x hx
  rw [show s.strip k η (c • y) = c • s.strip k η y from
      funext fun _ => mul_left_comm ..]
  exact (Hol.const c).mul (hy x hx)

variable [E.Size]

theorem no_dc : 0 ∉ s.plan.range := by
  rintro (h : s.Legal 0)
  have : (0 : Head.Score m K).play := h.play
  simp [Head.Score.play_zero] at this

/-- Every eligible face is part of the site. -/
theorem Legal.site {i} (h : s.Legal i) : s.plan.face i ⊆ s.site := by
  have a := Cipher.anchor_play h.play
  intro x hx
  exact ⟨hx.1, _, h.enjoys _ a, hx.2.2 _ a⟩

/-- Scalar amplitude admission from width, opportunities and breadth. -/
theorem Issued.fine (h : s.Issued) {f : Clock (Fin (dim m)) × K4 → KC} {w}
    (hu : UniformZ w f) (hp : Clock.Periodic f)
    (hr : ∀ i, CartInt i → ∀ x, Clock.mode f i x ≠ 0 →
      s.plan.Has i ∧ x ∈ s.plan.face i)
    (hb : ∀ i, s.plan.Has i → s.breadth (score i) (whistle i) (Clock.mode f i)) :
    s.plan.Fine f where
  regular := ⟨w, hu⟩
  band := ⟨hu.lifts, hp, fun i hi he => funext fun x =>
    Classical.byContradiction fun h => he (hr i hi x h).1.2⟩
  face i hi x hx := by
    refine ⟨s.width (score i) (whistle i), fun y hy =>
      show _ = 0 from Classical.byContradiction fun e => ?_⟩
    apply hx ((h.responds i hi).face (hr i hi.1 y e).2 _)
    apply mem_disc.mpr
    simpa using (mem_disc.mp hy).neg
  soft i hi w he := by
    change w = _ at he
    subst w
    exact (h.responds i hi).soft (hb i hi)
  extra i h₁ h₂ := hb i ⟨h₁,h₂⟩

/-- Off-TT block absent, e.g. on each clock coefficient of
the seed. -/
theorem Issued.rest_zero (h : s.Issued) {i} (hi : s.plan.Has i) {y : MF}
    (hy : s.kit.buzz i y = y) {z} (hz : z ∈ (s.window i).S) :
    (s.window i).rest y z = 0 := by
  cases hp : Kit.pure (score i) (whistle i)
  · rw [←hy, Kit.buzz_zero _ _ hp, (s.window i).lin_rest.map_zero]
    rfl
  · rw [←h.rest_buzz hi hp y z hz, hy, sub_self, (s.window i).lin_Y.map_zero]
    rfl

theorem Issued.sliced (h : s.Issued) {y}
    (hy : ∀ i, s.plan.Has i → s.kit.buzz i (Clock.mode y i) = Clock.mode y i) :
    s.plan.Sliced y := by
  intro i hi w hw z hz
  change w = _ at hw
  subst w
  have hr := h.rest_zero hi (hy i hi) hz
  rw [Window.rest] at hr
  split at hr
  · rename_i hs
    rw [sub_eq_zero.mp hr]
    exact ((h.good hi).render_tt hz hs _).slice
  · rw [hr]
    exact SW.slice_zero _

def dock (s : Skin m) : Dock (Fin (dim m)) where
  plan := s.plan
  horn := s.kit.harp
  buzz t := if t = .full then 0 else s.kit.buzz

theorem dock_buzz (s : Skin m) (t) :
    s.dock.buzz t = if t = .full then 0 else s.kit.buzz := rfl

theorem Armor.safe {a} (h : s.Armor a) : s.dock.Safe where
  calibrated := h.issued.calibrated
  dc := no_dc
  extra_sub hy hz i hi hm := by
    rw [Clock.mode_sub]
    exact (hy i hi hm).sub (hz i hi hm)
  extra_smul c {y} hy i hi hm := by
    rw [Clock.mode_smul]
    exact (hy i hi hm).smul c
  extra_void y hy i hi hm := by
    rw [hy i ⟨hi,hm⟩]
    exact breadth_zero
  C := h.nylonC
  T := h.nylonT
  buzz t := by
    rw [dock_buzz]
    split
    · exact nylon_zero
    · exact h.nylonBuzz
  paths_C := h.pathC
  paths_T := h.pathT
  paths_buzz t := by
    rw [dock_buzz]
    split
    · exact pathed_zero
    · exact h.pathBuzz
  full := rfl
  local_eq t i _ x f g hfg := by
    rw [dock_buzz]
    split
    · rfl
    · simp only [Kit.buzz, Kernel.localOp, hfg]
  resolution t i hi w hw z hz := by
    change w = _ at hw
    subst w
    rw [dock_buzz]
    split
    · exact Or.inl fun y => congrFun (s.window i).lin_Y.map_zero z
    · cases hp : Kit.pure (score i) (whistle i)
      · left
        intro y
        rw [Kit.buzz_zero _ _ hp, (s.window i).lin_Y.map_zero]
        rfl
      · exact Or.inr (Or.inl fun y => h.issued.rest_buzz hi hp y z hz)

variable [ClockTheory]

theorem Issued.solid (h : s.Issued) {U} (hw : s.Wide U) (hc : s.Holds U) :
    s.dock.Solid U s.cost s.fee where
  cost := h.cost
  gain := h.fee
  entropy x _ := h.entropy_here x
  checks i hi w hw' := by
    change w = _ at hw'
    subst w
    have r := h.responds i hi
    exact ⟨r.bounds, le_rfl, r.wide hw.1, r.closed hc⟩
  tracks hy he i hi w hw' _ := by
    change w = _ at hw'
    subst w
    apply (h.responds i hi).tracks hw hc (ClockTheory.lifts_mode hy i)
    intro a b
    simp only [Clock.mode_entry]
    exact he a b i hi.1 hi.2

end Skin

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre
