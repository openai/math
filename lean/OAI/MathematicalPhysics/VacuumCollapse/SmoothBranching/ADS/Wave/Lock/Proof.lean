module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lock.Local
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeMotifGrid
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Lace
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Matching on the script

This concludes scalar matching in the reflective station proof.
We predict the common level by a constant buffer solve, then
apply freezing to compare to the actual layout.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lock

set_option autoImplicit false

public section
noncomputable section

section
open scoped KArith
open ZoomCalc Set WGeo Motif
open Vapor (light)
open Mem (Port road)
open Script (port t inset)

variable [Request] [Design] [Block] [Loom]

/-! ## Script interiors and buffer -/

section

variable [Script] {i : Site}

theorem t_range (i : Site) : t i ∈ Icc 0 1 :=
  ⟨K.smoothTransition.nonneg _, K.smoothTransition.le_one _⟩

theorem t_road (i : Site) : t i ∈ road :=
  ⟨le_trans (by norm_num) (t_range i).1, (t_range i).2.trans (by norm_num)⟩

variable [ScriptOK]

theorem buffer (h : Site.Touch (0.5 * Jj) 0 i) : port i = homePort ∧ t i = 0 := by
  apply ScriptOK.home
  have v : Site.Touch (-(-0.8 * Jj)) i 0 := h.symm.weaken (by price [])
  have m := (le_abs_self _).trans v.abs_lt_mon.le
  rw [Site.steps_zero, neg_neg, min_le_iff] at m
  exact m.imp_right (fun le => le_trans (by karith) le)

theorem pair_flip (i : Site) : port i.flip = port i ∧ t i.flip = t i := by
  by_cases hi : i = 0
  · rw [hi, Site.flip_zero]
    exact ⟨rfl, rfl⟩
  exact ScriptOK.palindrome _ _ (by rw [Site.flip_val hi, sub_add_cancel])

theorem far_of_inset (hi : i ≠ 0) : inset i ≤ i.steps 0 := by
  obtain ⟨l,-,-,r⟩ := ScriptOK.sector i hi
  rw [Site.steps_zero, inset, Script.run]
  exact min_le_min (by karith [l]) (by karith [r])

variable [GridLaw] [ArcTheory] [PlayLaw]

theorem halo {u : ℝ} (hi : i ≠ 0) (wi : mon (-0.7 * Jj) ≤ inset i)
    (lo : 0.30 * Jj ≤ u) (hi' : u ≤ 0.5 * Jj) : Halo u i port t := by
  let v := -(-0.7 * Jj)
  have uv : u ≤ v := by dsimp [v]; price [hi']
  have p : PlaysAt v i t := (playsAt_t i).weaken (by dsimp [v]; price [])
  have nv : -v = -0.7 * Jj := neg_neg _
  have d : mon (-v) ≤ i.steps 0 := by rw [nv]; exact wi.trans (far_of_inset hi)
  have g := Site.inner_of_le d
  refine ⟨lo, hi', (mon_strictAnti.antitone (neg_le_neg uv)).trans d, ?_, t_range i,
    p.weaken uv, ?_⟩
  · intro j tj
    have m := (g.high (tj.weaken uv)).abs_lt_mon.le
    rw [nv] at m
    have h := m.trans wi
    rw [inset, Script.run, le_min_iff, abs_le, abs_le] at h
    exact (ScriptOK.sector_fixed i j hi (by karith [h.1.1]) (by karith [h.2.2])).2.2.2.1
  · intro j tj
    exact (p.price_touch (by dsimp [v]; price []) g (fun _ _ => .smoothTransition _)
      (tj.weaken uv) (Site.touch_self ..) tj.symm.price).mono (by dsimp [v]; price [hi'])

end

/-! ## Comparing the primary level with the ordinary scale -/

variable [Book] [WGeo.Prime]

def matchGoal : Goal := .primary (Prime.stem.b + light * gasH primaryβ)

theorem goal_good [Through] [PrimeLaws] : matchGoal.Good := by
  change |Prime.stem.b + light * gasH primaryβ - slope| ≤ padding
  rw [gasH_eq (mon_pos _).ne', K.log_mon, map_sub]
  let c := p₀ * (Real.log 2 - (2 * Real.log 2 - 1/2))
  have v : light * (K.log 2 - const0) = K.real c := by
    rw [show K.log 2 = K.real (Real.log 2) by rw [← K.log_real, map_ofNat]]
    dsimp [c]
    rw [map_mul, map_sub]
    rfl
  have m : light * K.real Bb = K.real Vv := by
    rw [Vapor.light, ← map_mul, Bb, mul_div_cancel₀ _ (show p₀ ≠ 0 by price [])]
  have a := K.real_lt_logSize c
  have b := K.real_lt_logSize (-c)
  rw [map_neg] at b
  obtain ⟨l,r⟩ := abs_le.mp PrimeLaws.level
  rw [abs_le, slope]
  constructor
  · karith [m * K.logSize, v, b, padding_log, l, K.logSize_pos]
  · karith [m * K.logSize, v, a, padding_log, r, K.logSize_pos]

variable [Through] [PrimeLaws]

/-- Reference solve at constant home settings. -/
theorem bufferRig : Rig matchGoal id (fun _ => homePort) 0 0 where
  good := goal_good
  lr := .id
  lp := .const _
  lt := .const 0
  lh := .const 0
  ne_zero := id
  admits _ := homePort_admits
  road _ := road_zero
  bound _ := by rw [Pi.zero_apply, abs_zero]; exact padding_pos.le

theorem scriptRig [Script] [ScriptOK] : Rig matchGoal id port t 0 where
  good := goal_good
  lr := .id
  lp := ScriptOK.lifts_port
  lt := ScriptOK.lifts_t
  lh := .const 0
  ne_zero := id
  admits := ScriptOK.port_admits
  road := t_road
  bound _ := by rw [Pi.zero_apply, abs_zero]; exact padding_pos.le

/-! ## Solutions -/

variable [Vapor] [Mem.Palette]

/-- Freeze using the buffer prediction. -/
@[instance_reducible, expose] def makeIce : Ice := freezeAt (aim matchGoal (fun _ => homePort) 0 0)

/-- Solve on the script. -/
@[instance_reducible, expose] def makeFoundry [Script] : Foundry where
  D := aim matchGoal port t 0
  mass := solve matchGoal id port t 0

attribute [local instance] makeIce makeFoundry

variable [Mem.PaletteOK] [VaporLaw] [GenericTheory] [TorusTheory]

theorem makeIceLaw [ArcTheory] [ElemTheory] : IceLaw :=
  freezeAt_law bufferRig.aim_good

variable [Script] [ScriptOK]

theorem compares : Price Vapor.saving (Foundry.D - Ice.D) :=
  scriptRig.price_aim_sub bufferRig (fun _ => buffer)

variable [ArcTheory] [ElemTheory] [PlayLaw] [GridLaw]

theorem frozen {i} (hi : i ≠ 0) (wi : mon (-0.7 * Jj) ≤ inset i) :
    Price (0.03 * Jj) (Foundry.mass i - Ice.mass (port i) (t i)) ∧
    Price (0.03 * Jj) (Vapor.gap Foundry.mass 0 i - Ice.mass (port i) (t i)) := by
  have := makeIceLaw
  have b := IceLaw.bound (ScriptOK.port_admits i) (t_road i)
  obtain ⟨h, g⟩ := scriptRig.frozen .zero (halo hi wi (by price []) le_rfl)
    (b.trans (by karith [light_pos])) (by
      rw [← IceLaw.balance (ScriptOK.port_admits i) (t_road i)]
      exact compares)
  exact ⟨(h i (Site.touch_self ..)).mono (by price []), g.mono (by price [])⟩

theorem makeFoundryLaw : FoundryLaw where
  zero := scriptRig.zero
  bound _ := scriptRig.ordinary
  lifts := scriptRig.holds.lifts
  palindrome := scriptRig.palindrome pair_flip
  price_D := scriptRig.price_aim
  balance _ hi := (scriptRig.balance hi rfl).trans (add_zero _)
  primary := add_zero _
  freeze _ hi wi := (frozen hi wi).1
  gap _ hi wi := (frozen hi wi).2
  plays _ hi wi := scriptRig.plays .zero (halo hi wi (by price []) le_rfl) (Plays.const 0)
  solve h p := by
    obtain ⟨_, _, l, a, d, z, g, s⟩ := scriptRig.respond h p
    exact ⟨_, _, l, a, d, z, fun i hi wi => g _ i (halo hi wi le_rfl (by price [])), s⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Wave.Lock.makeIce SmoothBranching.ADS.Wave.Lock.makeIceLaw
  SmoothBranching.ADS.Wave.Lock.makeFoundry SmoothBranching.ADS.Wave.Lock.makeFoundryLaw

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lock
