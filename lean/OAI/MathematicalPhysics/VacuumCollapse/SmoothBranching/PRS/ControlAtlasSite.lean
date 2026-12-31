module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.PathWayData
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Bank.Data

/-!
# Data at a WKB site

The `Site` records a roster of wave packets, already choosing their arrangement,
widths, amplitude scale and lifetime, the background and damping, and a large
carrier frequency. The actual amplitudes still depend on two knobs, for interleaved
sibling families of packets.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open Stab Cyl
open scoped ContDiff FastInstances FastInstances.Normed

/-- Station data for designing WKB packets and varying their strengths.
For each sibling we activate an initial segment of cycles. Echoes have
separate IDs and their own entries; see `EchoFields` for the rule. -/
structure Site where
  ticks : ℕ
  g : Fabric
  T : V 4 → V 4
  node : UnitID → Port.Node
  w : UnitID → ℝ
  wait : UnitID → ℕ
  height : Bool → ℕ
  K : ℝ
  amplitude : UnitID → ℝ
  width : UnitID → ℝ
  deriving Inhabited

namespace Site

variable (s : Site)

/-- Active packet. -/
def has (i : UnitID) : Prop := i.cycle < s.height i.sib

/-- Active and fundamental. -/
def home (i : UnitID) : Prop := s.has i ∧ i.Home s.ticks

/-- Log period. -/
def period : ℝ := Cyl.shift s.ticks

/-- Packet amplitude when scaling each sibling independently. -/
def power (d : Bool → ℝ) (i : UnitID) : ℝ := d i.sib * s.amplitude i

/-- Underlying geometric layout. -/
def way : Way where
  ticks := s.ticks
  g := s.g
  has := s.has
  node := s.node
  w := s.w

/-- A single sibling is active (for a vertex). -/
def Solo (b : Bool) : Prop := s.height (!b) = 0 ∧ 0 < s.height b

/-- Both siblings are active (for interpolating). -/
def split : Prop := 0 < s.height false ∧ 0 < s.height true

/-- Cutoff age. -/
def H (i : UnitID) : ℝ := Cyl.shift (s.wait i)

/-- Packet entries are echoed. -/
structure EchoFields : Prop where
  node (i : UnitID) : s.has i → ∀ z : ℤ,
    s.node (i.shift (z * s.ticks)) = Port.Node.shift (Cyl.shift (z * s.ticks)) (s.node i)
  w (i : UnitID) : s.has i → ∀ z : ℤ, s.w (i.shift (z * s.ticks)) = s.w i
  wait (i : UnitID) : s.has i → ∀ z : ℤ, s.wait (i.shift (z * s.ticks)) = s.wait i
  width (i : UnitID) : s.has i → ∀ z : ℤ, s.width (i.shift (z * s.ticks)) = s.width i
  amplitude (i : UnitID) : s.has i → ∀ z : ℤ, s.amplitude (i.shift (z * s.ticks)) = s.amplitude i

/-- Echo and regularity requirements. -/
structure Regular : Prop extends s.EchoFields where
  ticks : 2 ≤ s.ticks
  echo_g : Echo s.ticks s.g
  echo_T : Echo s.ticks s.T
  cd_g : IsCd ∞ s.g
  cd_T : IsCd ∞ s.T

theorem Regular.one_le_period {s : Site} (h : s.Regular) : 1 ≤ s.period := calc
  _ = 2 * (1 - 2⁻¹ : ℝ) := by norm_num
  _ ≤ (s.ticks : ℤ) * Real.log 2 :=
    mul_le_mul (by exact_mod_cast h.ticks)
      (Real.one_sub_inv_le_log_of_pos (by norm_num)) (by norm_num) (by positivity)

def mint : Control.Bank.Mint := ⟨s.g, s.T⟩

/-! ## Finite fundamental roster -/

def roster : Finset UnitID :=
  (UnitID.roster (max (s.height false) (s.height true)) s.ticks).filter
    (fun i => i.cycle < s.height i.sib)

def fund (side : Bool) : Finset UnitID := s.roster.filter (fun i => side = i.origin)

variable {s} {i : UnitID} {side b : Bool}

theorem mem_roster : i ∈ s.roster ↔ s.home i := by
  rw [roster, Finset.mem_filter, UnitID.mem_roster]
  refine ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨?_, h.2⟩, h.1⟩⟩
  refine Nat.le_trans (Nat.le_of_lt h.1) ?_
  cases i.sib
  · exact le_max_left ..
  · exact le_max_right ..

theorem mem_fund : i ∈ s.fund side ↔ s.has i ∧ i.Home s.ticks ∧ side = i.origin := by
  rw [fund, Finset.mem_filter, mem_roster, home, and_assoc]

theorem Solo.sib (h : s.Solo b) (hi : s.has i) : i.sib = b := by
  have hb : i.sib = b ∨ i.sib = (!b) := by cases i.sib <;> cases b <;> decide
  refine hb.resolve_right fun he => ?_
  rw [has, he, h.1] at hi
  exact Nat.not_lt_zero _ hi

theorem Solo.not_split (h : s.Solo b) : ¬ s.split := by
  intro hs
  have he : 0 < s.height (!b) := by
    cases b
    · exact hs.2
    · exact hs.1
  exact he.ne' h.1

end Site

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS
