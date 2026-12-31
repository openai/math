module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code.Graph
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Chart
public import Mathlib.Tactic.DeriveFintype

/-!
# Optical requests (Hc1.2)

The graph itself is `Code.Circuit`. `Hb.Design` describes the remaining
optical requirements:

* mark jet depth;
* target exponents and desired pinching of bridge dynamics;
* requested phase normals and link prescriptions;
* gate order.

Constants and auxiliary coordinate choices made *after* the request
(including clock scales and special-conformal parameters) are not in
`Design`.

Throughout use the positive phase convention of Hb1. At write gates
we use ++--, with frame adapted to red `dv` and red screen fixed.
At logic gates the optical request by itself need not mention ++--
or a linear relation; prescribing all phase jets as in Hb6.2 entails
that *any* linear relation on the normals persists through the jets.

-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

noncomputable section
section
namespace Hb

open Filter Set Matrix Code
open scoped Topology

set_option backward.isDefEq.respectTransparency.types false in
deriving instance Inhabited, DecidableEq, Fintype for End

/-! ## Gate arms -/

/-- An input terminal or a target (logic output). -/
inductive Arm
  | into (term : Terminal)
  | away (gate : Gate)
  deriving Inhabited, DecidableEq

@[simp]
def Arm.gate : Arm → Gate
  | .into t => t.gate
  | .away g => g

@[simp]
def Arm.slot : Arm → Option (Fin 4)
  | .into t => some t.slot
  | .away _ => none

@[simp]
def Arm.bridge (a : Arm) (c : Circuit) : Node := match a with
  | .into t => c.tip t
  | .away g => g.start

@[simp]
def Arm.side : Arm → End
  | .into _ => .unstable
  | .away _ => .stable

def Arm.mk (g : Gate) (i : Option (Fin 4)) : Arm := match i with
  | some j => .into ⟨g, j⟩
  | none => .away g

@[simp] theorem Arm.gate_mk (g i) : (mk g i).gate = g := by cases i <;> rfl
@[simp] theorem Arm.slot_mk (g i) : (mk g i).slot = i := by cases i <;> rfl

@[simp] theorem Arm.mk_gate_slot (a : Arm) : mk a.gate a.slot = a := by cases a <;> rfl

/-- A marked arm or link ray. -/
inductive Cord
  | arm (a : Arm)
  | link (e : Link)
  deriving Inhabited, DecidableEq

/-- A socket, viewed from the gate or link. A link has two sockets. -/
inductive Socket
  | arm (a : Arm)
  | link (e : Link) (s : End)
  deriving Inhabited, DecidableEq

@[simp]
def Socket.cord : Socket → Cord
  | .arm a => .arm a
  | .link e _ => .link e

@[simp]
def Socket.bridge (x : Socket) (c : Circuit) : Node := match x with
  | .arm a => a.bridge c
  | .link e .stable => e.dst
  | .link e .unstable => e.src

@[simp]
def Socket.side : Socket → End
  | .arm a => a.side
  | .link _ s => s

end Hb
end

section
namespace Code

open Hb

/-- Which slots are valid at a gate; `none` = target. -/
def Gate.uses (g : Gate) (i : Option (Fin 4)) : Prop := i = none → g.Emits

@[simp] lemma Gate.uses_some (g i) : Gate.uses g (some i) := by intro h; contradiction

@[simp] lemma Gate.uses_none (g : Gate) : Gate.uses g none ↔ g.Emits := by simp [uses]

namespace Circuit

variable (c : Circuit)

def writes : Finset Gate := c.gates.filter fun g => g.kind = .write

def arms : Finset Arm :=
  (c.terms.image Arm.into) ∪ (c.emitters.image Arm.away)

def cords : Finset Cord :=
  (c.arms.image Cord.arm) ∪ (c.links.image Cord.link)

def sockets : Finset Socket :=
  (c.arms.image Socket.arm) ∪ (c.links.biUnion fun e => Finset.univ.image (Socket.link e))

theorem mem_writes {g} : g ∈ c.writes ↔ g ∈ c.gates ∧ g.kind = .write :=
  Finset.mem_filter

@[simp] theorem into_mem_arms {t} : .into t ∈ c.arms ↔ t ∈ c.terms := by simp [arms]

@[simp] theorem away_mem_arms {g} : .away g ∈ c.arms ↔ g ∈ c.emitters := by simp [arms]

theorem mem_arms {a} : a ∈ c.arms ↔ a.gate ∈ c.gates ∧ a.gate.uses a.slot := by
  cases a <;> simp [mem_terms, mem_emitters]

@[simp] theorem mk_mem_arms {g i} : .mk g i ∈ c.arms ↔ g ∈ c.gates ∧ g.uses i := by
  rw [mem_arms, Arm.gate_mk, Arm.slot_mk]

@[simp] theorem arm_mem_cords {a} : .arm a ∈ c.cords ↔ a ∈ c.arms := by simp [cords]

@[simp] theorem link_mem_cords {e} : .link e ∈ c.cords ↔ e ∈ c.links := by simp [cords]

@[simp] theorem arm_mem_sockets {a} : .arm a ∈ c.sockets ↔ a ∈ c.arms := by simp [sockets]

@[simp] theorem link_mem_sockets {e s} : .link e s ∈ c.sockets ↔ e ∈ c.links := by simp [sockets]

theorem mem_sockets {x} : x ∈ c.sockets ↔ x.cord ∈ c.cords := by cases x <;> simp

theorem Valid.arm_bridge {c : Circuit} (hc : c.Valid) {a}
    (ha : a ∈ c.arms) : a.bridge c ∈ c.nodes := by
  cases a with
  | into => exact hc.tip_mem (c.into_mem_arms.mp ha)
  | away => exact hc.start_mem (c.away_mem_arms.mp ha)

theorem Valid.socket_bridge {c : Circuit} (hc : c.Valid) {x}
    (hx : x ∈ c.sockets) : x.bridge c ∈ c.nodes := by
  cases x with
  | arm => exact hc.arm_bridge (c.arm_mem_sockets.mp hx)
  | link e s =>
    obtain ⟨h, h'⟩ := c.endpoints (c.link_mem_sockets.mp hx)
    cases s
    · exact h'
    · exact h

/-- Every side is used; useful for reading the offsets in continuous families. -/
theorem Valid.exists_socket {c : Circuit} (hc : c.Valid) {n}
    (hn : n ∈ c.nodes) (s : End) : ∃ x ∈ c.sockets, x.bridge c = n ∧ x.side = s := by
  obtain ⟨w, hw, i, hi, rfl⟩ := c.mem_nodes.mp hn
  let p : Route := ⟨w, fun _ => false⟩
  have hp : p ∈ c.paths := c.mem_paths.mpr hw
  cases s with
  | stable =>
      cases i with
      | zero =>
        exact ⟨.arm (.away w.src), c.arm_mem_sockets.mpr
          (c.away_mem_arms.mpr (hc.src hw)), rfl, rfl⟩
      | succ i =>
        exact ⟨.link (c.link p i) .stable, c.link_mem_sockets.mpr (c.link_mem hp hi),
          rfl, rfl⟩
  | unstable =>
      by_cases last : i = c.len w - 1
      · subst i
        exact ⟨.arm (.into w.dst), c.arm_mem_sockets.mpr
          (c.into_mem_arms.mpr (hc.dst hw)), (hc.node_last hw).symm, rfl⟩
      · have : i + 1 < c.len w := by omega
        exact ⟨.link (c.link p i) .unstable, c.link_mem_sockets.mpr (c.link_mem hp this),
          rfl, rfl⟩

end Circuit
end Code
end

namespace Hb

open Set Matrix Code
open scoped ContDiff

/-- The optical data for a given circuit. -/
structure Design where
  /-- Depth of jet prescriptions. -/
  J : ℕ
  rate : Node → ℝ
  /-- Pinching tolerance: one-step contraction tested against
  `exp ((-rate ± gap)*period)`. -/
  gap : ℝ
  /-- Gate normals in the frame. -/
  phase : Gate → Option (Fin 4) → V 4
  /-- Ordering numbers for gate times. -/
  order : Gate → ℕ
  /-- Target link mismatch as germ in variables `(u,x₁,x₂)`. -/
  target : Link → V 3 → ℝ
  deriving Inhabited

def Design.normal (d : Design) (a : Arm) : V 4 :=
  d.phase a.gate a.slot

def sign (i : Fin 4) : ℝ := if i.val < 2 then 1 else -1

/-- Preferred red covector in all write frames, screen basis e₁,e₂. -/
def red : V 4 := ![1, 0, 0, -1]

def PastNull (k : V 4) : Prop := 0 < k 0 ∧ bil (eta 4) k k = 0

/-- Additional write requirements. The transversality conditions are
spelled out with slight redundancy for convenience. -/
structure WriteData (k : Fin 4 → V 4) : Prop where
  balance : ∑ i, sign i • k i = 0
  /-- Replacing any one by `red` gives an independent family. -/
  indep : ∀ i, LinearIndependent ℝ (Function.update k i red)
  transverse : ∀ i, bil (eta 4) (k i) red < 0

def LinkTarget (f : V 3 → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ f 0 = 0 ∧ fderiv ℝ f 0 = 0

structure Design.Good (d : Design) (c : Circuit) (Λ : ℝ) : Prop where
  valid : c.Valid
  J : 2 ≤ d.J
  rate : ∀ i ∈ c.nodes, d.rate i ∈ Icc Λ (2*Λ)
  gap : d.gap ∈ Ioo 0 (Λ / 100)
  order : InjOn d.order ↑c.gates
  null : ∀ g ∈ c.gates, ∀ i, g.uses i → PastNull (d.phase g i)
  sep : ∀ g ∈ c.gates, ∀ i j, g.uses i → g.uses j → i ≠ j →
    bil (eta 4) (d.phase g i) (d.phase g j) < 0
  write : ∀ g ∈ c.writes, WriteData (fun i => d.phase g (some i))
  target : ∀ e ∈ c.links, LinkTarget (d.target e)

end Hb

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
