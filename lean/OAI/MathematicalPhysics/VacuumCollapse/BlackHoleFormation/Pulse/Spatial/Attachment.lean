module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.ADMCharge
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.StretchShift
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Chest.HandoffTarget
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Wing
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.Transport

/-!
# Norms at attachment of a spatial end
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching

open AP Set Filter AP.Scri SmoothBranching.Ultra
open scoped ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-- Past wedge AP coordinates to chest coordinates. -/
def toChest (A : ℝ) : AP.Pt → AP.Pt := AP.Pt.shift (4 * A)

/-- Fields at a fixed zoom. -/
def focus (r : ℝ) (s : Raw) (p : AP.Pt) : State :=
  (s (p.zoom r)).zoom r

def baseline (r : ℝ) (a : V 3) : Raw :=
  KP.model r⁻¹ (r⁻¹ ^ 2 • ((-3 : ℝ) • a))

/-- Close at every zoom for a pair of solutions. -/
def FocusNear (k : ℕ) (w : Wing) (A : ℝ)
    (a : Hy (V 3)) (d α : Hy ℝ) (s : Hy (Bool → Raw)) : Prop :=
  ∀ (r : Hy ℝ) (p : Hy AP.Pt), Ev (1 ≤ r) → ∀ p₀ : AP.Pt, 0 < p₀.v → Ultra.Near (nhds p₀) p →
    Ev (w.start A ≤ r * p.v) → Ev (p.v * p.w ∈ w.range) →
    Ev (0 < p.w) → Ev (‖p.u‖ ∈ Icc (1 / 2 : ℝ) 2) →
    Twin d k (α * r ^ (-(1 / 2) : ℝ))
      (fun i y => (focus r (s i) (p.lens y)).conn - (baseline r a (p.lens y)).conn) p ∧
    Twin d k ((α * r ^ (-(1 / 2) : ℝ)) * p.w ^ (-(5 / 4) : ℝ))
      (fun i y => (focus r (s i) (p.lens y)).psi - (baseline r a (p.lens y)).psi) p

structure Enter (k : ℕ) (A : ℝ) (a : V 3) (d α : ℝ) (c : Bool → Chest) : Prop where
  late (i) : (c i).Late ∞ (7 * A)
  near (i) : Chest.Near k (7 * A) (c i) (Chest.target a) α
  pair : Chest.Near k (7 * A) (c false) (c true) (α * d)

variable {A : ℝ}

/-- Same incoming prescription and same states at nonzero angles on the
corner cut give identical resumed traces. -/
theorem resumed_eq {c c' : Chest} (hs : c.S = c'.S)
    (he : ∀ q : Q, q ≠ 0 → c.u ((5 * A, 0), q) = c'.u ((5 * A, 0), q))
    (p : Sky) (hp : p.2 ≠ 0) :
    resumed A c p = resumed A c' p := by
  rw [resumed, resumed, broadcast, broadcast, hs]
  apply congrArg
  exact Trace.pay_congr 1 hp (fun _ _ _ => ⟨.rfl, .rfl⟩)
    (fun q hq => by rw [anchor, anchor, hs, he q hq])

theorem anchor_time (hA : 3 ≤ A) : 5 * A ∈ Icc (0.01 : ℝ) (7 * A) := by
  constructor <;> linarith

theorem anchor_mem (hA : 3 ≤ A) {q : Q} (hq : q ≠ 0) :
    ((5 * A, 0), q) ∈ (Chest.late (7 * A)).set :=
  ⟨anchor_time hA, show (0 : ℝ) ∈ Icc 0 0.65 from ⟨le_rfl, by norm_num⟩, hq⟩

theorem toChest_time (hA : 3 ≤ A) {v : ℝ} (hv : v ∈ Icc A (2 * A)) :
    v + 4 * A ∈ Icc (0.01 : ℝ) (7 * A) := by
  constructor <;> linarith [hv.1, hv.2]

theorem toChest_mem (hA : 3 ≤ A) {p : Pt} (hp : Wing.past.band A p) :
    toChest A p.ap ∈ (Chest.late (7 * A)).set := by
  have hv : A ≤ Real.exp p.t := hp.1.1
  have hx : p.x ∈ Icc (0 : ℝ) (7 / 5) := hp.1.2.1
  refine ⟨toChest_time hA ⟨hv, hp.2⟩, ?_, hp.1.2.2⟩
  change p.x * Real.exp (-p.t) ∈ Icc 0 0.65
  rw [Real.exp_neg, ← div_eq_mul_inv]
  exact ⟨div_nonneg hx.1 (Real.exp_pos _).le,
    (div_le_iff₀ (Real.exp_pos _)).mpr (by linarith [hx.2])⟩

theorem toChest_wall (hA : 3 ≤ A) {p : Pt} (hp : Wing.past.band A p) {b : ℝ}
    (hb : 0 ≤ b) (hx : p.x ≤ b * Real.exp (p.t / 8)) :
    (toChest A p.ap).w ≤ b := by
  change p.x * Real.exp (-p.t) ≤ b
  refine le_trans (mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le) ?_
  rw [mul_assoc, ← Real.exp_add]
  apply mul_le_of_le_one_right hb
  have : 0 ≤ p.t := Real.one_le_exp_iff.mp (((by norm_num : (1 : ℝ) ≤ 3).trans hA).trans hp.1.1)
  exact Real.exp_le_one_iff.mpr (by linarith)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial
