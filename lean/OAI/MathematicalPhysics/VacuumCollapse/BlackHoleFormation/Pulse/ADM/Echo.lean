module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.ADM.Expansion
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.KP.Zoom
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.PhysicalDefs

/-!
# AP input for a metric expansion

`Echo` is like `Expansion`, with connection in place of metric. It lives
on the spin bundle; to descend its metric correction we will use a partition
of unity. Thus the echo itself does not need a spin-equivariance proof.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.ADM

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix

open Set Filter Kerr SmoothBranching.Ultra
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
  SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
sb_fix_matrix

open AP AP.KP.Rad

def center : Set Pt :=
  {p | p.w ∈ Ioo 0 2 ∧ p.v * p.w ∈ Ioo 0.997 1.003 ∧ ‖p.u‖ ∈ Ioo ((1 : ℝ) / 2) 2}

structure Echo where
  conn : Charge → Pt → Conn
  ext {c d} : (∀ q, q ≠ 0 → c q = d q) → EqOn (conn c) (conn d) center
  sch {c : Charge} {m : ℝ} : c.Sch m → ∀ p ∈ center,
    conn c p = (KP.model m 0 p).conn - mink
  smooth {c : ℝ × ℝ → Charge} (hc : Charge.Joint c)
    (w : ℝ × ℝ) (p) : p ∈ center →
      ContDiffAt ℝ ∞ (Function.uncurry (conn ∘ c)) (w, p)

def Echo.Hears (E : Echo) (k : ℕ) (c : Charge) (u : Pt → State) : Prop :=
  ∀ (r : Hy ℝ), Near atTop r → ∀ p₀ ∈ center, ∀ p : Hy Pt, Near (𝓝 p₀) p →
    JetAt .base k (r ^ (-1.875 : ℝ)) (fun y =>
      ((u (y.zoom r)).zoom r).conn - mink - r⁻¹ • E.conn c y) p

class EchoAPI : Prop where
  transfer (E : Echo) : ∃ F : Expansion,
    ∀ (k : ℕ) (c : Charge), c.Smooth → ∀ (u : Pt → State),
      IsEquiv u → E.Hears k c u → F.Fits k c (cg 1 u)

lemma center_ok {p} (hp : p ∈ center) : p.u ≠ 0 ∧ p.w < 2 :=
  ⟨norm_pos_iff.mp (lt_trans (by norm_num) hp.2.2.1), hp.1.2⟩

lemma Echo.cd (E : Echo) {c : Charge} (hc : c.Smooth) {p} (hp : p ∈ center) :
    ContDiffAt ℝ ∞ (E.conn c) p :=
  (E.smooth hc.const 0 p hp).comp p
    (contDiffAt_const.prodMk contDiffAt_id)

lemma inv_mul_inv_bound {r : Hy ℝ} (hr : Near atTop r) :
    r⁻¹ * r⁻¹ ≲ r ^ (-1.875 : ℝ) := by
  apply Bound.of_le (.of_forall (mul_self_nonneg _))
  filter_upwards [hr.ev (eventually_ge_atTop 1)] with _ h
  rw [← Real.rpow_neg_one, ← Real.rpow_add (one_pos.trans_le h)]
  exact Real.rpow_le_rpow_of_exponent_le h (by norm_num)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.ADM
