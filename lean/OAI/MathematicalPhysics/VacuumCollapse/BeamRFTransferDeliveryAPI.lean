module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RFTransferDefs

/-!
# Delivery estimates

Including an Egorov theorem for transitions. Contract `DeliveryAPI`
discharged by `deliveryAPI` using `QTAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
namespace LightFocusing.Beam
open SmoothBranching
open scoped Extensions.Matrix
open Set SmoothBranching.Micro SmoothBranching.Ultra Pack
open scoped Topology Matrix Matrix.Norms.Elementwise ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

variable {Y : Mfd 3} [Pack Y]

/-- The Jacobian determinant. -/
def moveDet (i j : Disk Y) (x : V 3) : ℝ :=
  (jmat i j x).det

class DeliveryAPI : Prop where
  deliver_maps {Y : Mfd 3} [Pack Y] {I : Type} [Fintype I]
      (i j : Disk Y) (s : ℝ) :
    Maps (vsob s) (vsob s) (deliver (I := I) i j)

  deliver_vanalyze {Y : Mfd 3} [Pack Y] {I : Type} [Fintype I]
      (i j : Disk Y) {f : V 3 → Arr I} (hc : Continuous f) (hp : TPer f) :
    deliver i j (vanalyze f) = vanalyze (f ∘ move i j)

  vsynth_deliver {Y : Mfd 3} [Pack Y] {I : Type} [Fintype I]
      (i j : Disk Y) {x : FSeq 3 I} (hx : Fits (vsob 2) x) :
    vsynth (deliver i j x) = vsynth x ∘ move i j

  deliver_inv {Y : Mfd 3} [Pack Y] {I : Type} [Fintype I]
      (i j : Disk Y) {x : FSeq 3 I} {s : ℝ} (hx : Fits (vsob s) x) :
    deliver i j (deliver j i x) = x

  deliver_self {Y : Mfd 3} [Pack Y] {I : Type} [Fintype I]
      (i : Disk Y) :
    deliver (I := I) i i = .id

  adj_deliver {Y : Mfd 3} [Pack Y] {I : Type} [Fintype I]
      (i j : Disk Y) {x : FSeq 3 I} {s : ℝ} (hx : Fits (vsob s) x) :
    adj (deliver i j) x = byField (moveDet j i) (deliver j i x)

  deliver_real {Y : Mfd 3} [Pack Y] {I : Type} [Fintype I]
      (i j : Disk Y) (x : FSeq 3 I) :
    vflipConj (deliver i j x) = deliver i j (vflipConj x)

  pzone_deliver {Y : Mfd 3} [Pack Y] {I J : Type} [Fintype I] [Fintype J]
      {b : Budget} {m : ℝ} {s : Hy (Set (PS 3))} {A : Hy (FOp 3 I J)}
      (ha : PZone b m s A) (i j : Disk Y) :
    PZone b m (jumpP i j ⁻¹' s) (deliver i j ∘ₗ A ∘ₗ deliver j i)

  leading_deliver {Y : Mfd 3} [Pack Y] {I J : Type} [Fintype I] [Fintype J]
      {b : Budget} {m : ℝ} {A : Hy (FOp 3 I J)} {a : Hy (MSym 3 I J)}
      (ha : Leading b m A a) (i j : Disk Y) :
    Leading b m (deliver i j ∘ₗ A ∘ₗ deliver j i) (a ∘ jumpP i j)

export DeliveryAPI (deliver_maps deliver_vanalyze vsynth_deliver deliver_inv
  deliver_self adj_deliver deliver_real)

variable {I J : Type} {b : Budget} {m : ℝ}

lemma ord_const_iff {n : ℕ} {A : FOp n I J} :
    OrdOp b m A ↔ ∀ s, Maps (vsob (s + m)) (vsob s) A := by
  constructor
  · intro h s
    obtain ⟨C, _, hc⟩ := h s
    obtain ⟨i, hi⟩ := hc.exists_point
    exact ⟨_, hi⟩
  · intro h s
    obtain ⟨c, hc⟩ := h s
    exact ⟨c, .const _, .of_forall hc⟩

lemma ord_const_zero_iff {n : ℕ} {A : FOp n I J} :
    OrdOp b 0 A ↔ ∀ s, Maps (vsob s) (vsob s) A := by
  simp only [ord_const_iff, add_zero]

variable [Fintype I] [Fintype J]
variable [DeliveryAPI]

lemma deliver_ord (i j : Disk Y) :
    OrdOp b 0 (deliver (I := I) i j) :=
  ord_const_zero_iff.mpr (deliver_maps i j)

lemma PZone.delivered {s : Hy (Set (PS 3))} {A : Hy (FOp 3 I J)}
    (ha : PZone b m s A) (i j : Disk Y) :
    PZone b m (jumpP i j ⁻¹' s) (deliver i j ∘ₗ A ∘ₗ deliver j i) :=
  DeliveryAPI.pzone_deliver ha i j

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.Leading.delivered {A : Hy (FOp 3 I J)} {a : Hy (MSym 3 I J)}
    (ha : Leading b m A a) (i j : Disk Y) :
    Leading b m (deliver i j ∘ₗ A ∘ₗ deliver j i) (a ∘ jumpP i j) :=
  DeliveryAPI.leading_deliver ha i j

end LightFocusing.Beam

end
end

end OAI.MathematicalPhysics.VacuumCollapse
