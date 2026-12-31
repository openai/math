module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Err.FarErr
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.FarCost
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.Caps

/-!
# Far budget: monotonicities
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Err

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching.Ultra SmoothBranching.CEFE
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {d : Drum}

open Kerr.Far

variable {e : Err d} {N : ℕ} {ε : Hy ℝ} {θ : Bool} {t : d.Time}

@[simp] theorem spin_zero : (0 : Err d).spin = 0 :=
  Jet.ext fun _ => map_zero Spin.ofTwoL

@[simp] theorem basic_zero : (0 : Err d).basic = 0 :=
  Jet.ext fun _ => map_zero Kerr.forgetP

@[simp] theorem deep_zero : (0 : Err d).deep = 0 :=
  Jet.ext fun z => map_zero (Kerr.Far.deep (ang z))

@[simp] theorem rest_zero : (0 : Err d).rest = 0 := by
  rw [rest, spin_zero]
  exact Jet.ext fun z => map_zero (weylShape.Q (ang z))

namespace Far

theorem zero : (0 : Err d).Far N ε θ t where
  w _ := FarCost.zero
  rest _ := by rw [rest_zero]; exact FarCost.zero
  a _ := FarCost.zero
  deep _ := by rw [deep_zero]; exact FarCost.zero
  peak _ _ _ := by rw [basic_zero]; exact Jet.Cap.zero

theorem monoScale (h : e.Far N ε θ t) {δ : Hy ℝ} (hεδ : ε ≲ δ) :
    e.Far N δ θ t where
  w l := (h.w l).monoScale hεδ
  rest l := (h.rest l).monoScale hεδ
  a l := (h.a l).monoScale hεδ
  deep l := (h.deep l).monoScale hεδ
  peak z ht hx := (h.peak z ht hx).trans hεδ

theorem weaken (h : e.Far N ε θ t) : e.Far N ε false t where
  w l := (h.w l).weaken
  rest l := (h.rest l).weaken
  a l := (h.a l).weaken
  deep l := (h.deep l).weaken
  peak z ht hx := (h.peak z ht hx).bound

theorem restrict (h : e.Far N ε θ t) {r : d.Time} (hr : r ≤ t) : e.Far N ε θ r where
  w l := (h.w l).restrict hr
  rest l := (h.rest l).restrict hr
  a l := (h.a l).restrict hr
  deep l := (h.deep l).restrict hr
  peak z hz := h.peak z ((hz.and (Drum.Time.le_iff.mp hr)).mono fun a => a.1.trans a.2)

theorem monoOrder (h : e.Far N ε θ t) {M : ℕ} (hM : M ≤ N) : e.Far M ε θ t where
  w l := (h.w l).monoOrder (Nat.sub_le_sub_right hM _)
  rest l := (h.rest l).monoOrder (Nat.sub_le_sub_right hM _)
  a l := (h.a l).monoOrder (Nat.sub_le_sub_right hM _)
  deep l := (h.deep l).monoOrder (Nat.sub_le_sub_right hM _)
  peak z ht hx := (h.peak z ht hx).mono (Nat.sub_le_sub_right hM _)

end Far
end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Err
