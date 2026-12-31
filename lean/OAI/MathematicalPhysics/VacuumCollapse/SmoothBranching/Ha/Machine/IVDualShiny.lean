module

public import OAI.MathematicalPhysics.VacuumCollapse.IVDualMachine
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeBox
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Machine

open scoped Stabilization.Names

open_stabilization_methods

open Stabilization

/-!
# Dual machine regularity

Classical regularity of the coefficients up to order k. Used also for
cube and persistence estimates. The transpose operation costs two
orders of coefficient regularity and does not disturb the schedule.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching Stabilization.Branching.Ha Stabilization.Branching.Ha.Machine

open Set SmoothBranching.Ultra Stabilization.Branching.Ultra SmoothBranching.Ground Stabilization.Branching.Ground
open scoped Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

variable {I : Type} [Fintype I]

/-- Bounded box of coefficients near fixed reference. -/
structure ShinyBox (m : Machine I) (P : ℝ) (k : ℕ) (B : Hy Box)
    (v : HC (Machine I)) : Prop where
  vertex (s : Hy (Finset ℕ)) : Ev (s ⊆ B.axes) → m.ShinyNear P k (vertex s v)
  lc : v.lc ≲g[(Iso k univ).box B] 1
  sensor (i : ℕ) : i < m.delay.count → v.delay.sensor i ≲g[(Iso k univ).box B] 1
  sender (i : ℕ) : i < m.delay.count → v.delay.sender i ≲g[(Iso k univ).box B] 1

variable {m : Machine I} {P : ℝ} {k j : ℕ}

lemma Shiny.of_le (h : m.Shiny P k) (le : j ≤ k) : m.Shiny P j where
  one := h.one
  layout := h.layout
  period := h.period
  lc := ⟨h.lc.cd.of_le (by exact_mod_cast le), h.lc.per⟩
  sensor i hi := ⟨(h.sensor i hi).cd.of_le (by exact_mod_cast le), (h.sensor i hi).per⟩
  sender i hi := ⟨(h.sender i hi).cd.of_le (by exact_mod_cast le), (h.sender i hi).per⟩

lemma ShinyNear.of_le {v} (h : m.ShinyNear P k v) (le : j ≤ k) :
    m.ShinyNear P j v where
  base := h.base.of_le le
  moving := h.moving.mono fun hv => hv.of_le le
  count := h.count
  span := h.span
  lc := h.lc.map (.of_forall fun _ a => Iso_of_le a le)
  sensor i hi := (h.sensor i hi).map (.of_forall fun _ a => Iso_of_le a le)
  sender i hi := (h.sender i hi).map (.of_forall fun _ a => Iso_of_le a le)

lemma ShinyBox.of_le {B v} (h : m.ShinyBox P k B v) (le : j ≤ k) :
    m.ShinyBox P j B v where
  vertex s hs := (h.vertex s hs).of_le le
  lc := h.lc.map (.of_forall fun _ a f hf => Iso_of_le (a f hf) le)
  sensor i hi := (h.sensor i hi).map (.of_forall fun _ a f hf => Iso_of_le (a f hf) le)
  sender i hi := (h.sender i hi).map (.of_forall fun _ a f hf => Iso_of_le (a f hf) le)

lemma Shiny.near_self (h : m.Shiny P k) : m.ShinyNear P k m where
  base := h
  moving := .of_forall h
  count := .of_forall rfl
  span := .of_forall rfl
  lc := Iso_valid.evValid.zero.congr (.of_forall (sub_self _).symm)
  sensor _ _ := Iso_valid.evValid.zero.congr (.of_forall (sub_self _).symm)
  sender _ _ := Iso_valid.evValid.zero.congr (.of_forall (sub_self _).symm)

class DualAPI : Prop where
  shiny {I : Type} [Fintype I] [DecidableEq I] {m : Machine I} {P : ℝ} {k j : ℕ}
      (h : m.Shiny P k) (le : j+2 ≤ k) :
    m.dual.Shiny P j
  near {I : Type} [Fintype I] [DecidableEq I] {m : Machine I} {P : ℝ} {k j : ℕ}
      {v : Hy (Machine I)} (h : m.ShinyNear P k v) (le : j+2 ≤ k) :
    m.dual.ShinyNear P j v.dual
  box {I : Type} [Fintype I] [DecidableEq I] {m : Machine I} {P : ℝ} {k j : ℕ}
      {B : Hy Box} {v : HC (Machine I)} (h : m.ShinyBox P k B v) (le : j+2 ≤ k) :
    m.dual.ShinyBox P j B v.dual
  dual_fit {I : Type} [Fintype I] [DecidableEq I] {m : Machine I} {P : ℝ} {k : ℕ}
      {c d : Shop}
      (h : m.Shiny P k) (hk : 2 ≤ k) (hf : m.Fit c) (hd : d.Good) (hbt : c.BackToBack d)
      (hs : ∀ i, i < m.delay.count → ∀ t x, x ∉ c.out → m.delay.sensor i t x = 0) :
    m.dual.Fit d

namespace Shiny

export DualAPI (dual_fit)
end Shiny

variable [DualAPI] [DecidableEq I]

lemma Shiny.dual (h : m.Shiny P k) (le : j+2 ≤ k) : m.dual.Shiny P j :=
  DualAPI.shiny h le

lemma ShinyNear.dual {v} (h : m.ShinyNear P k v) (le : j+2 ≤ k) :
    m.dual.ShinyNear P j v.dual :=
  DualAPI.near h le

lemma ShinyBox.dual {B v} (h : m.ShinyBox P k B v) (le : j+2 ≤ k) :
    m.dual.ShinyBox P j B v.dual :=
  DualAPI.box h le

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Machine
