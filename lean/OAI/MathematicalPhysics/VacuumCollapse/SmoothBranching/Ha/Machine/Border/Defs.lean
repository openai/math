module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabWorkshopFloor
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Machine

open Stabilization

/-!
# Bordering a periodic machine

Finite-dimensional control knobs (columns radiated **into** the forcing) and
observations. These are used in Lyapunov-Schmidt problems on a scale-periodic chamber,
with the observation specifying the parameter along an approximate kernel and the
control knobs absorbing the obstructions. The border itself need not be constructed
canonically from modes. This is convenient e.g. for keeping it fixed during deformation
and for duality. Verification of trivial kernel at a reference problem will be enough.

This file: definitions and selector linear across all regularities. Solution and kernel
conditions use `Sol` (thus for example solutions are canonically extended).
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix
open Stabilization.Branching Stabilization.Branching.Ha Stabilization.Branching.Ha.Machine

open SmoothBranching.Ground Stabilization.Branching.Ground Set Ultra

open scoped Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

/-- Observations and controls. -/
structure Border (I : Type) (d : ℕ) where
  read : Ground (I → ℝ) →ₗ[ℝ] V d
  emit : V d →ₗ[ℝ] Ground (I → ℝ)

namespace Border

variable {I : Type} [Fintype I] {d : ℕ}

structure Solution (B : Border I d) (l : Machine I) (c : Shop) (P s : ℝ)
    (f : Ground (I → ℝ)) (x : V d) (u : Ground (I → ℝ)) (b : V d) : Prop where
  periodic : Function.Periodic u P
  sol : l.Sol c s univ (f + B.emit b) u
  read : B.read u = x

def NoKernel (B : Border I d) (l : Machine I) (c : Shop) (P s : ℝ) : Prop :=
  ∀ ⦃u b⦄, B.Solution l c P s 0 0 u b → u = 0 ∧ b = 0

/-- Quality of the border. Readings here are assumed bounded even on fields not
necessarily solving the equation. No quantitative bound is specified. -/
structure Regular (B : Border I d) (c : Shop) (P s : ℝ) : Prop where
  periodic (b : V d) : Function.Periodic (B.emit b) P
  force (b : V d) : (c.force s univ).mem (B.emit b)
  cost : ∃ C : ℝ, ∀ ⦃u A⦄, Wave 20 univ u A → ‖B.read u‖ ≤ C * A

irreducible_def solve (B : Border I d) (l : Machine I) (c : Shop) (P : ℝ) :
    Module.End ℝ (Ground (I → ℝ) × V d) :=
  chooseLin fun data z => ∃ s, B.NoKernel l c P s ∧
    B.Solution l c P s data.1 data.2 z.1 z.2

/-- The bordered solver works at level s with constant C. -/
structure Works (B : Border I d) (l : Machine I) (c : Shop) (P s C : ℝ) : Prop where
  nonneg : 0 ≤ C
  noKernel : B.NoKernel l c P s
  spec {f} (hf : (c.force s univ).mem f) (hp : Function.Periodic f P) (x) :
    B.Solution l c P s f x (B.solve l c P (f,x)).1 (B.solve l c P (f,x)).2
  cost {f x u b} (h : B.Solution l c P s f x u b) {A}
      (hf : c.force s univ f A) (hx : ‖x‖ ≤ A) :
    Wave s univ u (C * A) ∧ ‖b‖ ≤ C * A

variable {B : Border I d} {l : Machine I} {c : Shop} {P s t C : ℝ}
  {f g u v : Ground (I → ℝ)} {x y b e : V d}

theorem Regular.of_le (h : B.Regular c P s) (hle : t ≤ s) :
    B.Regular c P t :=
  ⟨h.periodic, fun b => Shop.force_mem_of_le (h.force b) hle, h.cost⟩

namespace Solution

theorem of_le (h : B.Solution l c P s f x u b) (hle : t ≤ s) :
    B.Solution l c P t f x u b :=
  ⟨h.periodic, h.sol.of_le hle, h.read⟩

theorem zero : B.Solution l c P s 0 0 0 0 where
  periodic _ := rfl
  sol := by rw [map_zero, add_zero]; exact Sol.zero
  read := map_zero _

theorem add (h : B.Solution l c P s f x u b) (k : B.Solution l c P s g y v e) :
    B.Solution l c P s (f+g) (x+y) (u+v) (b+e) where
  periodic := h.periodic.add k.periodic
  sol := by rw [map_add, add_add_add_comm]; exact h.sol.add k.sol
  read := by rw [map_add, h.read, k.read]

theorem sub (h : B.Solution l c P s f x u b) (k : B.Solution l c P s g y v e) :
    B.Solution l c P s (f-g) (x-y) (u-v) (b-e) where
  periodic := h.periodic.sub k.periodic
  sol := by rw [map_sub, sub_add_sub_comm]; exact h.sol.sub k.sol
  read := by rw [map_sub, h.read, k.read]

theorem smul (h : B.Solution l c P s f x u b) (a : ℝ) :
    B.Solution l c P s (a • f) (a • x) (a • u) (a • b) where
  periodic t := congrArg (a • ·) (h.periodic t)
  sol := by rw [map_smul, ← smul_add]; exact h.sol.smul _
  read := by rw [map_smul, h.read]

end Solution

namespace NoKernel

theorem mono (h : B.NoKernel l c P s) (hle : s ≤ t) :
    B.NoKernel l c P t :=
  fun _ _ hu => h (hu.of_le hle)

theorem unique (h : B.NoKernel l c P s)
    (hu : B.Solution l c P s f x u b) (hv : B.Solution l c P s f x v e) :
    u = v ∧ b = e := by
  have d := hu.sub hv
  rw [sub_self, sub_self] at d
  exact ⟨sub_eq_zero.mp (h d).1, sub_eq_zero.mp (h d).2⟩

theorem solve_eq (h : B.NoKernel l c P s)
    (hu : B.Solution l c P s f x u b) :
    B.solve l c P (f,x) = (u,b) := by
  let R (data z : Ground (I → ℝ) × V d) :=
    ∃ s, B.NoKernel l c P s ∧ B.Solution l c P s data.1 data.2 z.1 z.2
  rw [solve]
  obtain ⟨t, nt, ht⟩ := chooseLin_spec (R := R) ⟨s, h, Solution.zero⟩
    (by
      rintro _ _ _ _ ⟨s, hs, hu⟩ ⟨t, ht, hv⟩
      rcases le_total s t with e|e
      · exact ⟨s, hs, hu.add (hv.of_le e)⟩
      · exact ⟨t, ht, (hu.of_le e).add hv⟩)
    (by rintro a _ _ ⟨s, hs, hu⟩; exact ⟨s, hs, hu.smul a⟩)
    (f,x) (u,b) ⟨s, h, hu⟩
  rcases le_total s t with e|e
  · obtain ⟨h₁,h₂⟩ := h.unique (ht.of_le e) hu
    exact Prod.ext h₁ h₂
  · obtain ⟨h₁,h₂⟩ := nt.unique ht (hu.of_le e)
    exact Prod.ext h₁ h₂

end NoKernel

theorem Works.mono (h : B.Works l c P s C) {D : ℝ} (le : C ≤ D) :
    B.Works l c P s D where
  nonneg := h.nonneg.trans le
  noKernel := h.noKernel
  spec := h.spec
  cost hu _ hf hx :=
    let ⟨w,n⟩ := h.cost hu hf hx
    let e := mul_le_mul_of_nonneg_right le ((norm_nonneg _).trans hx)
    ⟨Wave_valid.mono w e, n.trans e⟩

end Border

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Machine
