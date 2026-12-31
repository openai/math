module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pole.Device
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabSeamUpper
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Take

open scoped Stabilization.Names

open_stabilization_methods

open Stabilization

/-!
# Twisted responses

`Kite` and `Fly` are like `Wind` but driven by an acceleration. They differ
in the level of regularity at the seam. See in particular Hm5, Hp1.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open Stabilization.Branching Stabilization.Branching.Stab Stabilization.Branching.Stab.Take

open EAlg

variable [Tracks] {θ : Turf}

local notation "Q" => Cx (Ground (Ten ℝ))

def Kite (τ : Take θ) (z : ℂ) (q : Q) (s : Cx (Song θ)) : Prop :=
  Cx.map Song.drive s = Cx.map Drive.accel q ∧
  Cx.map (Song.shift τ.P 1) s = z • s ∧
  ∀ w, τ.Flows (s w)

/-- Echo with acceleration drive. -/
def Fly (τ : Take θ) (z : ℂ) (q : Q) (s : Cx (Song θ)) : Prop :=
  τ.Echo z (Cx.map Drive.accel q) s

lemma Fly.kite {τ : Take θ} {z : ℂ} {q s} (h : τ.Fly z q s) : τ.Kite z q s :=
  ⟨h.1, h.2.1, fun w => (h.2.2 w).1⟩

/-- Solving arbitrary high seam faults modulo actuator columns. -/
def Border {d : ℕ} (τ : Take θ) (z : ℂ) (a : Pole.Emitter d) : Prop :=
  ∀ y, (stGauge θ θ.high).cx.mem y →
    ∃ x c, (stGauge θ θ.mid).cx.mem x ∧
      τ.fault z x (Cx.map Drive.accel (a.send τ.P z c)) = y

end

/-! ## Linearity of twisted responses -/

open Stabilization.Branching Stabilization.Branching.Stab Stabilization.Branching.Stab.Take

open EAlg

variable [Tracks] {θ : Turf} {τ : Take θ} {z : ℂ}
  {q q' : Cx (Ground (Ten ℝ))} {s s' : Cx (Song θ)}

theorem Kite.add (h : τ.Kite z q s) (h' : τ.Kite z q' s') :
    τ.Kite z (q+q') (s+s') :=
  ⟨by rw [map_add, map_add, h.1, h'.1], by rw [map_add, h.2.1, h'.2.1, smul_add],
   fun w => (τ.flowSpace ..).add_mem (h.2.2 w) (h'.2.2 w)⟩

theorem Kite.csmul (h : τ.Kite z q s) (a : ℂ) : τ.Kite z (a • q) (a • s) :=
  ⟨by rw [map_smul, h.1, map_smul], by rw [map_smul, h.2.1, smul_comm], fun _ => h.2.2 _⟩

theorem Fly.echo (h : τ.Fly z q s) : τ.Echo z (Cx.map Drive.accel q) s := h

theorem Fly.csmul (h : τ.Fly z q s) (a : ℂ) : τ.Fly z (a • q) (a • s) := by
  rw [Fly, map_smul]
  exact h.echo.csmul a

theorem Fly.smul (h : τ.Fly z q s) (a : ℝ) : τ.Fly z (a • q) (a • s) := by
  simpa only [algebraMap_smul] using h.csmul (algebraMap ℝ ℂ a)

variable [StateAPI]

theorem Fly.zero : τ.Fly z 0 0 := by
  rw [Fly, map_zero]
  exact Echo.zero

theorem Fly.add (h : τ.Fly z q s) (h' : τ.Fly z q' s') :
    τ.Fly z (q+q') (s+s') := by
  rw [Fly, map_add]
  exact h.echo.add h'.echo

theorem Fly.sub (h : τ.Fly z q s) (h' : τ.Fly z q' s') :
    τ.Fly z (q-q') (s-s') := by
  rw [Fly, map_sub]
  exact h.echo.sub h'.echo

theorem Fly.sum {ι : Type*} {t : Finset ι} {f : ι → Cx (Ground (Ten ℝ))}
    {v : ι → Cx (Song θ)} (h : ∀ i ∈ t, τ.Fly z (f i) (v i)) :
    τ.Fly z (∑ i ∈ t, f i) (∑ i ∈ t, v i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (Fly.zero (τ := τ) (z := z))
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Take
