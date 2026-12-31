module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.OutwardPlace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ground.StabField

/-!
# Transfers between cylinder and chamber fields in the paired construction

Coordinate pullbacks with a cutoff slightly outside the chamber working region.
On support in a sufficiently small zone these are inverse. They include
no change of components or radial weights; the changes of components needed
for the equations can be realized as multipliers on the respective sides.

Also the real/complex packing map `spin` for use with twisted fields.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS

set_option autoImplicit false

@[expose] public section
noncomputable section

open Cyl

/-- Sleeve mask. One through radius .14 and zero from .15 outwards. -/
def sleeveCut (x : V 3) : ℝ :=
  Real.smoothTransition (15 - 100 * rad x)

/-- From cylinder to chamber/torus. -/
def sector (b : Bool) {E : Type} [AddCommGroup E] [Module ℝ E] :
    (V 4 → E) →ₗ[ℝ] Ground E where
  toFun f t x := sleeveCut (wrap x) • f (putAt b (tx t (wrap x)))
  map_add' _ _ := funext fun _ => funext fun _ => smul_add ..
  map_smul' _ _ := funext fun _ => funext fun _ => smul_comm ..

/-- From chamber/torus to cylinder. -/
def sleeve (b : Bool) {E : Type} [AddCommGroup E] [Module ℝ E] :
    Ground E →ₗ[ℝ] (V 4 → E) where
  toFun u := (port b).indicator fun x => sleeveCut (sp (getAt b x)) • u.uncurry (getAt b x)
  map_add' _ _ := by
    ext x
    by_cases hx : x ∈ port b
    · simp only [Pi.add_apply, Set.indicator_of_mem hx]
      exact smul_add ..
    · simp [hx]
  map_smul' _ _ := by
    ext x
    by_cases hx : x ∈ port b
    · simp only [Pi.smul_apply, RingHom.id_apply, Set.indicator_of_mem hx]
      exact smul_comm ..
    · simp [hx]

/-- Combine real and imaginary parts on the chamber side. -/
def spin {ι : Type} : (Fin 2 → Ground (ι → ℝ)) ≃ₗ[ℝ] Ground (ι → ℂ) where
  toFun u t x i := ⟨u 0 t x i, u 1 t x i⟩
  map_add' _ _ := rfl
  map_smul' _ _ := by
    funext t x i
    apply Complex.ext <;> simp
  invFun v j t x i := ![(v t x i).re, (v t x i).im] j
  left_inv u := by ext j; fin_cases j <;> rfl
  right_inv _ := rfl

section
variable {E : Type} [AddCommGroup E] [Module ℝ E]

theorem sector_def (b : Bool) (f : V 4 → E) (t x) :
    sector b f t x = sleeveCut (wrap x) • f (putAt b (tx t (wrap x))) := rfl

theorem sleeve_def (b : Bool) (u : Ground E) :
    sleeve b u = (port b).indicator
      (fun x => sleeveCut (sp (getAt b x)) • u.uncurry (getAt b x)) := rfl

attribute [irreducible] sector sleeve
end

variable {ι : Type}

theorem spin_apply (u : Fin 2 → Ground (ι → ℝ)) (t x i) :
    spin u t x i = ⟨u 0 t x i, u 1 t x i⟩ := rfl

theorem spin_symm_apply (v : Ground (ι → ℂ)) (j t x i) :
    spin.symm v j t x i = ![(v t x i).re, (v t x i).im] j := rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS
