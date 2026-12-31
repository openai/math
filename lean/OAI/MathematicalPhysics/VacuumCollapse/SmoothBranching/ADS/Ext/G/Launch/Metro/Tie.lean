module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Metro.Metro
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.DrumsRigid
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMean
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender

/-!
# Jacobian transport

Tools for launch chart transitions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Metro

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Filter Cal
open scoped Matrix

variable [Zoom]
variable {x : KV 4} {f g : KV 4 → KV 4} {r : ℝ}

/-! As for the Jacobian in the glider geometry. -/

theorem jac_congr (e : f =ᶠ[nhdsZ x] g) : Jac f x = Jac g x :=
  Matrix.ext fun i _ => difZ_congr (e.mono fun _ h => congrFun h i) _

variable [ArcTheory]

theorem jac_act (a : HolAt f x) (v) : Jac f x *ᵥ v = difZ f x v := by
  rw [show Jac f x = LinearMap.toMatrix' a.difZLinear by
    ext; rw [LinearMap.toMatrix'_apply]; exact a.difZ_apply _ _,
    LinearMap.toMatrix'_mulVec]; rfl

theorem jac_id : Jac (fun y => y) x = 1 := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [jac_act .id,Matrix.one_mulVec,difZ_id]

theorem jac_rigid (T : Rigid) : Jac T.φ x = T.mat4 := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [jac_act T.holAt_φ, T.difZ_φ]

theorem jac_comp (a : HolAt f (g x)) (b : HolAt g x) :
    Jac (fun y => f (g y)) x = Jac f (g x) * Jac g x := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [jac_act (a.comp b), ← Matrix.mulVec_mulVec, jac_act b, jac_act a, a.difZ_comp b]

theorem jac_square (S T : Rigid) (a : HolAt f (S.φ x)) (b : HolAt g x)
    (e : ∀ᶠ y in nhdsZ x, f (S.φ y) = T.φ (g y)) :
    Jac f (S.φ x) * S.mat4 = T.mat4 * Jac g x := by
  simpa only [jac_comp a S.holAt_φ, jac_comp T.holAt_φ b, jac_rigid]
    using jac_congr (f := fun y => f (S.φ y)) (g := fun y => T.φ (g y)) e

theorem jac_hol (a : Hol f (disc r x)) : Hol (Jac f) (disc r x) :=
  fun _ c d i _ => (a.apply i).hol_difZ_const (.disc ..) _ c d

omit [ArcTheory] in
theorem jac_lift [TransferTheory] [FilterTheory] {U} (a : LiftsOn f U)
    (b : ∀ y ∈ U, disc r y ⊆ U ∧ Hol f (disc r y)) : LiftsOn (Jac f) U := by
  apply LiftsOn.matrix
  intro i j
  have c := (a.apply i).difZ_local (r := r) (fun y h => ⟨(b y h).1,(b y h).2.apply i⟩)
  exact c.comp (f := fun y => (y,Pi.single j 1)) (LiftsOn.id.pair (.const _)) (fun _ h => ⟨h,trivial⟩)

theorem jac_maps (a : Hol f (disc r x)) (b : ∀ y ∈ disc r x, Price 0 (Jac f y)) :
    Set.MapsTo f (disc r x) (disc r (f x)) := by
  intro y h
  have d := a.high_sub_of_difZ (p := 0) (fun z c v e => by
    rw [← jac_act (a.at_disc c)]
    simpa only [add_zero] using (b z c).mulVec e) h mem_disc_self h
  rwa [zero_add] at d

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Metro
