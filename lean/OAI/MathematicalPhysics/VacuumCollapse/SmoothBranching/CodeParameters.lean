module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CodeCalendarScale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec.SpecAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar

/-!
# Aperture parameters

Some common estimates (Cc2, spectral frames).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
@[expose] public section
noncomputable section

open Ultra Param CPU Code

namespace Param
open scoped Ultra.UPar

lemma std_ap {k : ℕ} (ap : Hy Aperture) : Std k ap :=
  (Std.const Set.univ).of_mem_finite (.of_forall Set.finite_univ) (.of_forall (Set.mem_univ _))

private lemma std_cases {α : Type*} (f : Hy (Aperture → α))
    (h : ∀ a : Aperture, Std YY (f a)) (ap : Hy Aperture) : Std YY (f ap) := by
  obtain ⟨a,e⟩ := std_zero_iff.mp (std_ap ap)
  exact (h a).congr (e.mono fun h => by rw [h])

lemma std_apM (ap : Hy Aperture) : Std YY (apM ap) :=
  std_cases apM (by intro a; cases a <;> upar) ap

lemma std_apσ (ap : Hy Aperture) : Std YY (apσ ap) :=
  std_cases apσ (by intro a; cases a <;> upar) ap

lemma std_liftσ (ap : Hy Aperture) : Std YY (liftσ ap) :=
  std_cases liftσ (by intro a; cases a <;> upar) ap

private lemma all_ap {P : Hy (Aperture → Prop)}
    (h : ∀ ap : Aperture, Ev (P ap)) (ap : Hy Aperture) : Ev (P ap) :=
  ev_forall.mp (Filter.eventually_all.mpr h) ap

lemma apM_large (ap : Hy Aperture) : Ev (2 ≤ apM ap) :=
  all_ap (P := fun a => 2 ≤ apM a) (by intro a; cases a <;> upar) ap

lemma apσ_bounds (ap : Hy Aperture) : Ev (0 < apσ ap ∧ apσ ap ≤ 0.5) :=
  all_ap (P := fun a => 0 < apσ a ∧ apσ a ≤ 0.5) (by intro a; cases a <;> upar) ap

lemma liftσ_bounds (ap : Hy Aperture) : Ev (0 < liftσ ap ∧ liftσ ap ≤ 0.5) :=
  all_ap (P := fun a => 0 < liftσ a ∧ liftσ a ≤ 0.5) (by intro a; cases a <;> upar) ap

end Param

namespace CPU
open CPU.Spec

lemma AliveYear.wave [Cal.Device] [Scale] {y : Hy ℕ} (h : AliveYear y) : WaveOK (cal.h y) :=
  ⟨.of_forall (cal.h_pos y), h.same.1.mono level_le_sub, h.same.2.mono level_le_sub⟩

namespace Spec

variable [Scale] [Fact Scale.Ok]

lemma WaveOK.ap {u : Hy ℝ} (h : WaveOK u) (ap : Hy Aperture) :
    ApertureOK (u ^ apσ ap) :=
  h.aperture (std_apσ ap) ((apσ_bounds ap).mono fun h => h.1.le) ((apσ_bounds ap).mono And.right)

lemma WaveOK.lift {u : Hy ℝ} (h : WaveOK u) (ap : Hy Aperture) :
    ApertureOK (u ^ liftσ ap) :=
  h.aperture (std_liftσ ap) ((liftσ_bounds ap).mono fun h => h.1.le)
    ((liftσ_bounds ap).mono And.right)

lemma ShapesOK.shell [SpecTheory] [Shapes] [ShapesOK] (ap : Hy Aperture) :
    Shell (2 * apM ap) 0 (shape ap) :=
  Shell.of_std ((ShapesOK.std_shape.app (std_ap ap)).mono (by decide))
    (ShapesOK.fits.mono fun h => h ap)

end Spec
end CPU

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
