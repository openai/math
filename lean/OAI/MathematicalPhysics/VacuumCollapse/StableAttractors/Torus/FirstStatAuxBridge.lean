module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FirstStatToneAux
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobIntTorusField
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntTorusAlg -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Auer -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPlancherel -- internal
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

-- internal

/-!
# Mass and Sobolev norm
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus

set_option autoImplicit false

open MeasureTheory
variable {d : ℕ} {E : Type} [NormedAddCommGroup E]

lemma mass_sum {ι : Type*} (s : Finset ι) (f : ι → X d → E)
    (h : ∀ i, Continuous (f i)) :
    mass (∑ i ∈ s, f i) ≤ ∑ i ∈ s, mass (f i) := /-impl-/ by
  have hc : Continuous (∑ i ∈ s, f i) :=
    Finset.sum_induction _ _ (fun _ _ => Continuous.add) continuous_zero (fun i _ => h i)
  rw [mass_eq_lpNorm hc]
  simp only [mass_eq_lpNorm (h _)]
  exact lpNorm_sum_le (fun i _ => memLp_μ (h i) _) (by norm_num)

variable [NormedSpace ℝ E] {f : X d → E} {r : ℝ}

lemma bd_fcr_iff {g : X d → ℝ} (hg : Continuous g) :
    (tor d).Bd 0 (fcr g) r ↔ mass g ≤ r := /-impl-/ by
  simpa [fcr, mass, Function.comp_def] using
    bd_fc_iff (a := r) (memLp_μ (Complex.continuous_ofReal.comp hg) 2)

lemma CPer.bd_mass (h : CPer f) : Bd 0 f (mass f) := /-impl-/
  bd_of_proj h.2 h.1 fun L hL =>
    (bd_fcr_iff (L.continuous.comp h.1)).mpr <|
      mass_mono (L.continuous.comp h.1) h.1 fun x => by simpa using L.le_of_opNorm_le hL (f x)

lemma Bd.mass_le [FiniteDimensional ℝ E] (h : Bd 0 f r) :
    mass f ≤ Module.finrank ℝ E * r := /-impl-/ by
  have hp i := (Auer.proj E i).continuous.comp h.1.cont
  have hc i := (Auer.incl E i).continuous.comp (hp i)
  rw [← Auer.sum_fun f]
  refine (mass_sum _ _ hc).trans ((Finset.sum_le_sum (g := fun _ => r) ?_).trans (by simp))
  exact fun i _ =>
    (mass_mono (hc i) (hp i) (fun x => Auer.norm_incl_le E i _)).trans
      ((bd_fcr_iff (hp i)).mp (h.proj_unit (Auer.proj_le E i)))

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus
