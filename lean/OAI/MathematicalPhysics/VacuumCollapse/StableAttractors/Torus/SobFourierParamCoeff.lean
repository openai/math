module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierVolume -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWave -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobMassDiff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections

-- internal

/-!
# Differentiating a Fourier coefficient with respect to parameters

Assume joint regularity at the parameter. We use this also when the
parameter is a translation, to intertwine differentiation with its symbol.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus

set_option autoImplicit false

open MeasureTheory

variable {d : ℕ}
variable {P ι : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P ι] [Finite ι]

-- begin internal

private lemma jet {f : P × X d → ℂ} {p : P} {n : ℕ∞}
    (hr : ∀ x, CAt n f (p, x)) (k : Z d) :
    IntJet n (μ d) (fun q x => wave (-lat k) x * f (q, x)) p :=
  intJet_compact_measure (isBounded_cube d).isCompact_closure
    ((ae_cube d).mono fun _ hx => subset_closure hx) (fun x _ =>
      ((contDiff_wave_right _).comp contDiff_snd).contDiffAt.mul (hr x))

-- end internal

include ι in
lemma reg_param_fc {f : P × X d → ℂ} {p : P} {n : ℕ∞}
    (hr : ∀ x, CAt n f (p, x)) (k : Z d) :
    CAt n (fun q => fc (fun x => f (q, x)) k) p := /-impl-/
  (jet hr k).reg

theorem pds_param_fc {f : P × X d → ℂ} {p : P} (v : List ι)
    (hr : ∀ x, CAt v.length f (p, x)) (k : Z d) :
    pds v (fun q => fc (fun x => f (q, x)) k) p =
      fc (fun x => pds v (fun q => f (q, x)) p) k := /-impl-/ by
  simp only [fc]
  rw [(jet hr k).pds v le_rfl]
  exact integral_congr_ae (.of_forall fun x => pds_clm
    (ContinuousLinearMap.mul ℝ ℂ (wave (-lat k) x)) v
    ((hr x).comp p (contDiffAt_id.prodMk contDiffAt_const)))

theorem pds_fc_shift {f : P → ℂ} {p : P} (v : List ι)
    (j : X d → P) (hj : ContDiff ℝ v.length j)
    (hr : ∀ x, CAt v.length f (j x + p)) (k : Z d) :
    pds v (fun q => fc (fun x => f (j x + q)) k) p =
      fc (fun x => pds v f (j x + p)) k := /-impl-/ by
  let b (z : P × X d) := j z.2 + z.1
  have hb : ContDiff ℝ (v.length : ℕ∞) b := by
    simpa [Function.comp_def] using (hj.comp (contDiff_snd (E := P))).add contDiff_fst
  refine (pds_param_fc (f := fun z => f (j z.2 + z.1)) v
    (fun x => ContDiffAt.comp (f := b) (p, x) (hr x) hb.contDiffAt) k).trans ?_
  simp only [add_comm (j _), pds_comp_add_right]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus
