module

public import OAI.Analysis.Harmonic.GradientJet
public import OAI.Analysis.Harmonic.SolidHarmonic.Theory
public import OAI.Analysis.VectorCalculus.Intrinsic

/-!
# Cartesian and solid harmonic coefficients

The two linear maps below are inverse on harmonic gradient jets. In
particular, a smooth path of Cartesian jets lifts to a smooth path of
solid harmonics without making any choice of varying potential.
-/

namespace OAI.Analysis.Harmonic.SolidHarmonic

@[expose] public noncomputable section

open VectorCalculus
open scoped Laplacian

theorem isHarmonicAt_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : R3 → E) (x : R3) : IsHarmonicAt f x ↔ InnerProductSpace.HarmonicAt f x := by
  have eq (hf : ContDiffAt ℝ 2 f x) :
      (fun y => coordLaplacian f y) =ᶠ[nhds x] Δ f := by
    filter_upwards [hf.eventually (by norm_num)] with y hy
    exact coordLaplacian_eq_laplacian hy
  exact ⟨fun h => ⟨h.cd2, (eq h.cd2).symm.trans h.coordLaplacian_eq⟩,
    fun h => ⟨h.1, (eq h.1).trans h.2⟩⟩

namespace VJet

/-- Extract the trace-free coefficients at each degree. -/
def ofFieldJet (d : ℕ) : FieldJet 3 d →L[ℝ] VJet d :=
  .pi fun i => (Solid.fromVelocity i).comp (.proj i)

/-- Evaluate a solid harmonic and take its Cartesian jet. -/
def toFieldJet (d : ℕ) : VJet d →L[ℝ] FieldJet 3 d :=
  .pi fun i => (iteratedFDeriv ℝ i (evalL (d := d)) 0).flipLinear

variable {d : ℕ}

theorem ofFieldJet_fieldJet (v : R3 → R3) :
    ofFieldJet d (fieldJet d v) = taylor d v 0 := rfl

variable [Regular]

theorem toFieldJet_apply (j : VJet d) : toFieldJet d j = fieldJet d j.eval := by
  funext i
  change _ = iteratedFDeriv ℝ i (fun x => evalL x j) 0
  ext1 v
  rw [iteratedFDeriv_clm_apply_const_apply (contDiff_evalL d) le_top]
  rfl

@[simp] theorem ofFieldJet_toFieldJet (j : VJet d) :
    ofFieldJet d (toFieldJet d j) = j := by
  rw [toFieldJet_apply, ofFieldJet_fieldJet, taylor_eval, cut_self]

theorem isHarmonicGradientJet (j : VJet d) : IsHarmonicGradientJet (toFieldJet d j) :=
  ⟨j.potential, (isHarmonicAt_iff ..).mp (j.harm_potential 0), by
    rw [← funext (grad_eq_gradient j.potential), grad_potential, toFieldJet_apply]⟩

theorem toFieldJet_ofFieldJet [IsHarmonicAt.Basic] {j : FieldJet 3 d}
    (h : IsHarmonicGradientJet j) : toFieldJet d (ofFieldJet d j) = j := by
  obtain ⟨f, hf, rfl⟩ := h
  rw [← funext (grad_eq_gradient f), ofFieldJet_fieldJet, toFieldJet_apply]
  exact funext fun i => deriv_taylor d ((isHarmonicAt_iff ..).mpr hf).grad_pot
    (Nat.le_of_lt_succ i.isLt)

end VJet

end

end OAI.Analysis.Harmonic.SolidHarmonic
