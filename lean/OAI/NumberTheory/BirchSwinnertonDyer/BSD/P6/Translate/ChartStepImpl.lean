module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Samples.ChartStep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Machine
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Translate.Charts
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Translate.Shift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Charts
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Short

/-! # Lengths for displacement: bridge to statement -/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Translate

open P4 Spec BSDSpec
open _root_.CategoryTheory CategoryTheory TopologicalSpace Filter WaterProof Probe Ports Ports.Disk

private theorem iso (V W : Coeff) (h : (profile V).Shift (profile W) 1) :
    Nonempty (W ≅ V.tensor Coeff.tate) := by
  obtain ⟨f,r,h₁,h₂,h⟩ := h
  simp only [pow_one] at h
  let e : V.twist ⟶ W := ⟨f,h⟩
  exact ⟨(e.iso r h₁ h₂).symm ≪≫ V.tensorTateIso.symm⟩

private theorem lengths_eq (C : Context) (Q : Pair (dock C)) (i : Disk.Index)
    {d : Closed} {U : Opens ℂ} {g : ℂ → ℂ} (hg : Substitution d U g)
    (c : Q.Reading (current C i hg).union) :
    lengths (lens C.R.q.up i) c.chain =
      Charts.lengths (substitution hg) (prec i) (disc d) hg.contains (recover Q) := by
  obtain ⟨e⟩ := reading_iso c (reading Q _)
  funext j
  rw [lengths, len_eq]
  exact RAb.entropy_iso ((HomologicalComplex.homologyFunctor _ _ j).mapIso e)

public theorem chartStep_impl (B : Basin) :
    Samples.ChartStep (machine B) (WaterProof.currents B.toContext) := by
  intro S hs H J e i d U g hg hg' c c'
  obtain ⟨e⟩ := iso H.obj.obj J.obj.obj e
  let Q := plant B S hs
  refine (lengths_eq _ (Q.ambient J) i hg c).trans
    (Eq.trans ?_ (lengths_eq _ (Q.ambient H) i hg' c').symm)
  exact EqualLengths.chart_step _ _ _ _ _ (step_lengths B S hs H J e)
    ((OpenPort.analytic_ready B S hs).strict H)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Translate
