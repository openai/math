module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Psi
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.PL.Basic

/-!
# The conditioning profile is PL
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params

open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {q : ℕ} (p : Params q)

lemma psi_isPL {f : Plane → ℝ} (hf : IsPL f) :
    IsPL (fun P => p.psi (f P)) := by
  obtain ⟨s, hs, a, b, eq⟩ := p.psi_isMax
  let F : PL := ⟨f, hf⟩
  let g := s.sup' hs (fun i => a i • F + PL.const (b i))
  convert g.isPL using 1
  ext
  simp [g, eq, F]

/-- Postcompose a PL function with the conditioning profile. -/
def psiPL (f : PL) : PL :=
  ⟨fun P => p.psi (f P), p.psi_isPL f.isPL⟩

@[simp] lemma psiPL_apply (f : PL) (P : Plane) :
    p.psiPL f P = p.psi (f P) := rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
