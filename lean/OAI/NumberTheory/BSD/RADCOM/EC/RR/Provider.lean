module
public import OAI.NumberTheory.BSD.RADCOM.EC.RR.API
public import OAI.NumberTheory.BSD.RADCOM.EC.RR.WidthInput
import OAI.NumberTheory.BSD.RADCOM.EC.RR.Concentration
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! Descent of width RR to arbitrary bases. -/

set_option autoImplicit false

namespace OAI.NumberTheory.BSD.RADCOM.RRAux
open AG AG.Space

private lemma finrank_ext {F : Type} [Field F] {X : Space F} {L : Line X}
    (h : L.GoodBaseChange) (q : ℕ) (K : Type) [Field K] [Algebra F K] :
    Module.finrank F (L.H q) =
      Module.finrank K ((L.base (algebraMap F K)).H q) := by
  have e := (h.bc (algebraMap F K) q).equiv.finrank_eq
  rw [Module.finrank_baseChange] at e
  exact e

variable [Coh] [EllInput] [WidthInput] [DiagInput] [CubeLaw] [UnaryRR]

private lemma arbitrary {E : Curve} {A : Type} [CommRing A] [E.Smooth A]
    {I : OptI A} {ι : Type} [Finite ι] {c : ι → Color} {L W} (h : E.HasWidth I c L W)
    {q : ℕ} (hc : Curve.RRCase W q) :
    L.Concentrated q ∧ L.GoodBaseChange := by
  have := power_projective E A c
  apply Coh.of_fibers
  intro F _ _ φ
  have := E.smooth_map φ
  exact (geometric (WidthInput.base h φ) hc).1

public theorem provide : Curve.RR where
  projective := power_projective
  rings h := arbitrary h
  fields := by
    intro E F _ _ ι _ c I L W h q hc
    have := power_projective E F c
    refine ⟨?_, Coh.finrank_sects L⟩
    have := E.smooth_map (algebraMap F (AlgebraicClosure F))
    rw [finrank_ext (arbitrary h hc).2 q (AlgebraicClosure F)]
    exact (geometric (WidthInput.base h (algebraMap F (AlgebraicClosure F))) hc).2

end OAI.NumberTheory.BSD.RADCOM.RRAux
