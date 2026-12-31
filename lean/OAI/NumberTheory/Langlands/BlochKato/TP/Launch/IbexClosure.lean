module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Ibex
public import OAI.NumberTheory.Langlands.BlochKato.TP.Budget.Resin
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Scroll
public import OAI.NumberTheory.Langlands.BlochKato.TP.Principle
public import OAI.NumberTheory.Langlands.ED.Code.Unary
import OAI.NumberTheory.Langlands.BlochKato.TP.InkProof.IbexProof
import OAI.NumberTheory.Langlands.BlochKato.TP.Spectrum.Algebra
import OAI.NumberTheory.Langlands.BlochKato.TP.Cap.ArityClosure

public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Launch

open ED ED.Torsion ED.Code Pad Cap

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
variable {V : Type} [AddCommGroup V]

theorem finiteIbex [Division] [TorsionData] [Phases] [PhaseLaws] [UnaryLaws]
    [Quartic] [QuarticLaws] [Package] [RadAPI]
    {A : Chart (Pole K)} {w : Widths} {h : V → ℝ} (W : World A w h) :
    (W.B.cadre W.E w).Ibex (W.B.dye W.E w) (W.B.resin W.E w) := by
  let := arityAPI
  have : W.B.Scalar := ⟨fun x => (W.scroll.scalar x).1, fun x => (W.scroll.scalar x).2.2⟩
  have := W.B.commutes_of_scalar W.E (fun m x => (W.scroll.scalar x).2.1 m)
  exact InkProof.ibex W.B W.E w W.excellent.radial

end OAI.NumberTheory.Langlands.BlochKato.TP.Launch
