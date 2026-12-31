module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.HaveRect.RectAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Biting
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.TestFinish
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Dress
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.MirrorFinish
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Inkwell
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Vertical

/-!
Conditional only on geometry inputs from Edge/Seam.
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR

private theorem signed {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
    [Fine K] [HaveEdgeGeometry] {R : Rates K} [R.Valid] {P : Packets K}
    (f : P.Feasible R) : SignedAPI P (coin R) where
  exists_jacket X h := by
    let := mirror R
    exact jacket f X h
  directed h := stage_directed h
  extend h k _ a := RR.extend f h k a
  unique h k _ _ a b := faithful f h k a b
  ses h k l w v _ _ _ _ a b := vertical h k l w v a b

public theorem finish [HaveEdgeGeometry]
    (fine : ∀ (K : Type) [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
      [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K], Fine K) :
    HaveRect where
  jaw K _ _ _ _ _ _ _ := by let := fine K; exact jawAPI K
  test K := testAPI K
  signed {K} _ _ _ _ _ _ _ _ _ _ _ f := by let := fine K; exact signed f

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR
