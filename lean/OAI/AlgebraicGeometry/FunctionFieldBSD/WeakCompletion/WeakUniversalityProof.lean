module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeakCompletion.WeakUniversality
public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeakCompletion.ChartGAGA
import OAI.AlgebraicGeometry.FunctionFieldBSD.WeakCompletion.H1
import OAI.AlgebraicGeometry.FunctionFieldBSD.WeakCompletion.Unique
import OAI.AlgebraicGeometry.FunctionFieldBSD.WeakCompletion.ProjectiveComparison
import OAI.AlgebraicGeometry.FunctionFieldBSD.WeakCompletion.AffineRule


namespace OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer

open _root_.AlgebraicGeometry CategoryTheory Limits

namespace ChartGAGA

private lemma aff_spec {R : Type} [CommRing R] {ι : Type} [LinearOrder ι] [Fintype ι]
    (g : Sp R ⟶ PSpace ι) : Aff g := by
  have : IsClosedImmersion (prod.lift (𝟙 _) g ≫ prod.fst) := by
    rw [prod.lift_fst]; infer_instance
  exact (projective (𝟙 _) g (IsClosedImmersion.of_comp _ prod.fst)).1

public theorem gaga : Theorem := by
  constructor
  · intro p R _ h ι _ X π g closed
    let : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
    let := Fintype.ofFinite ι
    exact (projective π g closed).2 p h
  · intro R _ ι _ g
    let : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
    let := Fintype.ofFinite ι
    exact glues g (aff_spec g)
  · intro R _ ι _ g
    let : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
    let := Fintype.ofFinite ι
    exact solve g (aff_spec g)

end ChartGAGA

public instance weakUniversality : WeakUniversality where
  universal := by
    intro K _ p hK A U R _ hR s
    refine Probe.universal U hK ?_ hR
    intro P B _ h t
    exact P.h1 ChartGAGA.gaga h t

end OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer
