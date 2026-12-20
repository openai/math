module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.FlatMono
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import OAI.NumberTheory.Transcendence.Geo.Cycle.Family
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth

/-!
# Flatness over smooth curve
-/

open _root_.AlgebraicGeometry CategoryTheory

variable {k K : Type} [Field k] [Field K] {X Y B : Scheme.{0}}

public lemma AlgebraicGeometry.Scheme.Hom.flat_over_smooth_curve
    [IsIntegral Y] [IsIntegral B]
    (p : Y ⟶ B) [IsDominant p] [QuasiCompact p]
    (s : B ⟶ Sp k) [Smooth s] (dim : Order.krullDim B ≤ 1) :
    Flat p := by
  refine p.flat_of_pid fun x => ?_
  have := s.isRegularLocalRing x
  apply Scheme.isPrincipalIdealRing_os_of_regular
  exact WithBot.coe_le_coe.mp ((Order.coheight_le_krullDim x).trans dim)

public lemma CategoryTheory.CommSq.isDominant_generic
    [Nonempty X] [IrreducibleSpace B]
    {η : Sp K ⟶ B} [Flat η] {p : Y ⟶ B}
    {i : X ⟶ Y} {f : X ⟶ Sp K} (sq : CommSq i f p η) :
    IsDominant p := by
  have : Surjective f := ⟨Function.surjective_to_subsingleton _⟩
  have := η.isDominant_of_flat
  have : IsDominant (i ≫ p) := by rw [sq.w]; infer_instance
  exact IsDominant.of_comp i p
