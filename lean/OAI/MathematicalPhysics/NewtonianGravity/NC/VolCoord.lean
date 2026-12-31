module

public import OAI.MathematicalPhysics.NewtonianGravity.Jacobian
public import OAI.MathematicalPhysics.NewtonianGravity.NC.NCAnalysisDefs
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Volume-compatible numerical coordinates

Paper I uses the absolute determinant `jac` relative to volume for maps even between
different coordinate spaces. To *predict* densities computed with `jac`, we need the volume
normalization. In our spaces, the coordinate identification used for complexity also
preserves volume.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace OAI.MathematicalPhysics.NewtonianGravity.NC

/-- Volume normalization matches the coordinates used for computation. -/
class VolCoord (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E] [MeasureSpace E] :
    Prop where
  mp : MeasurePreserving (Coord.e E)

instance : VolCoord ℝ :=
  ⟨(volume_preserving_funUnique (Fin 1) ℝ).symm _⟩

variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem reorder_mp (u : ι ≃ κ) : MeasurePreserving (Coord.reorder u) :=
  volume_preserving_arrowCongr' u (MeasurableEquiv.refl ℝ) (.id volume)

private theorem uncurry_mp : MeasurePreserving (MeasurableEquiv.curry ι κ ℝ).symm := by
  refine ⟨(MeasurableEquiv.curry ι κ ℝ).symm.measurable, (Measure.pi_eq ?_).symm⟩
  intro s hs
  have pre :
      (MeasurableEquiv.curry ι κ ℝ).symm ⁻¹' (univ.pi s)
        = univ.pi (fun i => univ.pi fun j => s (i,j)) := by
    ext
    simp only [mem_preimage, mem_pi, mem_univ, forall_const, Prod.forall]
    rfl
  rw [MeasurableEquiv.map_apply, pre, volume_pi_pi, Fintype.prod_prod_type]
  exact Finset.prod_congr rfl (fun i _ => volume_pi_pi _)

variable (E F : Type)
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E] [MeasureSpace E] [VolCoord E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Coord F] [MeasureSpace F] [VolCoord F]

instance [SFinite (volume : Measure E)] [SFinite (volume : Measure F)] : VolCoord (E × F) :=
  ⟨(reorder_mp (@finSumFinEquiv (Coord.d E) (Coord.d F))).comp <|
    (volume_measurePreserving_sumPiEquivProdPi_symm _).comp <|
    (VolCoord.mp (E := E)).prod (VolCoord.mp (E := F))⟩

instance : VolCoord (ι → E) :=
  ⟨(reorder_mp (Coord.rowIndex ι (Coord.d E))).comp <|
    uncurry_mp.comp <| volume_preserving_pi (fun _ : ι => VolCoord.mp (E := E))⟩

instance : VolCoord (EuclideanSpace ℝ ι) :=
  ⟨(VolCoord.mp (E := ι → ℝ)).comp (PiLp.volume_preserving_ofLp ι)⟩

theorem jac_coord [BorelSpace E] [FiniteDimensional ℝ E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] :
    jac (Coord.e E : E →L[ℝ] (Fin (Coord.d E) → ℝ)) = 1 :=
  jac_eq_one_of_map_volume (Coord.e E).bijective VolCoord.mp.map_eq

end OAI.MathematicalPhysics.NewtonianGravity.NC
