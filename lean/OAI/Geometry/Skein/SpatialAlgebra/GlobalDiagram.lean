import OAI.Geometry.Skein.SpatialAlgebra.CalibratedModel

/-!
The calibrated model induces a diagram over all spatial colors.
-/

namespace OAI.Geometry.Skein.SpatialAlgebra

noncomputable section

set_option backward.isDefEq.respectTransparency false

open EnhancedSewing PhasedTangle Cylinder CylinderReparam CylinderMovie BallGerm TangleCategory
  Skein DiskEnhancement ExoticSphere.Disk.Matching SignedDisk

variable [HasMovieOperations] [IntervalOperations] [BallRealization]
variable {K : BallOperations} {films : FilmComposition K} {P : Placements K} {k : CylinderModels K}
  {c : BareComparison k films P}
variable {D : Sector} {V : TangleAction K P.toTangleOperations D} {M : TangleComparison films P V}
variable {o : PrismExtension (k.obj .bare)} {atom : CouponArray.Atom} {v : CouponArray.ArrayAction}
variable {a : RigidEnhancement c M} {m : Model v o a.lift atom}

def CalibratedModel.diagramAll (s : CalibratedModel a m) (rr : ReparamRefl K)
    (v : s.reflectionData.GaugeDecomposition) :
    GeometricRepresentation s.space (s.reflectionData.reflectionData v) where
  representation := s.calibration.movieImage c
  diskSite_eq _ _ := rfl
  sends := s.calibration.sends c
  sends₂ := s.calibration.sends₂ c
  eval_phasedFilm := s.calibration.movieEvaluation rr
  erase := s.calibration.forget_evaluation rr c

end

end OAI.Geometry.Skein.SpatialAlgebra
