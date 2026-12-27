module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Mixed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.LogTracks
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Reedy

/-!
# Computing Hodge filtration for projective vertices
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Plate

open scoped BSD.Common.Analytic

variable {R : Type} [CommRing R]

namespace Dia

theorem globF_tracks_root (D : Dia (QP ℂ)) (h : ∀ i, (D.X i).Proj) (p : ℤ) :
    ((Glob.F p).eval (D.map (QP.toScene (.id ℂ)))).Tracks
      (D.rootMH.F p) (D.map (QP.toScene (.id ℂ) ⋙ SceneCat.forget)).globPer := by
  induction D using inside_induction with
  | _ C =>
    rw [rootMH_inside]
    exact C.globF_tracks h p

/-- For projective vertices the smooth forms step strictly realizes
the Hodge filtration. The hypothesis on vertices follows of course
from projectivity before base change (`QP.Proj.bc`). -/
theorem globF_tracks_bc (D : Dia (QP R)) (r : R →+* ℂ)
    (h : ∀ i, ((D.X i).bc r).Proj) (p : ℤ) :
    ((Glob.F p).eval (D.map (QP.toSceneBase r))).Tracks
      ((D.MH r).F p) (D.map (QP.toSceneBase r ⋙ SceneCat.forget)).globPer :=
  (D.bc r).globF_tracks_root h p

end Dia

namespace QP

variable (X : QP R) (r : R →+* ℂ)

theorem dRF_tracks_bc (h : (X.bc r).Proj) (p : ℤ) :
    (((X.bc r).scene (.id ℂ)).dRF p).Tracks
      ((X.MH r).F p) ((X.bc r).scene (.id ℂ)).per :=
  (Dia.of X).globF_tracks_bc r (fun _ => h) p

theorem dRF_tracks_of_bc (h : (X.bc r).Proj) (p : ℤ) :
    ((X.scene r).dRF p).Tracks ((X.MH r).F p) (X.scene r).per :=
  X.dRF_tracks_bc r h p

theorem dRF_tracks (h : X.Proj) (p : ℤ) :
    ((X.scene r).dRF p).Tracks ((X.MH r).F p) (X.scene r).per :=
  X.dRF_tracks_of_bc r (h.bc r) p

end QP
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
