module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GAGA.Defect
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Filtered
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.RSoft
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.RQI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Soft
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Breakup
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Boundary.BaseChange
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.HolQI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.KahlerCompact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Construction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ProperTopology

/-!
# GAGA via comparison defects

The comparison uses filtered ranks and the vanishing criterion for the frame of comparison defects.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open BSD.Common
open scoped BSD.Common.Analytic

namespace GAGA

private lemma scene_count {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
    (C : Scene Y) (g : Kahler C) (p) :
    CountableRank ℂ (C.F p).sheaf.RΓ.H := by
  have := C.t2
  have qi := (C.F_soft p).η
  apply (CountableRank.iff_QI ((C.F p).sheaf.η_linear ℂ).Γ qi).mp
  apply (CountableRank.iff_QI (C.dRFToΓ_linear p)
    ((C.dRFToΓ p).qi_of_bijective (C.dRFToΓ_bijective p))).mp
  have := g.finite_dRF p
  exact CountableRank.of_finite

private lemma hol_count (X : QP ℂ) (hx : X.Proj) (p) :
    CountableRank ℂ (((Boundary.none X).forms analytic).tail p).sheaf.RΓ.H := by
  have qi := (X.holSmoothF_qi (.id ℂ) p).RΓ
  obtain ⟨g⟩ := X.nonempty_kahler (.id ℂ)
  have := X.space.compactSpace_pt_of_universallyClosed (.id ℂ)
  exact (CountableRank.iff_QI (X.holSmoothF_linear (.id ℂ) p).RΓ qi).mpr
    (scene_count _ g p)

private lemma rank (X : QP ℂ) (hx : X.Proj) : CountableRank ℂ (frame.bare X) := by
  obtain ⟨_,la⟩ := (Boundary.none X).forms_exists_le .alg
  obtain ⟨_,lh⟩ := (Boundary.none X).forms_exists_le analytic
  exact (pair (Boundary.none X)).count
    (Sheaf.count_RΓ_asGraded ℂ la (Boundary.none X).rank_forms_tail_le)
    (Sheaf.count_RΓ_asGraded ℂ lh (hol_count X hx))

private lemma bare (X : QP ℂ) :
    Subsingleton (frame.bare X) ↔ BareOK X :=
  (pair (Boundary.none X)).vanish

theorem asGraded {X : QP ℂ} (D : Boundary X) (hx : X.Proj) :
    (D.formsHol (.id ℂ)).asGraded.RΓ.QI :=
  (pair D).vanish.mp <| frame.finish rank
    (fun Y _ d => (bare Y).mpr (.zero d))
    (fun h Y p => (bare Y).mpr (.mix p (fun Z q m d => (bare Z).mp (h Z q m d))))
    hx D

end GAGA

theorem Boundary.comparison_defect {X : QP ℂ} (D : Boundary X) (hx : X.Proj) :
    (D.formsHol (.id ℂ)).RΓ.QI ∧
      ∀ p, ((D.formsHol (.id ℂ)).tail p).RΓ.QI := by
  obtain ⟨_,a⟩ := D.forms_exists_le .alg
  obtain ⟨_,b⟩ := D.forms_exists_le (.hol (.id ℂ))
  have h := Sheaf.Map.qi_tail_RΓ_of_slice a b
    (Sheaf.Map.qi_slice_RΓ (GAGA.asGraded D hx))
  exact ⟨Sheaf.Map.qi_RΓ_of_tail h,h⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
