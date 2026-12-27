module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.ComplexSheaf
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sm
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.RSub
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.RQI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Soft

/-!
# Hodge filtration on derived sections
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene

variable {X : Type} [TopologicalSpace X] (C : Scene X) (p : ℤ)

def dRFToRΓ : (C.dRF p).dg.Hom (C.F p).sheaf.RΓ :=
  (C.F p).sheaf.η.Γ.comp (C.dRFToΓ p)

lemma dRFToRΓ_linear : (C.dRFToRΓ p).Linear ℂ :=
  ((C.F p).sheaf.η_linear ℂ).Γ.comp (C.dRFToΓ_linear p)

lemma dRFToRΓ_qi : (C.dRFToRΓ p).QI := by
  have := C.t2
  have := C.paracompactSpace
  exact ((C.F p).sheaf.qi_η.Γ_soft (C.F_soft p) (C.F p).sheaf.flabby_R.soft).comp
    (DG.Hom.qi_of_bijective _ (C.dRFToΓ_bijective p))

lemma dRFToRΓ_ι (a) :
    (C.F p).ι.RΓ (C.dRFToRΓ p a) = C.dRToRΓ a.val :=
  (C.F p).ι.RΓ_η _

variable {p}

lemma dRToRΓ_mem_F {a} : C.dRToRΓ a ∈ (C.F p).RΓ ↔ a ∈ C.dRF p := by
  change C.dRToΓ a ∈ (C.F p).RΓ.comap C.deRham.η.Γ ↔ _
  rw [Sheaf.Sub.comap_η_Γ,C.dRToΓ_mem_F]

lemma dRToRΓ_mem_hol {a} : C.dRToRΓ a ∈ C.hol.RΓ ↔ ∀ x, C.Holo a.val x := by
  change C.dRToΓ a ∈ C.hol.RΓ.comap C.deRham.η.Γ ↔ _
  rw [Sheaf.Sub.comap_η_Γ,C.dRToΓ_mem_hol]

lemma dRToRΓ_F (p) (a) (h : a ∈ C.dRF p) : C.dRToRΓ a ∈ (C.F p).RΓ :=
  C.dRToRΓ_mem_F.mpr h

lemma dRToRΓ_F_qi (p) :
    (C.dRToRΓ.restrict _ _ (C.dRToRΓ_F p)).QI := by
  have e : C.dRToRΓ.restrict _ _ (C.dRToRΓ_F p) =
      (C.F p).RΓComparison.comp (C.dRFToRΓ p) :=
    DG.Hom.ext fun a => Subtype.ext (C.dRFToRΓ_ι p a).symm
  rw [e]
  exact (DG.Hom.qi_of_bijective _ (C.F p).RΓComparison_bijective).comp (C.dRFToRΓ_qi p)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene
