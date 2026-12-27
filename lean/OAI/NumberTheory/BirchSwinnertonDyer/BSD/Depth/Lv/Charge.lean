module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Lv.Arc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.PV.Disk
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.PV.EntireBounds
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.API

/-! # The fixed-level Euler formula -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Lv

open _root_.CategoryTheory CategoryTheory BSD.P3 Vol Germ Paired Precision Potential TopologicalSpace

variable {S : Probe} [S.Saturated]

/-- The two inputs for using the determinant computation. -/
structure Charge (F : Pair (Entire (Ban ℂ S)) ℤ) : Prop where
  admissible : PV.Admissible (F.map (ArcCat.ofEntire ⊤))
  curvature : HasCurvature (Jensen.pot F.blocks.p) (Jensen.potMass F.blocks.p)

variable {F : Pair (Entire (Ban ℂ S)) ℤ}

theorem Charge.of_sector (h : Jensen.Sector F.blocks.p) : Charge F :=
  ⟨PV.admissible_of_entire F h,h.hasCurvature⟩

theorem Charge.of_regularity (h : PV.Regularity (F.map (ArcCat.ofEntire ⊤))) : Charge F :=
  ⟨h.toAdmissible, h.curvature_entire⟩

theorem Charge.of_hyp (h : PV.Hyp (F.map (ArcCat.ofEntire ⊤))) : Charge F :=
  .of_regularity h.bounds.toRegularity

open SharedCat
open scoped ENNReal

section
variable {C : Type*} [Category* C] [Abelian C] [LengthInf C]

def lengths (Q : Pair C ℤ) (j : ℤ) : ℝ≥0∞ :=
  elen (Q.complex.homology j)

/-- Finite total length and Euler number. -/
def Euler (Q : Pair C ℤ) (m : ℝ) : Prop :=
  (∑' j, lengths Q j) < ∞ ∧ m = ∑' j, (-1)^j * (lengths Q j).toReal

theorem Euler.transfer {Q R : Pair C ℤ} {m : ℝ} (h : Euler Q m)
    (e : ∀ j, Q.complex.homology j ≅ R.complex.homology j) :
    Euler R m := by
  have a : lengths Q = lengths R :=
    funext fun j => (LengthInf.std _).len_iso (e j)
  rwa [Euler, ← a]

end

variable {U : Opens ℂ} {g : ℂ → ℂ} (hg : Substitution U g)
  (i : Index) (D : Disk) (hD : D.set ⊆ U)

abbrev flow : Entire (Ban ℂ S) ⥤ (i.site S).RAb :=
  ArcCat.ofEntire ⊤ ⋙ ArcCat.pull hg.analytic ⋙ PV.sheaf i D hD

theorem flow_eq :
    flow (S := S) hg i D hD = (Hol.sub hD hg.analytic).cone _ ⋙ reader i D :=
  CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ f => by
    erw [eqToHom_refl,eqToHom_refl,Category.id_comp,Category.comp_id]
    exact (arcSub i hD hg.analytic f).symm)

theorem Charge.euler_flow (h : Charge F) :
    Euler (F.map (flow hg i D hD)) ((Jensen.potMass F.blocks.p).integral (countZeros g D)) := by
  rw [← PV.μ_of_entire]
  exact h.admissible.length_pull hg i D hD

theorem flow_pair (F : Pair (Entire (Ban ℂ S)) ℤ) :
    F.map (flow hg i D hD) = (F.map ((Hol.sub hD hg.analytic).cone _)).map (reader i D) := by
  have eq (M : Entire (Ban ℂ S) ⥤ (i.site S).RAb) [M.Additive] (e : flow hg i D hD = M) :
      F.map (flow hg i D hD) = F.map M := by
    subst M; rfl
  exact eq _ (flow_eq ..)

theorem Charge.euler (h : Charge F) :
    Euler ((F.map ((Hol.sub hD hg.analytic).cone _)).map (reader i D))
      ((Jensen.potMass F.blocks.p).integral (countZeros g D)) := by
  have e := h.euler_flow hg i D hD
  rw [flow_pair] at e
  exact e

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Lv
