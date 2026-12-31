module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco.Family.GlobalSections
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.GammaDense

/-! # Global harmonic sections under dense equivalence -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco.Family

open Sites CategoryTheory

variable {k : Type} [Field k] [Points k] {D E : Display k}
variable {U : Family D} {V : Family E}
variable {F : DisplayMap E D}

omit [Points k] in
theorem restrict_eq_of_dec (he : ∀ X, U.dec (F.obj X) = V.dec X) :
    U.restrict F = V := by
  have aux (A B : Family E) (h : A.dec = B.dec) : A = B := by
    cases A; cases B; cases h; rfl
  exact aux _ _ (funext he)

variable [IsSite D] [IsSiteMap U.displayMap]

theorem isSheaf_O [HaveOmega k] :
    Presheaf.IsSheaf D.J U.O :=
  ((U.displayMap.restrictSheaf _).obj ⟨_,isSheaf_omega k⟩).property

theorem small_locally {X} {x : ℕ → (U.dec X).O}
    (h : Locally X (fun Y f => (U.dec Y).Small (fun n => (U.hom f).omap (x n)))) :
    (U.dec X).Small x := by
  apply small_local
  refine h.map U.displayMap (fun Y f hf Z g => ?_)
  change (obj Z).Small (fun n => (Ω k).map (g ≫ U.displayMap.map f).op (x n))
  simp only [op_comp, Functor.map_comp]
  exact hf.map (arrow_hom g)

theorem globalSmall_dense [IsDense F] {x : ℕ → Γₘ U.O}
    (h : ∀ Y, (U.dec (F.obj Y)).Small (fun n => (x n).app (F.obj Y))) :
    U.GlobalSmall x := by
  intro X
  apply small_locally
  refine (F.hit X).mono ?_
  rintro _ _ ⟨Y,g,f,rfl⟩
  convert (h Y).map (U.hom g) using 1
  exact funext fun n => ((x n).natural (g ≫ f)).trans ((x n).natural g).symm

theorem Mapping.gpull_small_iff [IsDense F] (h : U.Mapping V F)
    (he : ∀ X, U.dec (F.obj X) = V.dec X) {x : ℕ → Γₘ U.O} :
    V.GlobalSmall (fun n => h.gpull (x n)) ↔ U.GlobalSmall x := by
  refine ⟨?_, h.gpull_small⟩
  have eq := restrict_eq_of_dec he
  subst V
  intro hx
  refine globalSmall_dense (F := F) (fun Y => ?_)
  have hs : (U.dec (F.obj Y)).Small
      (fun n => (U.dec (F.obj Y)).hom_id.omap ((x n).app _)) := hx Y
  simpa using hs

theorem Mapping.gpull_bijective [IsSite E] [IsDense F] [HaveOmega k] (h : U.Mapping V F)
    (he : ∀ X, U.dec (F.obj X) = V.dec X) :
    Function.Bijective h.gpull := by
  refine (Γₘ.map_bijective h.pull ?_).comp (Γₘ.res_bijective F isSheaf_O)
  have eq := restrict_eq_of_dec he
  subst V
  intro X
  change Function.Bijective (U.dec (F.obj X)).hom_id.omap
  convert Function.bijective_id using 1
  exact funext (omap_id _)

end OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco.Family
