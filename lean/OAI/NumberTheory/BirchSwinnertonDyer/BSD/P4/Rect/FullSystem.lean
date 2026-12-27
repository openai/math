module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sharp.Posts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Steady
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.FaceLimit.Omit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.FaceLimit.ReduceBase
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Valid.ExposureBounds


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category
namespace BSD.P4.Rect
open SharedCat P3.Stars

universe v
variable {p : Cfg} {C : Type*} [Category.{v} C] [Abelian C] {X : Raw p C}

section Push

variable {W X' Y Z A : C}
  {f : W ⟶ X'} {g : X' ⟶ A} {i : W ⟶ Y} {j : X' ⟶ Z} {k : Y ⟶ Z} {l : Z ⟶ A}

lemma push_SES (s : IsPushout f i j k) (h : IsSES f g)
    (hk : k ≫ l = 0) (hj : j ≫ l = g) : IsSES k l := by
  have := h.mono
  have := h.epi
  have := epi_of_epi_fac hj
  refine ⟨?_, ?_, this⟩
  · refine .of_isCokernel hk (CokernelCofork.IsColimit.ofπ' _ _ (fun {B} m e => ?_))
    have e' : f ≫ j ≫ m = 0 := by rw [s.w_assoc, e, comp_zero]
    refine ⟨h.desc _ e', s.hom_ext ?_ ?_⟩
    · rw [← assoc, hj, h.g_desc]
    · rw [← assoc, hk, zero_comp, e]
  · exact MorphismProperty.of_isPushout (P := MorphismProperty.monomorphisms C) s.flip h.mono

lemma push_of_SES (h : IsSES f g) (t : IsSES k l)
    (hf : f ≫ j = i ≫ k) (hj : j ≫ l = g) :
    IsPushout f i j k := by
  let L := pushout.desc (f := f) (g := i) g 0 (by rw [h.zero, comp_zero])
  have u := push_SES (.of_hasPushout f i) h (l := L)
    (pushout.inr_desc ..) (pushout.inl_desc ..)
  let m := pushout.desc j k hf
  have : IsIso m := by
    refine u.isIso_middle t (𝟙 _) m (𝟙 _) ?_ ?_
    · simp [m]
    · ext <;> simp [m, L, hj, t.zero]
  exact (IsPushout.of_hasPushout f i).of_iso (.refl _) (.refl _) (.refl _) (asIso m)
    (by simp) (by simp) (by simp [m]) (by simp [m])
end Push

namespace Valid
variable [fl : Flooring p] (x : Valid X)

/-- Full residues. -/
abbrev F := pushout x.KR x.KΓ
abbrev RF : x.R ⟶ x.F := pushout.inl x.KR x.KΓ
abbrev ΓF : x.Γ.diagram ⟶ x.F := pushout.inr x.KR x.KΓ
def FA : x.F ⟶ x.A := pushout.desc x.RA 0 (by rw [x.KR_RA_ses.zero, comp_zero])
def FZ : x.F ⟶ x.Z.diagram := pushout.desc 0 x.ΓZ (by rw [comp_zero, x.Γ_ses.zero])

@[reassoc] lemma RF_FA : x.RF ≫ x.FA = x.RA := pushout.inl_desc ..
@[reassoc] lemma ΓF_FZ : x.ΓF ≫ x.FZ = x.ΓZ := pushout.inr_desc ..

lemma F_square : IsPushout x.KR x.KΓ x.RF x.ΓF := .of_hasPushout ..
lemma R_F_Z : IsSES x.RF x.FZ :=
  push_SES x.F_square.flip x.Γ_ses (pushout.inl_desc ..) x.ΓF_FZ
lemma Γ_F_A : IsSES x.ΓF x.FA :=
  push_SES x.F_square x.KR_RA_ses (pushout.inr_desc ..) x.RF_FA

end Valid

open Sharp
attribute [local instance] Abelian.hasFiniteBiproducts
variable {A : Set ℝ}

/-- Restrict to the relevant block to get coface concentration of
formal faces. -/
lemma cofaces_limit [HasLimitsOfSize.{0, 0} C] [AB5StarOfSize.{0, 0} C]
    {U : p.Plays ⥤ C} (F : FaceLimit U)
    (u : Subdivision U)
    (v : Stable (p.block A U) (subbase A) p.span p.bw) :
    Cofaces F.diagram A := by
  let H := FaceLimit.chosen v.stage.domain v.regular.subdiv
  intro D J hne hd hD hJ i hi
  let m := Functor.whiskerLeft (attachTo D J) (F.reduceHom (p.patch_ok A) H)
  have e (s) : IsIso (m.app s) := F.isIso_reduceHom_app _ H
    v.stage.domain p.stage.domain u ((attachTo D J).obj s) (by
      change ↑(D ∪ s.val) ⊆ A
      rw [Finset.coe_union]
      exact Set.union_subset hD ((Finset.coe_subset.mpr s.property).trans hJ))
  have := NatIso.isIso_of_isIso_app m
  exact (H.cube_exact v D J hne hd hD hJ i hi).of_iso
    ((cubeFr J).cochainFunctor.mapIso (asIso m)).symm

end BSD.P4.Rect

end OAI.NumberTheory.BirchSwinnertonDyer
