module

public import OAI.NumberTheory.Langlands.IsAbelian
import OAI.NumberTheory.Langlands.AcToCategory
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Abelian.FreydMitchell

/-!
# Existence of coordinates

Given abelianness as an intrinsic property (`Ac.IsAbelian`), Mathlib's
Freyd-Mitchell theorem gives exact faithful coordinates; that is, there
is `Abel C`.
-/

namespace OAI.NumberTheory.Langlands

open CategoryTheory Limits

universe u
variable {C : Ac.{u}} {R : Type u} [Ring R]

noncomputable def model (F : C ⥤ ModuleCat.{u} R) [F.Additive] : ModelA C where
  El X := F.obj X
  act f := (F.map f.cat).hom.toAddMonoidHom
  act_aid {X} x := ConcreteCategory.congr_hom (F.map_id X) x
  act_seq f g x := ConcreteCategory.congr_hom (F.map_comp f.cat g.cat) x
  act_add f g x := ConcreteCategory.congr_hom (F.map_add (f := f.cat) (g := g.cat)) x

public theorem Ac.IsAbelian.nonempty_abel (h : C.IsAbelian) : Nonempty (Abel C) := by
  let := h.abelian
  obtain ⟨R, _, F, _, _, _, _⟩ := Abelian.freyd_mitchell C
  have : F.Additive := F.additive_of_preserves_binary_products
  refine ⟨model F, ?_, ?_, ?_, ?_⟩
  · intro X Y f g he
    exact F.map_injective (ModuleCat.hom_ext (LinearMap.ext he :
      (F.map f.cat).hom = (F.map g.cat).hom))
  · intro X Y f
    obtain ⟨K, k, hk⟩ := h.kernel f
    have := Mor.mono_cat.mpr hk.cancel
    refine ⟨K, k, (ModuleCat.mono_iff_injective (F.map k.cat)).mp inferInstance, ?_⟩
    let S := ShortComplex.mk k.cat f.cat hk.zero
    have hs := S.exact_of_f_is_kernel hk.isLimit
    exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (hs.map F)
  · intro X Y f
    obtain ⟨Q, q, hq⟩ := h.cokernel f
    have := Mor.epi_cat.mpr hq.cancel
    refine ⟨Q, q, (ModuleCat.epi_iff_surjective (F.map q.cat)).mp inferInstance, ?_⟩
    let S := ShortComplex.mk f.cat q.cat hq.zero
    have hs := S.exact_of_g_is_cokernel hq.isColimit
    exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (hs.map F)
  · intro X Y f hf
    have := (ModuleCat.mono_iff_injective (F.map f.cat)).mpr hf.1
    have := (ModuleCat.epi_iff_surjective (F.map f.cat)).mpr hf.2
    have := isIso_of_mono_of_epi (F.map f.cat)
    exact (isIso_of_reflects_iso f.cat F).out

/-- Choose exact faithful coordinates. -/
@[instance_reducible, expose]
public noncomputable def Ac.IsAbelian.abel (h : C.IsAbelian) : Abel C :=
  Classical.choice h.nonempty_abel

end OAI.NumberTheory.Langlands
