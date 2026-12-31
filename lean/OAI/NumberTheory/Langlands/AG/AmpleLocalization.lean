module

public import OAI.NumberTheory.Langlands.AG.ExtensionAPI
public import OAI.NumberTheory.Langlands.AG.QC.Sec.FunctionLocus

import Mathlib.GroupTheory.MonoidLocalization.Maps

/-!
# Localization of functions
-/

public section

open CategoryTheory Function

namespace OAI.NumberTheory.Langlands.AG

open Submonoid

lemma bijective_locus_comp
    {A B C D : Type*} [CommMonoid A] [CommMonoid B] [CommMonoid C] [CommMonoid D]
    (f : A →* B) (g : C →* D) (i : A →* C) (j : B →* D)
    (h : ∀ x, j (f x) = g (i x)) (hi : Bijective i)
    {x : A} (hf : (powers x).IsLocalizationMap f) (hg : (powers (i x)).IsLocalizationMap g) :
    Bijective j := by
  let e := MulEquiv.ofBijective i hi
  have he : (powers x).map e.toMonoidHom = powers (i x) := map_powers _ _
  let F : LocalizationMap (powers x) B := ⟨f, hf⟩
  let G : LocalizationMap (powers (i x)) D := ⟨g, hg⟩
  let E := F.mulEquivOfMulEquiv G he
  have : j = E.toMonoidHom := by
    apply F.epic_of_localizationMap
    apply MonoidHom.ext
    exact fun y => (h y).trans (F.mulEquivOfMulEquiv_eq (k := G) he y).symm
  rw [this]
  exact E.bijective

open Space

namespace QC.Sec

variable {k : Type} [CommRing k] {X Y : Space k}

lemma pullAlgHom_localization [ExtensionAPI] [QcqsScheme X]
    (s : (unit X).Sec) {j : Y ⟶ X} (hj : OpenImm j)
    (hr : Set.range (ptMap j) = s.nonvanishing) :
    (powers s).IsLocalizationMap (pullAlgHom j) where
  map_units := by
    rintro ⟨_, n, rfl⟩
    dsimp only
    rw [map_pow]
    exact ((s.isUnit_pullAlgHom j).mpr hr.le).pow n
  surj u := by
    obtain ⟨n, v, hv⟩ := (ExtensionAPI.extend_function s hj hr (M := unit X) u).exists
    refine ⟨(v, ⟨s ^ n, n, rfl⟩), ?_⟩
    rw [mul_comm]
    exact hv.symm
  exists_of_eq := by
    intro x y h
    have h0 : pullAlgHom j (x - y) = 0 := by rw [map_sub, h, sub_self]
    obtain ⟨n, hn⟩ := (ExtensionAPI.kill_function s hj hr (v := x - y) h0).exists
    refine ⟨⟨s ^ n, n, rfl⟩, ?_⟩
    rw [← sub_eq_zero, ← mul_sub]
    exact hn

end QC.Sec

open QC

lemma bijective_pull_away [ExtensionAPI] {k : Type} [CommRing k]
    {X Y U V : Space k} [QcqsScheme X] [QcqsScheme Y]
    {f : X ⟶ Y} (h : Bijective (Sec.pullAlgHom f))
    (s : (unit Y).Sec) {i : U ⟶ X} {j : V ⟶ Y} {g : U ⟶ V} (e : i ≫ f = g ≫ j)
    (hi : OpenImm i) (hj : OpenImm j)
    (hr : Set.range (ptMap j) = s.nonvanishing)
    (hr' : Set.range (ptMap i) = ptMap f ⁻¹' s.nonvanishing) :
    Bijective (Sec.pullAlgHom g) :=
  bijective_locus_comp (Sec.pullAlgHom j).toMonoidHom
    (Sec.pullAlgHom i).toMonoidHom (Sec.pullAlgHom f).toMonoidHom
    (Sec.pullAlgHom g).toMonoidHom
    (fun x => congrArg (fun p => Sec.pullAlgHom p x) e.symm) h
    (s.pullAlgHom_localization hj hr)
    (Sec.pullAlgHom_localization (Sec.pullAlgHom f s) hi
      (hr'.trans (s.nonvanishing_pullAlgHom f).symm))

end OAI.NumberTheory.Langlands.AG
