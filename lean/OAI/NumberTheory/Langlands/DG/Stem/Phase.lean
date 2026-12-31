module

public import OAI.NumberTheory.Langlands.DG.Stem.Stable

/-!
# Germ exactness
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG.Stem

open CategoryTheory DGCat Filter


open scoped ZeroObject

variable {I : Type} {l : Filter I} {C : I → DGCat.{0}} [∀ i, Stable (C i)]
variable {X Y Z : (Stem l C).Obj}

lemma tri_year {f : X ⟶ Y} {g : Y ⟶ Z} (t : (Stem l C).triCat.tri f g) :
    ∀ᶠ i in l, (C i).triCat.tri (year f i) (year g i) := by
  obtain ⟨f,rfl⟩ := out_surj _ _ f
  obtain ⟨W,u,v⟩ := (pi C).triCat.cone f
  let U := (project l C).obj W
  let k : Y ⟶ U := out u
  have w : (Stem l C).triCat.tri (out f) k := (project l C).exact v
  obtain ⟨e,p⟩ := w.cone_iso t
  rw [← p]
  have y : ∀ᶠ i in l, (C i).triCat.tri (year (out f) i) (year k i) := by
    change ∀ᶠ i in l, (C i).triCat.tri (year (out f) i) (year (out (Y := U) u) i)
    filter_upwards [year_out f,year_out (Y := U) u] with i a b
    rw [a,b]
    exact (piProj C i).exact v
  filter_upwards [y,iso_year (f := e.hom),year_comp k e.hom] with i h iso c
  rw [c]
  refine TriCat.tri.of_iso (C := (C i).triCat) h (Iso.refl _) (Iso.refl _) (asIso (year e.hom i)) ?_ ?_
  · simp
  · exact (Category.id_comp _).symm

lemma ext_year (t : (Stem l C).triCat.ext X Y Z) :
    ∀ᶠ i in l, (C i).triCat.ext (X i) (Y i) (Z i) := by
  obtain ⟨_,_,t⟩ := t
  exact (tri_year t).mono fun _ h => h.ext

lemma susp_year (t : (Stem l C).triCat.susp X Y) :
    ∀ᶠ i in l, (C i).triCat.susp (X i) (Y i) := by
  have z := (zero_iff _).mp (Limits.isZero_zero (Stem l C).Obj)
  exact ((ext_year t.ext).and z).mono fun _ h => h.1.susp h.2

end OAI.NumberTheory.Langlands.DG.Stem
