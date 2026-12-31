module

public import OAI.NumberTheory.Langlands.DG.Stem.Fields
public import OAI.NumberTheory.Langlands.DG.DGCat.PiStable
public import OAI.NumberTheory.Langlands.Fractions.DGFractions

/-!
# Stability and localization
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG.Stem

open CategoryTheory DGCat Filter


variable {I : Type} {l : Filter I} {C : I → DGCat.{0}}

def shift {X : (pi C).Obj} {n} (l : Filter I) (v : (pi C).Shift X n) :
    (Stem l C).Shift ((project l C).obj X) n where
  obj := (project l C).obj v.obj
  to_ := (project l C).map v.to_
  from_ := (project l C).map v.from_
  to_deg := (project l C).map.deg v.to_deg
  from_deg := (project l C).map.deg v.from_deg
  d_to := by rw [Chain.d,v.d_to,map_zero]
  left_inv := by rw [← Strict.map_comp,v.left_inv,Strict.map_id]
  right_inv := by rw [← Strict.map_comp,v.right_inv,Strict.map_id]

variable (l C) [∀ i, Stable (C i)]

omit [∀ i, Stable (C i)] in
lemma project_onto : Function.Surjective (project l C).obj := fun X => ⟨tuple X,rfl⟩

instance : Stable (Stem l C) where
  zero := by
    obtain ⟨X,h⟩ := Stable.zero (C := pi C)
    exact ⟨(project l C).obj X,by rw [← Strict.map_id,h,map_zero]⟩
  cone {X Y} f := by
    obtain ⟨X,rfl⟩ := project_onto l C X
    obtain ⟨Y,rfl⟩ := project_onto l C Y
    have z : Function.Surjective (@Strict.zmap _ _ (project l C) X Y) :=
      GermFamily.send_zmap_surjective ⟨I,l,C⟩ X Y
    obtain ⟨f,rfl⟩ := z f
    exact ⟨(project l C).cone ((pi C).cone f)⟩
  shift X n := ⟨shift l ((pi C).shift (tuple X) n)⟩

lemma project_verdier [RoofLaw] :
    IsVerdier (fun X : (pi C).Obj => ∀ᶠ i in l, Limits.IsZero (X i)) (project l C).enh := by
  apply Fractions.isVerdier
  rw [Strict.enh_h]
  refine HasRoofs.fractions (A := (pi C).triCat) (B := (Stem l C).triCat) ?_
    (by rw [← Strict.enh_h]; exact (project l C).enh.exact)
    (fun X => zero_iff _) ⟨fun X => ⟨tuple X,⟨Iso.refl _⟩⟩⟩
  intro X Y f
  obtain ⟨g,h⟩ := out_surj _ _ f
  refine ⟨X,𝟙 X,g,inferInstance,?_⟩
  rw [CategoryTheory.Functor.map_id,Category.id_comp]
  exact h.symm

end OAI.NumberTheory.Langlands.DG.Stem
