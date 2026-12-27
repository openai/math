module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Filtered
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Entropy

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfBasic

/-!
# Length and filtered colimits

On reduced abelian sheaves:

* kernel when following a map by a cocone leg;
* image length of such a composite, for finite length source;
* length of filtered colimit along epis (some object of finite length).

We use the local section criterion and continuity of entropy
on directed unions.
-/

public section
noncomputable section
universe u v w

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open scoped ENNReal

namespace BSD.Probe
open SharedCat RAb
variable {P : Probe.{u}} {X : P.RAb} {J : Type w} [Category.{v} J] [IsFiltered J]
  [UnivLE.{v,u}] [UnivLE.{w,u}] {F : J ⥤ P.RAb} {C : Cocone F} {i : J}

lemma kernel_comp_colimit (hC : IsColimit C) (f : X ⟶ F.obj i) :
    kernelSubobject (f ≫ C.ι.app i) =
      ⨆ (j : J) (a : i ⟶ j), kernelSubobject (f ≫ F.map a) := by
  refine le_antisymm ?_ (iSup_le fun j => iSup_le fun a => ?_)
  · rw [← Subobject.part_le_iff, Subobject.part_kernel]
    intro U x hx
    have e : C.ι.app i (f x) = C.ι.app i 0 := by
      simpa using hx
    refine Part.of_loc _ ((isFilteredColimit hC).inj e |>.mono ?_)
    rintro V r ⟨j,a,eq⟩
    apply Subobject.part_mono (le_iSup₂_of_le j a le_rfl)
    rw [Subobject.part_kernel]
    simpa using eq
  · erw [← C.w a, ← Category.assoc]
    apply kernelSubobject_comp_le

lemma erk_comp_colimit (hC : IsColimit C) (f : X ⟶ F.obj i) (hX : elen X ≠ ∞) :
    erk (f ≫ C.ι.app i) = ⨅ (j : J) (a : i ⟶ j), erk (f ≫ F.map a) := by
  have dir : Directed (· ≤ ·) (fun j : Σ j, i ⟶ j => kernelSubobject (f ≫ F.map j.2)) := by
    rintro ⟨j,a⟩ ⟨j',a'⟩
    obtain ⟨k,b,b',eq⟩ := IsFiltered.span a a'
    refine ⟨⟨k,a ≫ b⟩, ?_, ?_⟩ <;> dsimp only
    · rw [F.map_comp, ← Category.assoc]; apply kernelSubobject_comp_le
    · rw [eq, F.map_comp, ← Category.assoc]; apply kernelSubobject_comp_le
  have sub {Y} (g : X ⟶ Y) : erk g = elen X - esize (kernelSubobject g) :=
    (ENNReal.cancel_of_ne (esize_ne_top _ hX)).eq_tsub_of_add_eq
      ((add_comm ..).trans (esize_kernel_add_erk g))
  have : Nonempty (Σ j, i ⟶ j) := ⟨⟨i,𝟙 i⟩⟩
  simp only [sub]
  rw [kernel_comp_colimit hC, iSup_sigma', esize_iSup _ dir, ENNReal.sub_iSup hX,
    iInf_sigma']

omit [UnivLE.{v,u}] [UnivLE.{w,u}] in
lemma epi_leg_of_epi (hC : IsColimit C)
    (he : ∀ {j} (a : i ⟶ j), Epi (F.map a)) : Epi (C.ι.app i) := by
  constructor
  intro Z f g h
  refine hC.hom_ext fun j => ?_
  have := he (IsFiltered.leftToMax i j)
  have eq : C.ι.app (IsFiltered.max i j) ≫ f = C.ι.app (IsFiltered.max i j) ≫ g := by
    erw [← cancel_epi (F.map (IsFiltered.leftToMax i j)), C.w_assoc, C.w_assoc]
    exact h
  erw [← C.w (IsFiltered.rightToMax i j), Category.assoc, Category.assoc, eq]

lemma elen_colimit_epi (hC : IsColimit C)
    (he : ∀ {i j} (a : i ⟶ j), Epi (F.map a)) (hf : ∃ i, elen (F.obj i) ≠ ∞) :
    elen C.pt = ⨅ j, elen (F.obj j) := by
  obtain ⟨i,hi⟩ := hf
  have epi (j : J) : Epi (C.ι.app j) := epi_leg_of_epi hC he
  refine le_antisymm (le_iInf fun j => by
    have z := elen_le_of_epi (C.ι.app j)
    exact z) ?_
  have eq := erk_comp_colimit hC (𝟙 (F.obj i)) hi
  simp only [Category.id_comp] at eq
  erw [← erk_of_epi (C.ι.app i), eq]
  exact le_iInf₂ fun j a => by
    rw [erk_of_epi]
    exact iInf_le _ j

end BSD.Probe

end OAI.NumberTheory.BirchSwinnertonDyer
