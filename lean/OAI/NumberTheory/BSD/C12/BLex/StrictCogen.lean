module
public import OAI.NumberTheory.BSD.C06.Lex.Cogen
public import OAI.NumberTheory.BSD.C03.Core
import OAI.NumberTheory.BSD.C06.LexCut.Detect

/-!
# Detecting strictness on a cogenerating family

Here strict means injective with torsion-free quotient; the
criterion works in any Stage.
-/

public section
namespace OAI.NumberTheory.BSD.LexMod.Hom

open ShaFiniteness Stage Function AG

variable {C : Stage} {S : LexChart}
variable {I : Type*} {F G : LexMod S C} {V : S.Obj}

theorem mem_range_of_cogen (t : F.Hom G) (ht : ∀ V, Injective (t.app V))
    {U : I → S.Obj} (h : Cogen U)
    {y : G.obj V} (hy : ∀ i a, G.map V (U i) a y ∈ (t.app (U i)).range) :
    y ∈ (t.app V).range := by
  exact (t.range ht).mem_of_cogen h V hy

theorem strict_mono_of_cogen (t : F.Hom G)
    {U : I → S.Obj} (h : Cogen U)
    (ht : ∀ i, Injective (t.app (U i)) ∧ TF (t.app (U i)).range.quot)
    (V : S.Obj) :
    Injective (t.app V) ∧ TF (t.app V).range.quot := by
  have hmono : ∀ V, Injective (t.app V) :=
    ker_eq_bot.mp (Cut.eq_of_cogen h fun i => Obj.Hom.ker_eq_bot.mpr (ht i).1)
  refine ⟨hmono V, ?_⟩
  intro K hK
  refine bot_unique fun x hx => Obj.Cut.mem_bot.mpr ?_
  obtain ⟨y,rfl⟩ := (t.app V).range.proj_surjective x
  rw [Obj.Cut.proj_eq_zero]
  refine t.mem_range_of_cogen hmono h (fun i a => ?_)
  rw [← Obj.Cut.proj_eq_zero]
  have hle : (G.map V (U i) a).map (t.app V).range ≤ (t.app (U i)).range := by
    refine Obj.Hom.map_le.mpr fun z hz => ?_
    obtain ⟨u,rfl⟩ := Obj.Hom.mem_range.mp hz
    exact Obj.Hom.mem_range.mpr ⟨_, t.naturality_apply _ _ _ _⟩
  exact (ht i).2.zero_of_mem ((G.map V (U i) a).quotMap _ _ hle) K hK hx

end OAI.NumberTheory.BSD.LexMod.Hom
