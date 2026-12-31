module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Agreement
import OAI.NumberTheory.Langlands.HilbRep.ModeDecomp

/-!
# A finite clef for covered modes
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve

variable {G : Type} [Group G] [TopologicalSpace G] {H : HilbRep (TimeGroup G)}

@[expose] public def Clef (H : HilbRep (TimeGroup G)) : Submodule ℂ H where
  carrier := {x | ∃ s : Set H, s.Finite ∧ ∀ W : Submodule ℂ H, s ⊆ W → x ∈ coveredModes H W}
  zero_mem' := ⟨_,Set.finite_empty,fun _ _ => Submodule.zero_mem _⟩
  add_mem' := by
    rintro _ _ ⟨s,f,a⟩ ⟨t,g,b⟩
    exact ⟨_,f.union g,fun W h => Submodule.add_mem _
      (a W (Set.subset_union_left.trans h)) (b W (Set.subset_union_right.trans h))⟩
  smul_mem' := by
    rintro c x ⟨s,f,a⟩
    exact ⟨s,f,fun W h => Submodule.smul_mem _ _ (a W h)⟩

namespace Clef

public lemma cover {ι : Type} [Finite ι] {u : ι → H} (a : ∀ i, u i ∈ Clef H) :
    ∃ s : Set H, s.Finite ∧ ∀ W : Submodule ℂ H, s ⊆ W → ∀ i, u i ∈ coveredModes H W := by
  choose s f h using a
  exact ⟨_,Set.finite_iUnion f,fun W k i => h i W ((Set.subset_iUnion _ i).trans k)⟩

public lemma dense (D : H.TimeDecomp) (h : H.Unitary) : Dense (Clef H : Set H) := by
  have fg (p) : (H.mode p).FG :=
    Module.Finite.iff_fg.mp (D.finiteDimensional_mode h p)
  refine Dense.mono (show (⨆ p, H.mode p) ≤ Clef H from ?_) D.denseModes
  refine iSup_le fun p => ?_
  obtain ⟨s,e⟩ := (fg p).sup (fg p.dual)
  intro x hx
  refine ⟨s,s.finite_toSet,fun W k => ?_⟩
  suffices H.mode p ≤ coveredModes H W from this hx
  have u : H.mode p ⊔ H.mode p.dual ≤ W := by
    rw [← e]
    exact Submodule.span_le.mpr k
  exact le_iSup₂_of_le p u le_sup_left

end Clef
end OAI.NumberTheory.Langlands.FundamentalCurve
