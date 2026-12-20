module

public import OAI.NumberTheory.Transcendence.Geo.Smooth.Dimension
public import Mathlib.AlgebraicGeometry.Artinian

/-!
# Dimension lemmas
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Mu

open _root_.AlgebraicGeometry CategoryTheory

open Order

namespace Dim

variable {k : Type} [Field k] {X Y : Scheme.{0}}

lemma sub (i : X ⟶ Y) [IsPreimmersion i] : krullDim X ≤ krullDim Y :=
  krullDim_le_of_strictMono i i.strictMono_of_isPreimmersion

lemma open_eq [IrreducibleSpace Y] (s : Y ⟶ Sp k) [LocallyOfFiniteType s]
    (i : X ⟶ Y) [IsOpenImmersion i] [Nonempty X] : krullDim X = krullDim Y := by
  refine (sub i).antisymm ?_
  obtain ⟨x,hx⟩ := (genericPoint_specializes (i (Classical.ofNonempty : X))).mem_open
    i.opensRange.isOpen (Set.mem_range_self _)
  rw [← Scheme.topologicalKrullDim_eq Y,
    Scheme.dim_eq_height (x := genericPoint Y) genericPoint_specializes,
    ← hx,s.height_eq_of_isOpenImmersion i]
  exact height_le_krullDim _

lemma drop [IrreducibleSpace Y] {n : ℕ∞}
    (dim : krullDim Y ≤ (n : WithBot ℕ∞) + 1)
    (i : X ⟶ Y) [IsPreimmersion i] (o : genericPoint Y ∉ Set.range i) :
    krullDim X ≤ (n : WithBot ℕ∞) := by
  rw [krullDim_eq_iSup_height]
  refine iSup_le fun x => WithBot.coe_le_coe.mpr ?_
  refine (height_le_height_apply_of_strictMono i i.strictMono_of_isPreimmersion x).trans ?_
  have h : i x < genericPoint Y :=
    lt_of_le_not_ge (show i x ≤ genericPoint Y from genericPoint_specializes _) (fun e => o ⟨x,((genericPoint_specializes _).antisymm e).eq.symm⟩)
  exact (ENat.add_le_add_iff_right (by simp)).mp
    ((height_add_one_le h).trans (WithBot.coe_le_coe.mp ((height_le_krullDim _).trans dim)))

lemma finite [AlgebraicGeometry.IsNoetherian X] (h : krullDim X ≤ 0) : Finite X := by
  have : IsLocallyArtinian X := .of_topologicalKrullDim_le_zero
    (by rwa [Scheme.topologicalKrullDim_eq])
  have : IsArtinianScheme X := { }
  infer_instance

lemma birational [IrreducibleSpace X] [IrreducibleSpace Y]
    (s : Y ⟶ Sp k) [LocallyOfFiniteType s]
    (f : X ⟶ Y) [LocallyOfFiniteType f] (U : Y.Opens)
    (ne : (U : Set Y).Nonempty) [IsIso (f ∣_ U)] :
    krullDim X = krullDim Y := by
  let i := inv (f ∣_ U) ≫ (f ⁻¹ᵁ U).ι
  have : Nonempty U.toScheme := ne.to_subtype
  exact (open_eq (f ≫ s) i).symm.trans (open_eq s U.ι)

end Dim
end OAI.AlgebraicGeometry.FunctionFieldBSD.Mu
