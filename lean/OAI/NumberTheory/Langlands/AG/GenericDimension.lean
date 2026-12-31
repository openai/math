module

public import OAI.NumberTheory.Langlands.AG.DimensionDefs
public import OAI.NumberTheory.Langlands.AG.MorphismsDefs

import OAI.NumberTheory.Langlands.AG.Fibers
import OAI.NumberTheory.Langlands.AG.T0
import OAI.NumberTheory.Langlands.AG.Spectral

import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.FiniteType

/-! # Dimension and generic points on schemes over fields -/

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

open Space

variable {k : Type} [CommRing k] {K : CommAlgCat.{0} k}
variable {X Y : Space k} {f : Y ⟶ X} {g : X ⟶ Spec K}

lemma dim_generic [QuasiSober X.Pt] [IrreducibleSpace X.Pt] :
    (dimCl (genericPoint X.Pt) : WithBot ℕ∞) = dim X :=
  le_antisymm (dimCl_le_dim _) (dim_le_iff.mpr fun z =>
    WithBot.coe_le_coe.mpr (dimCl_le (genericPoint_specializes z)))

public lemma OpenImm.dim_eq (hf : OpenImm f) (hg : FiniteType g) (hK : IsField K)
    [IrreducibleSpace X.Pt] (hne : Nonempty Y.Pt) :
    dim Y = dim X := by
  have := hg.representable.scheme
  have := pt_quasiSober X
  refine le_antisymm (dim_le_of_inducing hf.pt.isInducing) ?_
  obtain ⟨z,hz⟩ := ((genericPoint_spec _).mem_open_set_iff hf.isOpen).mpr
    (by rw [Set.univ_inter]; exact Set.range_nonempty _)
  rw [← dim_generic, ← hz, hf.etale.fibersPureDim.dimCl_spec
    hf.etale.locallyFiniteExpansion hg.locallyFiniteType.locallyFiniteExpansion hK z]
  exact dimCl_le_dim _

/-- In equal dimensions, any point above a generic point is generic. -/
public lemma generic_pair (hg : FiniteType g) (hf : FiniteType (f ≫ g)) (hK : IsField K)
    [IrreducibleSpace X.Pt] [IrreducibleSpace Y.Pt] (hd : dim Y ≤ dim X) :
    ∃ (x : X.Pt) (y : Y.Pt),
      (∀ z, x ≤ z) ∧ (∀ z, y ≤ z) ∧ ∀ z, ptMap f z = x → z = y := by
  have := hg.representable.scheme
  have := hf.representable.scheme
  have := pt_quasiSober X
  have := pt_quasiSober Y
  refine ⟨_,_,genericPoint_specializes,genericPoint_specializes,fun z hz => ?_⟩
  have l := hf.locallyFiniteType.locallyFiniteExpansion
  have h := l.dimCl_add' hg.locallyFiniteType.locallyFiniteExpansion hK _ _ hz
  have e : dimCl (genericPoint Y.Pt) ≤ dimCl z := by
    rw [h]
    refine le_trans ?_ le_self_add
    rw [← WithBot.coe_le_coe, dim_generic, dim_generic]
    exact hd
  by_contra hne
  have hlt : genericPoint Y.Pt < z :=
    lt_of_le_of_ne (genericPoint_specializes z) (Ne.symm hne)
  exact (not_lt_of_ge ((dimCl_add_one_le hlt).trans e))
    ((ENat.lt_add_one_iff (l.dimCl_lt_top' hK z).ne).mpr le_rfl)

end OAI.NumberTheory.Langlands.AG
