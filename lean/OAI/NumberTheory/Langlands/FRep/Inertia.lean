module

public import OAI.NumberTheory.Langlands.Reconstruct
public import OAI.NumberTheory.Langlands.FRep.TensorGenerated.Defs
import OAI.NumberTheory.Langlands.FRep.TensorGeneratedBasic
import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Inertia index bounds
-/

@[expose] public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FRep

open WeilDegree

variable {k W W' : Type} [Field k]
  [Group W] [TopologicalSpace W] [WeilDegree W]
  [Group W'] [TopologicalSpace W'] [WeilDegree W']
  {X Y : FRep k W}

abbrev inertiaKer (X : FRep k W) := (X.ρ.comp (inertia W).subtype).ker

lemma OpenKer.finite_inertia_quot (hx : X.OpenKer) : Finite (inertia W ⧸ X.inertiaKer) :=
  Subgroup.quotient_finite_of_isOpen _ (hx.preimage continuous_subtype_val)

lemma OpenKer.inertiaIndex_pos (hx : X.OpenKer) : 0 < X.inertiaIndex := by
  let := hx.finite_inertia_quot
  exact Nat.card_pos (α := inertia W ⧸ X.inertiaKer)

lemma TensorGenerated.inertiaIndex_dvd (h : X.TensorGenerated Y) :
    Y.inertiaIndex ∣ X.inertiaIndex :=
  Subgroup.index_dvd_of_le (show X.inertiaKer ≤ Y.inertiaKer from fun g => h.ker_le (x := g.val))

lemma Iso.inertiaIndex (h : X.Iso Y) : X.inertiaIndex = Y.inertiaIndex :=
  Nat.dvd_antisymm h.symm.tensorGenerated.inertiaIndex_dvd h.tensorGenerated.inertiaIndex_dvd

lemma inertiaIndex_comp_dvd (X : FRep k W) {f : W' →* W} (hf : Compatible f) :
    (X.comp f).inertiaIndex ∣ X.inertiaIndex := by
  let r : inertia W' →* inertia W :=
    (f.comp (inertia W').subtype).codRestrict _ fun g => hf.inertia_iff.mpr g.property
  change (X.inertiaKer.comap r).index ∣ X.inertiaKer.index
  rw [Subgroup.index_comap]
  exact Subgroup.relIndex_dvd_index_of_normal _ _

lemma inertiaIndex_one (h : ∀ g, deg g = 0 → X.ρ g = 1) : X.inertiaIndex = 1 := by
  have htop : X.inertiaKer = ⊤ := top_unique fun g _ => h g.val g.property
  exact Subgroup.index_eq_one.mpr htop

end OAI.NumberTheory.Langlands.FRep
