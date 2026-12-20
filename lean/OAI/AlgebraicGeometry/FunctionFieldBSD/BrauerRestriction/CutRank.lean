module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.BrauerRestriction.GenericRank
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Cut
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.SheafMap

/-!
# Rank one from extension off a Cartier divisor

A decomposable section of a tensor over an effective Cartier divisor
extends by appropriate H¹ vanishing. It still has rank ≤ 1 by appropriate
H⁰ vanishing on the tensor square, testing 2×2 minors.
-/

public section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

variable {X Y : Scheme.{0}} {f : Y ⟶ X}
  {i j : Type} [Fintype i] [DecidableEq i] [Fintype j] [DecidableEq j]
  {L : X.Line} {a : X.Raw}

namespace AlgebraicGeometry.Scheme.TB.Neutral

variable {P : X.TB i}

lemma reg_eq_zero_cut (h : P.Neutral)
    (hf : f.IsHypersurface a) (ha : L.Reg a) (hn : ∀ x, a x ∈ nonZeroDivisors _)
    (van : Subsingleton ((P.sheaf.twist L⁻¹).H 0))
    {v} (hv : P.Reg v) (r : f.r0 ∘ v = 0) : v = 0 := by
  have := hf.closed
  have inj := (hf.shortExact_cut_vb ha hn h.vb (h.isBC_pull f)).injective_closed_sections van
  obtain ⟨s, rfl⟩ := h.reg_iff_vec.mp hv
  have e : s = 0 := by
    apply inj
    apply (h.pull f).vec_injective
    rw [h.vec_pull, r, map_zero, map_zero]
  rw [e, map_zero]

lemma lift_vec_cut (h : P.Neutral)
    (hf : f.IsHypersurface a) (ha : L.Reg a) (hn : ∀ x, a x ∈ nonZeroDivisors _)
    (van : Subsingleton ((P.sheaf.twist L⁻¹).H 1))
    {v} (hv : (P.pull f).Reg v) : ∃ s, f.r0 ∘ P.vec s = v := by
  have := hf.closed
  have surj := (hf.shortExact_cut_vb ha hn h.vb (h.isBC_pull f)).surjective_closed_sections van
  obtain ⟨t, rfl⟩ := (h.pull f).reg_iff_vec.mp hv
  obtain ⟨s, rfl⟩ := surj t
  exact ⟨s, (h.vec_pull f s).symm⟩

end AlgebraicGeometry.Scheme.TB.Neutral

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Slab

lemma genericLine_cut [IsIntegral X] {A : X.TB i} {B : X.TB j} {g : X.Gerb}
    (hA : A.Charge g) (h : (A.tensor B).Neutral)
    (hf : f.IsHypersurface a) (ha : L.Reg a) (hn : ∀ x, a x ∈ nonZeroDivisors _)
    (van : Subsingleton (((A.tensor B).sheaf.twist L⁻¹).H 1))
    (van' : Subsingleton ((((A.tensor B).tensor (A.tensor B)).sheaf.twist L⁻¹).H 0))
    {v} (hv : ((A.tensor B).pull f).Reg v) (hne : v ≠ 0) (hm : minors v = 0) :
    g.GenericLine := by
  obtain ⟨s, rfl⟩ := h.lift_vec_cut hf ha hn van hv
  apply genericLine_of_minors hA h (s := s)
  · intro e
    exact hne (by rw [e, map_zero, Matrix.vmap_zero])
  · apply (h.tensor h).reg_eq_zero_cut hf ha hn van' (reg_minors (h.reg_vec s))
    rw [comp_minors, hm]

end OAI.AlgebraicGeometry.FunctionFieldBSD.Slab
