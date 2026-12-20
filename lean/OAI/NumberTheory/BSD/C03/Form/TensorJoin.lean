module

public import OAI.NumberTheory.BSD.C03.Form.Tensor
public import OAI.NumberTheory.BSD.C03.Form.Join
public import OAI.NumberTheory.BSD.Cat.Grid.CutDefs
import OAI.NumberTheory.BSD.Cat.Grid.CutFlat
import OAI.NumberTheory.BSD.C03.TensorMaps

/-!
# Tensor compatibility of observation and lattice operations

First use right exactness to see that observation at an upper bound
preserves tensors (`Bundle.observe_tens`). Then apply this to meets
and joins. For meets, use flatness of bundles.
-/

noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj

namespace OAI.NumberTheory.BSD.AC

variable {A : AC} [A.Tensor]

namespace Bundle

variable {B D : A.Bundle} {L : A.Form B.fiber} {M : A.Form D.fiber}

/-- Bound the tensor by the ambient bundle form. -/
public theorem tens_le_form (hL : L ≤ B.form) (hM : M ≤ D.form) :
    L.tens M ≤ (B ⊗ᵦ D).form := by
  have h := (B.lower L hL ⊗ₕᵦ D.lower M hM).formIntegral
  rw [Hom.tens_fiber, lower_fiber, lower_fiber] at h
  change (L.tens M).Integral _ (B.fiber.id ⊗ₕ D.fiber.id) at h
  rw [Obj.id_tens_id] at h
  exact h

public theorem observe_tens (hL : L ≤ B.form) (hM : M ≤ D.form) :
    (B ⊗ᵦ D).observe (L.tens M) = B.observe L ⊗ₛ D.observe M := by
  have k := (B.lower L hL ⊗ₕᵦ D.lower M hM).observe_eq_range (.refl _) (by
    rw [Hom.tens_fiber, lower_fiber, lower_fiber]
    exact Obj.id_tens_id _ _)
  rw [Form.transport_refl, Hom.tens_obj, Obj.Hom.range_tens, range_lower, range_lower] at k
  exact k

public theorem generic_tens_eq_top (U : B.obj.Cut) (V : D.obj.Cut)
    (hU : B.generic U = ⊤) (hV : D.generic V = ⊤) :
    (B ⊗ᵦ D).generic (U ⊗ₛ V) = ⊤ := by
  have h := (B ⊗ᵦ D).generic_observe (tens_le_form (B.reflect_le U hU) (D.reflect_le V hV))
  rwa [observe_tens (B.reflect_le ..) (D.reflect_le ..), observe_reflect, observe_reflect] at h

public theorem reflect_tens (U : B.obj.Cut) (V : D.obj.Cut)
    (hU : B.generic U = ⊤) (hV : D.generic V = ⊤) :
    (B ⊗ᵦ D).reflect (U ⊗ₛ V) (generic_tens_eq_top U V hU hV) =
      (B.reflect U hU).tens (D.reflect V hV) := by
  rw [← observe_inj ((B ⊗ᵦ D).reflect_le ..) (tens_le_form (B.reflect_le ..) (D.reflect_le ..)),
      observe_tens (B.reflect_le ..) (D.reflect_le ..), observe_reflect, observe_reflect,
      observe_reflect]

private theorem observe_flat (U : B.obj.Cut) : U.sub.Flat :=
  Tensor.flat (B.free.sub U)

variable {L' : A.Form B.fiber} {M' : A.Form D.fiber}

private theorem join_tens_aux (hL : L ≤ B.form) (hL' : L' ≤ B.form) (hM : M ≤ D.form) :
    (L.join L').tens M = (L.tens M).join (L'.tens M) := by
  rw [← observe_inj (B := B ⊗ᵦ D) (tens_le_form (Form.join_le hL hL') hM)
    (Form.join_le (tens_le_form hL hM) (tens_le_form hL' hM)),
    observe_join (B := B ⊗ᵦ D) (tens_le_form hL hM) (tens_le_form hL' hM),
    observe_tens (Form.join_le hL hL') hM, observe_tens hL hM, observe_tens hL' hM,
    observe_join hL hL']
  exact Cut.sup_tens ..

omit [A.Tensor] in
private theorem lower_meet (hL : L ≤ B.form) (hL' : L' ≤ B.form) : L.meet L' ≤ B.form :=
  (Form.Close.meet_le_left ⟨_,hL,hL'⟩).trans hL

private theorem tens_join_aux (hL : L ≤ B.form) (hM : M ≤ D.form) (hM' : M' ≤ D.form) :
    L.tens (M.join M') = (L.tens M).join (L.tens M') := by
  rw [← observe_inj (B := B ⊗ᵦ D) (tens_le_form hL (Form.join_le hM hM'))
    (Form.join_le (tens_le_form hL hM) (tens_le_form hL hM')),
    observe_join (B := B ⊗ᵦ D) (tens_le_form hL hM) (tens_le_form hL hM'),
    observe_tens hL (Form.join_le hM hM'), observe_tens hL hM, observe_tens hL hM',
    observe_join hM hM']
  exact Cut.tens_sup ..

private theorem meet_tens_aux (hL : L ≤ B.form) (hL' : L' ≤ B.form) (hM : M ≤ D.form) :
    (L.meet L').tens M = (L.tens M).meet (L'.tens M) := by
  rw [← observe_inj (B := B ⊗ᵦ D) (tens_le_form (lower_meet hL hL') hM)
    (lower_meet (B := B ⊗ᵦ D) (tens_le_form hL hM) (tens_le_form hL' hM)),
    observe_meet (B := B ⊗ᵦ D) (tens_le_form hL hM) (tens_le_form hL' hM),
    observe_tens (lower_meet hL hL') hM, observe_tens hL hM, observe_tens hL' hM,
    observe_meet hL hL']
  exact Cut.inf_tens_of_flat _ _ _ B.flat (observe_flat (B := D) _)

private theorem tens_meet_aux (hL : L ≤ B.form) (hM : M ≤ D.form) (hM' : M' ≤ D.form) :
    L.tens (M.meet M') = (L.tens M).meet (L.tens M') := by
  rw [← observe_inj (B := B ⊗ᵦ D) (tens_le_form hL (lower_meet hM hM'))
    (lower_meet (B := B ⊗ᵦ D) (tens_le_form hL hM) (tens_le_form hL hM')),
    observe_meet (B := B ⊗ᵦ D) (tens_le_form hL hM) (tens_le_form hL hM'),
    observe_tens hL (lower_meet hM hM'), observe_tens hL hM, observe_tens hL hM',
    observe_meet hM hM']
  exact Cut.tens_inf_of_flat _ _ _ (observe_flat (B := B) _) D.flat

end Bundle

namespace Form.Close

public section

variable {X Y : A.G.Obj} {L L' : A.Form X} {M M' : A.Form Y}

theorem tens (h : L.Close L') (k : M.Close M') :
    (L.tens M).Close (L'.tens M') := by
  obtain ⟨B,hL,hL'⟩ := h
  obtain ⟨D,hM,hM'⟩ := k
  rw [← B.bundle_form] at hL hL'
  rw [← D.bundle_form] at hM hM'
  exact ⟨(B.bundle ⊗ᵦ D.bundle).form,
    Bundle.tens_le_form (B := B.bundle) (D := D.bundle) hL hM,
    Bundle.tens_le_form (B := B.bundle) (D := D.bundle) hL' hM'⟩

theorem join_tens (h : L.Close L') (M : A.Form Y) :
    (L.join L').tens M = (L.tens M).join (L'.tens M) := by
  obtain ⟨B,hL,hL'⟩ := h
  rw [← B.bundle_form] at hL hL'
  exact Bundle.join_tens_aux (B := B.bundle) (D := M.bundle) hL hL' M.bundle_form.ge

theorem meet_tens (h : L.Close L') (M : A.Form Y) :
    (L.meet L').tens M = (L.tens M).meet (L'.tens M) := by
  obtain ⟨B,hL,hL'⟩ := h
  rw [← B.bundle_form] at hL hL'
  exact Bundle.meet_tens_aux (B := B.bundle) (D := M.bundle) hL hL' M.bundle_form.ge

theorem tens_join (h : M.Close M') (L : A.Form X) :
    L.tens (M.join M') = (L.tens M).join (L.tens M') := by
  obtain ⟨D,hM,hM'⟩ := h
  rw [← D.bundle_form] at hM hM'
  exact Bundle.tens_join_aux (B := L.bundle) (D := D.bundle) L.bundle_form.ge hM hM'

theorem tens_meet (h : M.Close M') (L : A.Form X) :
    L.tens (M.meet M') = (L.tens M).meet (L.tens M') := by
  obtain ⟨D,hM,hM'⟩ := h
  rw [← D.bundle_form] at hM hM'
  exact Bundle.tens_meet_aux (B := L.bundle) (D := D.bundle) L.bundle_form.ge hM hM'

end
end Form.Close

end OAI.NumberTheory.BSD.AC
