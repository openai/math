module
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.Slot
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product
public import OAI.NumberTheory.BSD.RADCOM.Cat.ArrCont

/-!
# Slots respect (relative) rank
-/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Split.Slot
open Sheet Ob Arr OAI.NumberTheory.HeckeWeil.AR
open scoped NNReal

variable {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length] [C.ProductLength]
  {X Y Z : C.Ob} (s : Slot X Y) {U V : C.Cut}


private theorem scales :
    ∃ c : ℝ, 0 ≤ c ∧ Y.rk = X.rk * c ∧ ∀ U, U ≤ X.full → len (s.cut U) = len U * c := by
  obtain ⟨S, a, ha, ai, e, -⟩ := s.spec
  have l (U) (hU : U ≤ X.full) : len (s.cut U) = len U * S.rk := by
    rwₒ [e, ai.mono.len_map, Cut.len_mul hU le_rfl, len_full]
  exact ⟨S.rk, S.rk_nonneg, by simpa using l X.full le_rfl, l⟩

include s in
theorem pos (hY : 0 < Y.rk) : 0 < X.rk := by
  obtain ⟨c, hc, e, -⟩ := s.scales
  rw [e] at hY
  exact pos_of_mul_pos_left hY hc

theorem len_cut (hU : U ≤ X.full) : len (s.cut U) = len U * (Y.rk / X.rk) := by
  obtain ⟨c, hc, e, l⟩ := s.scales
  rw [e, l U hU]
  by_cases hx : X.rk = 0
  · have : len U = 0 := le_antisymm ((len_mono hU).trans (le_of_eq hx)) U.len_nonneg
    simp [this]
  · rw [mul_div_cancel_left₀ _ hx]

theorem gap_cut (hU : U ≤ X.full) (hV : V ≤ X.full) :
    gap (s.cut U) (s.cut V) = gap U V * (Y.rk / X.rk) := by
  rw [gap_eq_sup, ← cut_sup, s.len_cut (sup_le hU hV), s.len_cut hV,
    gap_eq_sup, sub_mul]


theorem dist_cut (hU : U ≤ X.full) (hV : V ≤ X.full) :
    dist (s.cut U) (s.cut V) = dist U V * (Y.rk / X.rk) := by
  rw [Cut.dist_eq, d1_eq, s.gap_cut hU hV, s.gap_cut hV hU, Cut.dist_eq, d1_eq, add_mul]

theorem uniformContinuous_cut : UniformContinuous s.cut := by
  let c : ℝ≥0 := ⟨Y.rk / X.rk, div_nonneg Y.rk_nonneg X.rk_nonneg⟩
  apply LipschitzWith.uniformContinuous (K := c)
  refine LipschitzWith.of_dist_le_mul fun U V => ?_
  rw [← s.cut_restrict U, ← s.cut_restrict V, s.dist_cut inf_le_right inf_le_right, mul_comm]
  exact mul_le_mul_of_nonneg_left (d1_inf_right_le ..) c.2

theorem isClosed_range_cut [C.Complete] (hY : 0 < Y.rk) :
    IsClosed (Set.range s.cut) := by
  let := Complete.complete X.full
  let f (u : Set.Iic X.full) := s.cut u
  have hq : 0 < Y.rk / X.rk := div_pos hY (s.pos hY)
  have h : AntilipschitzWith ⟨(Y.rk / X.rk)⁻¹, (inv_pos.mpr hq).le⟩ f := by
    apply AntilipschitzWith.of_le_mul_dist
    intro U V
    change _ ≤ _⁻¹ * dist (s.cut U) (s.cut V)
    rw [s.dist_cut U.2 V.2, mul_comm, mul_assoc, mul_inv_cancel₀ hq.ne', mul_one, Subtype.dist_eq]
  rw [show Set.range s.cut = Set.range f by
    ext
    exact ⟨fun ⟨U, h⟩ => ⟨⟨_, Set.mem_Iic.mpr inf_le_right⟩, (s.cut_restrict U).trans h⟩,

      fun ⟨u, h⟩ => ⟨u, h⟩⟩]
  exact h.isClosed_range (s.uniformContinuous_cut.comp uniformContinuous_subtype_val)

theorem cut_inj [C.Ranked] (hY : 0 < Y.rk) (hU : U ≤ X.full) (hV : V ≤ X.full) :
    s.cut U = s.cut V ↔ U = V := by
  rw [← dist_eq_zero, s.dist_cut hU hV, mul_eq_zero,
    or_iff_left (div_pos hY (s.pos hY)).ne', dist_eq_zero]

theorem cut_le_iff [C.Ranked] (hY : 0 < Y.rk) (hU : U ≤ X.full) (hV : V ≤ X.full) :
    s.cut U ≤ s.cut V ↔ U ≤ V := by
  rw [← sup_eq_right, ← cut_sup, s.cut_inj hY (sup_le hU hV) hV, sup_eq_right]

theorem len_op (f : X.End) : len (s.op f).arr = len f.arr * (Y.rk / X.rk) := by
  rwₒ [← len_im, ← cut_im, len_cut, len_im]

theorem dist_op (f g : X.End) :
    dist (s.op f) (s.op g) = dist f g * (Y.rk / X.rk) := by
  rw [Hom.dist_eq, ← map_sub, len_op, Hom.dist_eq]

theorem continuous_op : Continuous s.op := by
  let c : ℝ≥0 := ⟨Y.rk / X.rk, div_nonneg Y.rk_nonneg X.rk_nonneg⟩
  apply LipschitzWith.continuous (K := c)
  refine LipschitzWith.of_dist_le_mul fun f g => ?_
  rw [dist_op, mul_comm]
  exact le_rfl


theorem inj [C.Ranked] (hY : 0 < Y.rk) : Function.Injective s.op := by
  intro f g e
  rwa [← dist_eq_zero, dist_op, mul_eq_zero, or_iff_left (div_pos hY (s.pos hY)).ne',
    dist_eq_zero] at e

theorem cancel [C.Ranked] (hY : 0 < Y.rk) : Function.Injective (s.comp (X := Z)) := by
  intro a b e
  apply ext
  · intro U _
    apply (s.cut_inj hY (by wt) (by wt)).mp
    rw [← comp_cut, e, comp_cut]
  · intro f
    have : a.op f = b.op f := by apply s.inj hY; rw [← comp_op, e, comp_op]
    rw [this]

end OAI.NumberTheory.BSD.RADCOM.Split.Slot
