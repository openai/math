module

public import OAI.NumberTheory.Langlands.DegreePin

/-!
# Elementary reverse grid properties

The hypotheses are symmetric and stable under separate cut tilts (with references
of finite degree). They imply convolution upper bound, cylinder degree formula
and convolution upper bound after taking a slice on one axis.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace OAI.NumberTheory.Langlands

namespace CutTilt

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]

omit [CutOK L] in
theorem bonus_slice {a b : L} (h : a ≤ b) (J : CutTilt L) (x : RankIcc h) :
    (J.refMap (RankIcc.cut h)).bonus x = J.bonus x.val - J.bonus a := by
  have e (z : L) :
      rk (x ⊓ RankIcc.cut h z) = rk (x.val ⊓ z) - rk (a ⊓ z) := by
    rw [RankIcc.rk_eq, RankIcc.val_inf, RankIcc.val_cut,
      ← inf_sup_assoc_of_le _ x.lower, inf_comm z b, ← inf_assoc,
      inf_eq_left.mpr x.upper, ← gap_eq, gap, inf_comm _ a, ← inf_assoc,
      inf_eq_left.mpr x.lower]
  induction J with
  | nil => simp
  | cons p J ih =>
    rw [refMap_cons, bonus_cons, bonus_cons, bonus_cons, e, ih]
    dsimp
    ring

theorem add_degree_ne_bot (J : CutTilt L) (D : Degree L) (a : L) :
    (D + J.degree) a ≠ ⊥ ↔ D a ≠ ⊥ := by
  simp

theorem slice_add_degree (J : CutTilt L) (D : Degree L) {a b : L}
    (h : a ≤ b) (ha : D a ≠ ⊥) (hb : D b ≠ ⊥) :
    (D + J.degree).slice h ((J.add_degree_ne_bot ..).mpr ha)
      ((J.add_degree_ne_bot ..).mpr hb) =
      D.slice h ha hb + (J.refMap (RankIcc.cut h)).degree := by
  ext x
  simp only [Degree.slice_apply, Degree.add_apply, degree_apply, bonus_slice, EReal.coe_sub]
  exact EReal.add_sub_add_comm (.inl ha) (.inl (D.ne_top _))

end CutTilt

namespace IndepPair

variable {L M N : Type*}
  [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice M] [Ranked M] [CutOK M]
  [CompleteLattice N] [Ranked N] [CutOK N]
  (P : IndepPair L M N)
  {D : Degree L} {E : Degree M} {H : Degree N}
  {J : CutTilt L} {K : CutTilt M}

omit [CutOK L] [CutOK M] in
theorem cylinders_swap_degree (J : CutTilt L) (K : CutTilt M) :
    (P.swap.cylinders K J).degree = (P.cylinders J K).degree := by
  simp only [cylinders, CutTilt.degree_append]
  exact add_comm _ _

variable {P}

theorem TiltUpper.swap (h : P.TiltUpper D E H J K) :
    P.swap.TiltUpper E D H K J := by
  intro t
  rw [P.cylinders_swap_degree, Measure.conv_comm]
  exact h t

theorem Reverse.swap (h : P.Reverse D E H) : P.swap.Reverse E D H :=
  ⟨h.right, h.left, fun _ _ hk hj => (h.upper _ _ hj hk).swap⟩

theorem Reverse.callUpper (h : P.Reverse D E H) : D.CallUpper E H := by
  simpa [TiltUpper,cylinders] using h.upper [] [] (by simp) (by simp)

variable {a b : L}

theorem pinUpper_of_tilt (h : ∀ r, P.TiltUpper D E H (CutTilt.pin a b r) []) :
    P.PinUpper D E H a b := by
  intro r
  specialize h r
  simp only [TiltUpper, CutTilt.degree_nil, add_zero, cylinders,
    CutTilt.refMap_nil, List.append_nil] at h
  exact h

theorem Reverse.pinUpper (h : P.Reverse D E H) (ha : D a ≠ ⊥) (hb : D b ≠ ⊥) :
    P.PinUpper D E H a b :=
  pinUpper_of_tilt fun _ => h.upper _ _ (by simp [CutTilt.pin,ha,hb]) (by simp)

theorem Reverse.left_eq (h : P.Reverse D E H) (ha : D a ≠ ⊥) :
    H (P.left a) = D a * ↑(rk (⊤ : M)) + E ⊤ * ↑(rk a) :=
  (h.pinUpper ha ha).left_le.antisymm (h.left a ha)

theorem Reverse.right_eq (h : P.Reverse D E H) {b : M} (hb : E b ≠ ⊥) :
    H (P.right b) = D ⊤ * ↑(rk b) + E b * ↑(rk (⊤ : L)) :=
  (h.swap.left_eq hb).trans (add_comm ..)

theorem Reverse.left_ne_bot (h : P.Reverse D E H) (ha : D a ≠ ⊥) : H (P.left a) ≠ ⊥ := by
  rw [h.left_eq ha, ← D.coe_of_ne_bot ha, ← E.coe_total,
    ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
  exact EReal.coe_ne_bot _

variable (P)

omit [CutOK L] [CutOK M] [CutOK N] in
private theorem bonus_left_rect (J : CutTilt L) (x : L) (y : M) :
    (J.refMap P.left).bonus (P.rect x y) = J.bonus x * rk y := by
  induction J with
  | nil => simp
  | cons p J ih =>
    have e (z) : P.rect x y ⊓ P.left z = P.rect (x ⊓ z) y := by
      rw [← rect_top, rect_inf_rect, inf_top_eq]
    simp only [CutTilt.refMap_cons, CutTilt.bonus_cons, e, rk_rect, ih]
    ring

omit [CutOK L] [CutOK M] [CutOK N] in
theorem bonus_rect (J : CutTilt L) (K : CutTilt M) (x : L) (y : M) :
    (P.cylinders J K).bonus (P.rect x y) =
      J.bonus x * rk y + K.bonus y * rk x := by
  rw [cylinders, CutTilt.bonus_append, bonus_left_rect, ← swap_rect]
  exact congrArg (_ + ·) (P.swap.bonus_left_rect K y x)

theorem rectRule_cutTilt (J : CutTilt L) (K : CutTilt M) :
    P.RectRule J.degree K.degree (P.cylinders J K).degree := by
  intro x y _ _
  simp [bonus_rect]

variable {P}

theorem LeftLower.cutTilt (hl : P.LeftLower D E H) (J : CutTilt L) (K : CutTilt M) :
    P.LeftLower (D + J.degree) (E + K.degree) (H + (P.cylinders J K).degree) := by
  intro x hx
  have hb := P.rectRule_cutTilt J K x ⊤ (by simp) (by simp)
  rw [rect_top] at hb
  simp only [Degree.add_apply]
  rw [hb, EReal.right_distrib_of_nonneg_of_ne_top
      (EReal.coe_nonneg.mpr (rk_nonneg (⊤ : M))) (EReal.coe_ne_top _),
    EReal.right_distrib_of_nonneg_of_ne_top
      (EReal.coe_nonneg.mpr (rk_nonneg x)) (EReal.coe_ne_top _),
    add_add_add_comm]
  exact add_le_add (hl _ ((J.add_degree_ne_bot ..).mp hx)) le_rfl

omit [CutOK L] [CutOK M] in
theorem cylinders_append_degree (P : IndepPair L M N) (J J' : CutTilt L) (K K' : CutTilt M) :
    (P.cylinders (J ++ J') (K ++ K')).degree =
      (P.cylinders J K).degree + (P.cylinders J' K').degree := by
  simp only [cylinders, CutTilt.refMap_append, CutTilt.degree_append]
  exact add_add_add_comm ..

theorem Reverse.tilt (h : P.Reverse D E H)
    (hj : J.Uses fun x => D x ≠ ⊥) (hk : K.Uses fun y => E y ≠ ⊥) :
    P.Reverse (D + J.degree) (E + K.degree) (H + (P.cylinders J K).degree) where
  left := h.left.cutTilt J K
  right := by
    rw [← P.cylinders_swap_degree]
    exact h.right.cutTilt K J
  upper J' K' hj' hk' := by
    simp only [CutTilt.add_degree_ne_bot] at hj' hk'
    simpa only [TiltUpper, cylinders_append_degree, CutTilt.degree_append, add_assoc]
      using h.upper (J ++ J') (K ++ K')
        ((CutTilt.uses_append ..).mpr ⟨hj,hj'⟩)
        ((CutTilt.uses_append ..).mpr ⟨hk,hk'⟩)

theorem Reverse.slice_callUpper (h : P.Reverse D E H)
    (hab : a ≤ b) (ha : D a ≠ ⊥) (hb : D b ≠ ⊥) :
    (D.slice hab ha hb).CallUpper E
      (H.slice (OrderHomClass.monotone P.left hab) (h.left_ne_bot ha) (h.left_ne_bot hb)) :=
  (h.pinUpper ha hb).slice (h.left a ha) hab ha hb _ _

end IndepPair
end OAI.NumberTheory.Langlands
