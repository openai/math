module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
public import OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.Lien

/-!
# Boundary from a pin slot

Horizontal comparison core, TP.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal

open Studio DC Function

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  (F : Fabric R D) {a b : D}

lemma pinSES (ha : 0 ≤ a) :
    SES (F.up ∅ (neg_nonpos.mpr ha)).f
      (F.res (Set.empty_subset ({a} : Set D)) 0).f := by
  let P (d : D) (k : Set D) : Prop := ∀ h : d ≤ 0,
    SES (F.up ∅ h).f (F.res (Set.empty_subset k) 0).f
  have t : P (0-a) (insert a ∅) := fun _ => (F.monic_empty ha).ses 0
  rw [zero_sub, show (insert a ∅ : Set D) = {a} by simp] at t
  exact t _

lemma pinShort (ha : 0 ≤ a) :
    Short (F.up ∅ (neg_nonpos.mpr ha))
      (F.res (Set.empty_subset ({a} : Set D)) 0) :=
  .ofSES (pinSES F ha)

open Classical in
/-- Boundary map from degree-zero cycles; totalized by zero on invalid pins. -/
def barb (a) : (F.slot {a} 0).cycles 0 →ₗ[R] (F.slot ∅ (-a)).H 1 :=
  if h : 0 ≤ a then ((pinShort F h).δ 0 1 rfl).comp ((F.slot _ _).mkH 0) else 0

lemma barb_def (ha : 0 ≤ a) (x) :
    barb F a x = (pinShort F ha).δ 0 1 rfl ((F.slot _ _).mkH 0 x) := by
  simp [barb, ha]

lemma barb_lien (ha : 0 ≤ a) {x y}
    (e : (F.res (Set.empty_subset ({a} : Set D)) 0).f y = x.val) :
    Lien (F.up ∅ (neg_nonpos.mpr ha)) y (barb F a x) := by
  rw [barb_def F ha, ← cls_val, ← e]
  exact Lien.of_SES (pinSES F ha) _ (by rw [e]; exact x.2.2)

lemma pin_descent (ha : 0 ≤ a) (h : a ≤ b) :
    F.To {b} 0 {a} 0 where
  w := le_rfl
  den := by
    rw [F.den_singleton (ha.trans h), F.den_singleton ha]
    exact F.mono (sub_le_sub_left h _)

lemma barb_map (ha : 0 ≤ a) (hb : 0 ≤ b)
    (u : F.slot ∅ (-b) ⟶d F.slot ∅ (-a))
    (v : F.slot ∅ 0 ⟶d F.slot ∅ 0)
    (w : F.slot {b} 0 ⟶d F.slot {a} 0)
    (hu : ∀ x, (F.up ∅ (neg_nonpos.mpr ha)).f (u.f x) =
       v.f ((F.up ∅ (neg_nonpos.mpr hb)).f x))
    (hw : ∀ y, (F.res (Set.empty_subset {a}) 0).f (v.f y) =
       w.f ((F.res (Set.empty_subset {b}) 0).f y))
    (x) :
    barb F a (w.cycles 0 x) = u.H 1 (barb F b x) := by
  rw [barb_def F ha, barb_def F hb, ← Hom.H_mkH]
  exact (pinShort F hb).δ_naturality (pinShort F ha) u v w hu hw ..

lemma barb_natural (ha : 0 ≤ a) (h : a ≤ b) (x) :
    barb F a ((pin_descent F ha h).map.cycles 0 x) =
      (F.up ∅ (neg_le_neg h)).H 1 (barb F b x) :=
  barb_map F ha (ha.trans h) _ (F.slot ∅ 0).id _
    (F.up_up ∅ _ _) (fun _ => (Fabric.To.map_trans
      (F.to_res (Set.empty_subset _) _) (pin_descent F ha h) _).symm) x

end OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal
