module

public import OAI.NumberTheory.Langlands.Digit.Geometry.Ray
public import OAI.NumberTheory.Langlands.Digit.Geometry.Distance

/-!
# Cutting regular rays at an earlier time
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Digit.Geometry

variable {A : Type} [Lattice A] (g : Geometry A) [g.Laws]
variable {x y z : A} {a b : ℝ}

lemma gap_via_cost_sup (hx : g.valid x) (hy : g.valid y) :
    g.gap x y = g.cost y - g.cost (x ⊔ y) := by
  have v := g.valid_sup hx hy
  rw [← g.gap_sup hx hy]
  exact g.gap_eq_cost_sub hy v (g.gap_of_le hy v le_sup_right)

lemma gap_via_sup (hx : g.valid x) (hy : g.valid y) (hz : g.valid z) :
    g.gap (x ⊔ y) z = g.gap y z + g.gap x (y ⊔ z) := by
  rw [g.gap_via_cost_sup (g.valid_sup hx hy) hz, g.gap_via_cost_sup hy hz,
    g.gap_via_cost_sup hx (g.valid_sup hy hz), sup_assoc]
  ring

lemma gap_via_gap (hx : g.valid x) (hy : g.valid y) (hz : g.valid z) (h : g.gap y x = 0) :
    g.gap x z = g.gap y z + g.gap x (y ⊔ z) := by
  have v := g.valid_sup hy hx
  rw [← g.gap_via_sup hx hy hz, sup_comm]
  refine g.gap_congr_left hx v hz ((g.rank_eq_zero_iff hx v).mpr ⟨?_, ?_⟩)
  · exact g.gap_of_le hx v le_sup_right
  · rw [g.gap_sup hy hx, h]

lemma gap_from_sup (hx : g.valid x) (hy : g.valid y) (hz : g.valid z)
    (hxz : g.gap x z = 0) (hyz : g.gap y z = 0) : g.gap (x ⊔ y) z = 0 := by
  have v := g.valid_sup hy hz
  rw [g.gap_via_sup hx hy hz, hyz, zero_add]
  exact g.gap_zero_trans hx hz v hxz (g.gap_of_le hz v le_sup_right)

lemma gap_sq_cmp {x' y' : A} (hx : g.valid x) (hy : g.valid y)
    (hx' : g.valid x') (hy' : g.valid y') (h : g.gap x x' = 0) (h' : g.gap y y' = 0) :
    g.gap x y + g.gap x' y' ≤ g.gap x y' + g.gap x' y := by
  rw [g.gap_via_gap hx' hx hy h, g.gap_via_gap hx' hx hy' h]
  have h1 := g.valid_sup hx hy
  have h2 := g.valid_sup hx hy'
  have e : g.gap (x ⊔ y) (x ⊔ y') = 0 := by
    apply g.gap_from_sup hx hy h2 (g.gap_of_le hx h2 le_sup_left)
    exact g.gap_zero_trans hy hy' h2 h' (g.gap_of_le hy' h2 le_sup_right)
  linarith only [g.gap_le_right hx' h1 h2 e]

variable {g}

/-- Join stays in a window. -/
lemma window_join {c : ℝ} (hx : g.Window a b x) (hy : g.Window a c y) : g.Window a b (x ⊔ y) := by
  have v := g.valid_sup hx.valid hy.valid
  exact ⟨v, g.gap_from_sup hx.valid hy.valid (g.valid_delta _ g.valid_std) hx.lo hy.lo,
    g.gap_zero_trans (g.valid_delta _ g.valid_std) hx.valid v hx.hi
      (g.gap_of_le hx.valid v le_sup_left)⟩

lemma Window.lo_std (hx : g.Window 0 b x) : g.gap x g.std = 0 := by
  simpa only [g.delta_zero] using hx.lo

namespace Ray

variable {T t s u r : ℝ} {X : ℝ → A} (hX : g.Ray T r X)

include hX

omit [g.Laws] in
lemma mono (ht : t ≤ T) : g.Ray t r X where
  window h := hX.window ⟨h.1, h.2.trans ht⟩
  cost h := hX.cost ⟨h.1, h.2.trans ht⟩
  rank_clip h₁ h₂ h₃ := hX.rank_clip h₁ h₂ (h₃.trans ht)

lemma gap (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) : g.gap (X t) (X s) = 0 := by
  have v := (hX.window ⟨hs, hst.trans ht⟩).valid
  have w := (hX.window ⟨hs.trans hst, ht⟩).valid
  have z := g.valid_sup w (g.valid_delta s g.valid_std)
  rw [g.gap_congr_right w v z (hX.rank_clip hs hst ht)]
  exact g.gap_of_le w z le_sup_left

lemma rank (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    g.rank (X t) (X s) = (t-s) * r := by
  have a : s ∈ Set.Icc 0 T := ⟨hs, hst.trans ht⟩
  have b : t ∈ Set.Icc 0 T := ⟨hs.trans hst, ht⟩
  rw [g.rank_eq_cost_sub (hX.window b).valid (hX.window a).valid (hX.gap hs hst ht),
      hX.cost b, hX.cost a, sub_mul]

lemma from_std (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    g.gap (g.delta s g.std) (X t) = (t-s) * r := by
  have v := (hX.window ⟨hs, hst.trans ht⟩).valid
  have w := (hX.window ⟨hs.trans hst, ht⟩).valid
  have d := g.valid_delta s g.valid_std
  rw [← g.gap_sup d w, sup_comm, ← g.gap_congr_left v (g.valid_sup w d) w
    (hX.rank_clip hs hst ht), ← hX.rank hs hst ht, Geometry.rank, hX.gap hs hst ht, zero_add]

lemma gap_slide (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    g.gap (g.delta s (X (t-s))) (X t) = 0 := by
  let a := t-s
  have ha : 0 ≤ a := sub_nonneg.mpr hst
  have b : a ≤ t := sub_le_self _ hs
  have v := (hX.window ⟨ha, b.trans ht⟩).valid
  have wt := hX.window ⟨hs.trans hst, ht⟩
  have w := wt.valid
  have d := g.valid_delta a g.valid_std
  have z := g.valid_sup w d
  have e : g.rank (g.delta s (X a)) (g.delta s (X t ⊔ g.delta a g.std)) = 0 := by
    rw [g.rank_delta_delta s v z, hX.rank_clip ha b ht]
  change g.gap (g.delta s (X a)) _ = _
  rw [g.gap_congr_left (g.valid_delta _ v) (g.valid_delta _ z) w e, g.delta_sup]
  apply g.gap_from_sup (g.valid_delta _ w) (g.valid_delta _ d) w
  · exact g.gap_of_le (g.valid_delta _ w) w
      ((g.delta_antitone _ hs).trans_eq (g.delta_zero _))
  · apply g.gap_zero_trans (g.valid_delta _ d) (g.valid_delta t g.valid_std) w _ wt.hi
    exact g.gap_of_le (g.valid_delta _ d) (g.valid_delta _ g.valid_std)
      ((g.delta_delta_le s a g.std).trans_eq (by rw [show s+a=t by unfold a; ring]))

/-- Shifting in a target ray undoes the clock, exactly. -/
lemma cut (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (hx : g.valid x) (hx' : g.gap x g.std = 0) :
    g.gap (g.delta s x) (X t) = g.gap x (X (t-s)) := by
  have v := (hX.window ⟨sub_nonneg.mpr hst, (sub_le_self t hs).trans ht⟩).valid
  have w := (hX.window ⟨hs.trans hst, ht⟩).valid
  have dx := g.valid_delta s hx
  have dv := g.valid_delta s v
  have h := hX.gap_slide hs hst ht
  rw [← g.gap_delta_delta s hx v]
  refine le_antisymm (g.gap_le_right dx dv w h) ?_
  have c := g.gap_sq_cmp dx dv (g.valid_delta s g.valid_std) w
    (by rw [g.gap_delta_delta s hx g.valid_std, hx']) h
  have a := hX.from_std (s := 0) le_rfl (sub_nonneg.mpr hst) ((sub_le_self t hs).trans ht)
  rw [g.delta_zero, sub_zero] at a
  rwa [hX.from_std hs hst ht, g.gap_delta_delta s g.valid_std v, a,
    add_le_add_iff_right] at c

lemma join_cost (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (hx : g.valid x) :
    g.cost (X s ⊔ x) = g.cost (X t ⊔ x) - g.gap (g.delta s g.std) (X t ⊔ x) := by
  have v := (hX.window ⟨hs, hst.trans ht⟩).valid
  have w := (hX.window ⟨hs.trans hst, ht⟩).valid
  have d := g.valid_delta s g.valid_std
  have c := g.gap_congr_left v (g.valid_sup w d) hx (hX.rank_clip hs hst ht)
  rw [g.gap_via_cost_sup v hx, g.gap_via_cost_sup (g.valid_sup w d) hx] at c
  rw [g.gap_via_cost_sup d (g.valid_sup w hx), ← sup_assoc, sup_comm _ (X t)]
  linarith only [c]

lemma join_cost_window (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (hx : g.Window a s x) :
    g.cost (X s ⊔ x) = g.cost (X t ⊔ x) := by
  have z := g.valid_sup (hX.window ⟨hs.trans hst, ht⟩).valid hx.valid
  rw [hX.join_cost hs hst ht hx.valid,
    g.gap_zero_trans (g.valid_delta _ g.valid_std) hx.valid z hx.hi
      (g.gap_of_le hx.valid z le_sup_right), sub_zero]

end Ray
end OAI.NumberTheory.Langlands.Digit.Geometry
