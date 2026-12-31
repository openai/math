module

public import OAI.NumberTheory.Langlands.Digit.Geometry

/-!
# Directed gaps and rank distance
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Digit.Geometry

variable {X : Type} (g : Geometry X)

lemma rank_comm (x y : X) : g.rank x y = g.rank y x := add_comm _ _

@[simp]
lemma cost_std : g.cost g.std = 0 := sub_self _

variable [Lattice X] [g.Laws]
variable {x y z : X} {a b c d s t : ℝ}

section Basic

lemma gap_self (hx : g.valid x) : g.gap x x = 0 := g.gap_of_le hx hx le_rfl

lemma gap_le_left (hx : g.valid x) (hy : g.valid y) (hz : g.valid z)
    (h : g.gap x y = 0) : g.gap x z ≤ g.gap y z := by
  simpa only [h, zero_add] using g.gap_triangle hx hy hz

lemma gap_le_right (hx : g.valid x) (hy : g.valid y) (hz : g.valid z)
    (h : g.gap y z = 0) : g.gap x z ≤ g.gap x y := by
  simpa only [h, add_zero] using g.gap_triangle hx hy hz

lemma gap_zero_trans (hx : g.valid x) (hy : g.valid y) (hz : g.valid z)
    (h : g.gap x y = 0) (h' : g.gap y z = 0) : g.gap x z = 0 :=
  le_antisymm ((g.gap_le_left hx hy hz h).trans_eq h') (g.gap_nonneg hx hz)

lemma gap_eq_cost_sub (hx : g.valid x) (hy : g.valid y) (h : g.gap x y = 0) :
    g.gap y x = g.cost x - g.cost y := by
  rw [g.cost_sub hx hy, h, sub_zero]

lemma rank_self (hx : g.valid x) : g.rank x x = 0 := by rw [rank, g.gap_self hx, add_zero]

lemma rank_nonneg (hx : g.valid x) (hy : g.valid y) : 0 ≤ g.rank x y :=
  add_nonneg (g.gap_nonneg hx hy) (g.gap_nonneg hy hx)

lemma rank_triangle (hx : g.valid x) (hy : g.valid y) (hz : g.valid z) :
    g.rank x z ≤ g.rank x y + g.rank y z := by
  unfold rank
  linarith only [g.gap_triangle hx hy hz, g.gap_triangle hz hy hx]

lemma gap_le_rank (hx : g.valid x) (hy : g.valid y) : g.gap x y ≤ g.rank x y :=
  le_add_of_nonneg_right (g.gap_nonneg hy hx)

lemma abs_cost_sub_le (hx : g.valid x) (hy : g.valid y) :
    |g.cost x - g.cost y| ≤ g.rank x y := by
  rw [g.cost_sub hx hy, abs_le, rank]
  constructor <;> linarith only [g.gap_nonneg hx hy, g.gap_nonneg hy hx]

lemma abs_gap_sub_gap_le {x' y' : X}
    (hx : g.valid x) (hy : g.valid y) (hx' : g.valid x') (hy' : g.valid y') :
    |g.gap x y - g.gap x' y'| ≤ g.rank x x' + g.rank y y' := by
  have h {x y x' y'} (hx : g.valid x) (hy : g.valid y)
      (hx' : g.valid x') (hy' : g.valid y') :
      g.gap x y - g.gap x' y' ≤ g.rank x x' + g.rank y y' := by
    rw [g.rank_comm y]
    linarith only [g.gap_triangle hx hx' hy, g.gap_triangle hx' hy' hy,
      g.gap_le_rank hx hx', g.gap_le_rank hy' hy]
  refine abs_sub_le_iff.mpr ⟨h hx hy hx' hy', ?_⟩
  rw [g.rank_comm x, g.rank_comm y]
  exact h hx' hy' hx hy

lemma rank_eq_zero_iff (hx : g.valid x) (hy : g.valid y) :
    g.rank x y = 0 ↔ g.gap x y = 0 ∧ g.gap y x = 0 :=
  add_eq_zero_iff_of_nonneg (g.gap_nonneg hx hy) (g.gap_nonneg hy hx)

lemma rank_eq_cost_sub (hx : g.valid x) (hy : g.valid y) (h : g.gap x y = 0) :
    g.rank x y = g.cost x - g.cost y := by
  rw [rank, h, zero_add, g.gap_eq_cost_sub hx hy h]

lemma cost_le (hx : g.valid x) (hy : g.valid y) (h : g.gap x y = 0) :
    g.cost y ≤ g.cost x :=
  sub_nonneg.mp ((g.gap_eq_cost_sub hx hy h) ▸ g.gap_nonneg hy hx)

lemma rank_zero_trans (hx : g.valid x) (hy : g.valid y) (hz : g.valid z)
    (h : g.rank x y = 0) (h' : g.rank y z = 0) : g.rank x z = 0 :=
  le_antisymm (by simpa only [h, h', add_zero] using g.rank_triangle hx hy hz)
    (g.rank_nonneg hx hz)

lemma gap_congr_left (hx : g.valid x) (hy : g.valid y) (hz : g.valid z) (h : g.rank x y = 0) :
    g.gap x z = g.gap y z :=
  sub_eq_zero.mp (abs_nonpos_iff.mp (by
    simpa only [h, g.rank_self hz, add_zero] using g.abs_gap_sub_gap_le hx hz hy hz))

lemma gap_congr_right (hx : g.valid x) (hy : g.valid y) (hz : g.valid z) (h : g.rank y z = 0) :
    g.gap x y = g.gap x z :=
  sub_eq_zero.mp (abs_nonpos_iff.mp (by
    simpa only [h, g.rank_self hx, add_zero] using g.abs_gap_sub_gap_le hx hy hx hz))

end Basic

section Modular

lemma gap_sup_le (hx : g.valid x) (hy : g.valid y) (hz : g.valid z) :
    g.gap (x ⊔ z) (y ⊔ z) ≤ g.gap x y := by
  have e := g.valid_sup hy hz
  rw [← g.gap_sup (g.valid_sup hx hz) e, sup_assoc,
    sup_eq_right.mpr (show z ≤ y ⊔ z from le_sup_right), g.gap_sup hx e]
  exact g.gap_le_right hx hy e (g.gap_of_le hy e le_sup_left)

lemma gap_inf_le (hx : g.valid x) (hy : g.valid y) (hz : g.valid z) :
    g.gap (x ⊓ z) (y ⊓ z) ≤ g.gap x y := by
  have e := g.valid_inf hx hz
  rw [inf_comm y, ← g.gap_inf e (g.valid_inf hz hy), ← inf_assoc,
    inf_eq_left.mpr (show x ⊓ z ≤ z from inf_le_right), g.gap_inf e hy]
  exact g.gap_le_left e hx hy (g.gap_of_le e hx inf_le_left)

lemma rank_sup_le (hx : g.valid x) (hy : g.valid y) (hz : g.valid z) :
    g.rank (x ⊔ z) (y ⊔ z) ≤ g.rank x y :=
  add_le_add (g.gap_sup_le hx hy hz) (g.gap_sup_le hy hx hz)

lemma rank_inf_le (hx : g.valid x) (hy : g.valid y) (hz : g.valid z) :
    g.rank (x ⊓ z) (y ⊓ z) ≤ g.rank x y :=
  add_le_add (g.gap_inf_le hx hy hz) (g.gap_inf_le hy hx hz)

lemma rank_sup (hx : g.valid x) (hy : g.valid y) :
    g.rank (x ⊔ y) y = g.gap x y := by
  rw [rank, g.gap_of_le hy (g.valid_sup hx hy) le_sup_right, add_zero, g.gap_sup hx hy]

lemma rank_inf (hx : g.valid x) (hy : g.valid y) :
    g.rank x (x ⊓ y) = g.gap x y := by
  rw [rank, g.gap_of_le (g.valid_inf hx hy) hx inf_le_left, add_zero, g.gap_inf hx hy]

lemma cost_inf_add_cost_sup (hx : g.valid x) (hy : g.valid y) :
    g.cost (x ⊓ y) + g.cost (x ⊔ y) = g.cost x + g.cost y := by
  have h := (g.gap_inf hx hy).trans (g.gap_sup hx hy).symm
  have hi := g.valid_inf hx hy
  have hs := g.valid_sup hx hy
  rw [g.gap_eq_cost_sub hi hx (g.gap_of_le hi hx inf_le_left),
      g.gap_eq_cost_sub hy hs (g.gap_of_le hy hs le_sup_right)] at h
  linarith only [h]

end Modular

section Shift

lemma delta_monotone (t : ℝ) : Monotone (g.delta t) :=
  fun x y h => sup_eq_right.mp <| (g.delta_sup t x y).symm.trans (congrArg _ (sup_eq_right.mpr h))

lemma rank_delta_delta (t : ℝ) (hx : g.valid x) (hy : g.valid y) :
    g.rank (g.delta t x) (g.delta t y) = g.rank x y := by
  rw [rank, rank, g.gap_delta_delta _ hx hy, g.gap_delta_delta _ hy hx]

lemma gap_delta_of_le (hx : g.valid x) (h : s ≤ t) :
    g.gap (g.delta t x) (g.delta s x) = 0 :=
  g.gap_of_le (g.valid_delta _ hx) (g.valid_delta _ hx) (g.delta_antitone x h)

lemma gap_delta_delta_same (hx : g.valid x) (s t : ℝ) :
    g.gap (g.delta s x) (g.delta t x) = max (t - s) 0 * g.mass := by
  rcases le_total t s with h|h
  · rw [g.gap_delta_of_le hx h, max_eq_right (sub_nonpos.mpr h), zero_mul]
  · rw [g.gap_eq_cost_sub (g.valid_delta _ hx) (g.valid_delta _ hx) (g.gap_delta_of_le hx h),
      g.cost_delta _ hx, g.cost_delta _ hx, max_eq_left (sub_nonneg.mpr h)]
    ring

lemma rank_delta_delta_same (hx : g.valid x) (s t : ℝ) :
    g.rank (g.delta s x) (g.delta t x) = |s - t| * g.mass := by
  rw [rank, g.gap_delta_delta_same hx, g.gap_delta_delta_same hx, ← add_mul,
    add_comm, ← neg_sub s t]
  exact congrArg (· * g.mass) (posPart_add_negPart (s - t))

lemma rank_delta_delta_add (hx : g.valid x) (s t : ℝ) :
    g.rank (g.delta s (g.delta t x)) (g.delta (s+t) x) = 0 := by
  have h := g.valid_delta s (g.valid_delta t hx)
  have h' := g.valid_delta (s+t) hx
  rw [g.rank_eq_cost_sub h h' (g.gap_of_le h h' (g.delta_delta_le ..)),
    g.cost_delta _ (g.valid_delta t hx), g.cost_delta _ hx, g.cost_delta _ hx]
  ring

lemma gap_shift (hx : g.valid x) (hy : g.valid y) (s t : ℝ) :
    g.gap (g.delta s x) (g.delta t y) = g.gap (g.delta (s-t) x) y := by
  rw [← g.gap_delta_delta t (g.valid_delta _ hx) hy,
    g.gap_congr_left (g.valid_delta t (g.valid_delta _ hx)) (g.valid_delta _ hx)
      (g.valid_delta t hy) (g.rank_delta_delta_add hx _ _),
    add_sub_cancel]

lemma gap_shift_cost (hx : g.valid x) (hy : g.valid y) (t : ℝ) :
    g.gap (g.delta t x) y - g.gap (g.delta (-t) y) x =
      g.cost y - g.cost x - t * g.mass := by
  have h := g.gap_shift hy hx 0 t
  rw [g.delta_zero, zero_sub] at h
  rw [← h, ← g.cost_sub hy (g.valid_delta _ hx), g.cost_delta t hx]
  ring

lemma antitone_gap_delta (hx : g.valid x) (hy : g.valid y) :
    Antitone (fun t => g.gap (g.delta t x) y) :=
  fun _ _ h => g.gap_le_left (g.valid_delta _ hx) (g.valid_delta _ hx) hy
    (g.gap_delta_of_le hx h)

lemma abs_sub_gap_delta (hx : g.valid x) (hy : g.valid y) (s t : ℝ) :
    |g.gap (g.delta s x) y - g.gap (g.delta t x) y| ≤ |s-t| * g.mass := by
  simpa only [g.rank_delta_delta_same hx, g.rank_self hy, add_zero] using
    g.abs_gap_sub_gap_le (g.valid_delta s hx) hy (g.valid_delta t hx) hy

lemma continuous_gap_delta (hx : g.valid x) (hy : g.valid y) :
    Continuous (fun t => g.gap (g.delta t x) y) := by
  apply LipschitzWith.continuous (K := ⟨g.mass, g.mass_nonneg⟩)
  refine LipschitzWith.of_dist_le_mul fun s t => ?_
  rw [Real.dist_eq, Real.dist_eq, mul_comm]
  exact g.abs_sub_gap_delta hx hy s t

end Shift

section Window

lemma window_delta_std (a : ℝ) : g.Window a a (g.delta a g.std) := by
  have h := g.valid_delta a g.valid_std
  exact ⟨h, g.gap_self h, g.gap_self h⟩

lemma window_std : g.Window 0 0 g.std :=
  g.delta_zero g.std ▸ g.window_delta_std 0

lemma window_of_le (hx : g.valid x) (ha : x ≤ g.delta a g.std) (hb : g.delta b g.std ≤ x) :
    g.Window a b x :=
  ⟨hx, g.gap_of_le hx (g.valid_delta _ g.valid_std) ha,
       g.gap_of_le (g.valid_delta _ g.valid_std) hx hb⟩

lemma valid_clip (a b : ℝ) (hx : g.valid x) : g.valid (g.clip a b x) :=
  g.valid_inf (g.valid_sup hx (g.valid_delta _ g.valid_std)) (g.valid_delta _ g.valid_std)

omit [g.Laws] in
lemma clip_le (a b : ℝ) (x : X) : g.clip a b x ≤ g.delta a g.std := inf_le_right

lemma le_clip (h : a ≤ b) (x : X) : g.delta b g.std ≤ g.clip a b x :=
  le_inf le_sup_right (g.delta_antitone _ h)

lemma window_clip (h : a ≤ b) (hx : g.valid x) : g.Window a b (g.clip a b x) :=
  g.window_of_le (g.valid_clip _ _ hx) (g.clip_le ..) (g.le_clip h x)

lemma rank_clip_le (hx : g.valid x) (hy : g.valid y) (a b : ℝ) :
    g.rank (g.clip a b x) (g.clip a b y) ≤ g.rank x y := by
  have hb := g.valid_delta b g.valid_std
  exact (g.rank_inf_le (g.valid_sup hx hb) (g.valid_sup hy hb)
    (g.valid_delta a g.valid_std)).trans (g.rank_sup_le hx hy hb)

variable {g}

lemma Window.mono (hx : g.Window a b x) (ha : c ≤ a) (hb : b ≤ d) : g.Window c d x where
  valid := hx.valid
  lo := g.gap_zero_trans hx.valid (g.valid_delta a g.valid_std) (g.valid_delta c g.valid_std)
    hx.lo (g.gap_delta_of_le g.valid_std ha)
  hi := g.gap_zero_trans (g.valid_delta d g.valid_std) (g.valid_delta b g.valid_std) hx.valid
    (g.gap_delta_of_le g.valid_std hb) hx.hi

lemma Window.rank_clip (hx : g.Window a b x) : g.rank (g.clip a b x) x = 0 := by
  have ha := g.valid_delta a g.valid_std
  have hb := g.valid_delta b g.valid_std
  have h := g.valid_sup hx.valid hb
  have herz : g.rank (x ⊔ g.delta b g.std) x = 0 := by
    rw [sup_comm, g.rank_sup hb hx.valid, hx.hi]
  refine g.rank_zero_trans (g.valid_clip _ _ hx.valid) h hx.valid ?_ herz
  rw [clip, g.rank_comm, g.rank_inf h ha, g.gap_congr_left h hx.valid ha herz, hx.lo]

lemma Window.delta (hx : g.Window a b x) (t : ℝ) : g.Window (t+a) (t+b) (g.delta t x) := by
  have ht := g.valid_delta t hx.valid
  refine ⟨ht, ?_, ?_⟩
  · rw [← g.gap_congr_right ht (g.valid_delta _ (g.valid_delta _ g.valid_std))
      (g.valid_delta _ g.valid_std) (g.rank_delta_delta_add g.valid_std t a),
      g.gap_delta_delta _ hx.valid (g.valid_delta _ g.valid_std), hx.lo]
  · rw [← g.gap_congr_left (g.valid_delta _ (g.valid_delta _ g.valid_std))
      (g.valid_delta _ g.valid_std) ht (g.rank_delta_delta_add g.valid_std t b),
      g.gap_delta_delta _ (g.valid_delta _ g.valid_std) hx.valid, hx.hi]

lemma Window.gap_le (hx : g.Window a b x) (hy : g.Window c d y) :
    g.gap x y ≤ max (d-a) 0 * g.mass := by
  have ha := g.valid_delta a g.valid_std
  have hd := g.valid_delta d g.valid_std
  rw [← g.gap_delta_delta_same g.valid_std a d]
  exact (g.gap_le_left hx.valid ha hy.valid hx.lo).trans
    (g.gap_le_right ha hd hy.valid hy.hi)

lemma Window.gap_delta_zero (hx : g.Window a b x) (hy : g.Window c d y) (ht : d-a ≤ t) :
    g.gap (g.delta t x) y = 0 := by
  refine le_antisymm ?_ (g.gap_nonneg (g.valid_delta t hx.valid) hy.valid)
  have h := (hx.delta t).gap_le hy
  rwa [max_eq_right (by linarith : d-(t+a) ≤ 0), zero_mul] at h

lemma Window.cost_lower (hx : g.Window a b x) : a * g.mass ≤ g.cost x := by
  simpa only [g.cost_delta _ g.valid_std, cost_std, zero_add] using
    g.cost_le hx.valid (g.valid_delta _ g.valid_std) hx.lo

lemma Window.cost_upper (hx : g.Window a b x) : g.cost x ≤ b * g.mass := by
  simpa only [g.cost_delta _ g.valid_std, cost_std, zero_add] using
    g.cost_le (g.valid_delta _ g.valid_std) hx.valid hx.hi

variable (g)

lemma exists_window_pair (hx : g.valid x) (hy : g.valid y) :
    ∃ a b, a ≤ b ∧ g.Window a b x ∧ g.Window a b y := by
  obtain ⟨a, b, hx⟩ := g.exists_window hx
  obtain ⟨c, d, hy⟩ := g.exists_window hy
  refine ⟨min a c, max (min a c) (max b d), le_max_left .., ?_, ?_⟩
  · exact hx.mono (min_le_left ..) ((le_max_left ..).trans (le_max_right ..))
  · exact hy.mono (min_le_right ..) ((le_max_right ..).trans (le_max_right ..))

end Window
end OAI.NumberTheory.Langlands.Digit.Geometry
