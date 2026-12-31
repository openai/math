module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DScopeWide

/-!
# Footprint bounds for the short chords

Zone fences for any D wing (including in the crop comparisons).
Cf. ADS, Sect. on coverage and direction of propagation here used
*backwards*, tracing back to a possible input.

* `Tide.fenced_above`: lower depth test persists. For L, O and H
  this compares even the edge of the infinitesimal halo. Indeed,
  depth is nondecreasing backwards to infinitesimal on the chord
  scale. And in shallow water, where such an infinitesimal error
  would be excessive, we have exact monotonicity. For the lip,
  use only tests very shallow (where we again have monotonicity)
  or beyond the row.
* `Tide.fenced_strip`: upper depth test at least `1.01` diameters
  in addition.
* `Tide.fenced_shady`: omit an aperture in addition; we keep even
  the precise aperture since the angular shift is infinitesimal.
* `Tide.whole_above`: end taper excluded.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo

set_option autoImplicit false

public section

open ZoomCalc Scope T.Glide

variable [Request] [Design] [Forecast] [Zoom]
  {a : Ann K} {s : Slip} {f : Sounding} {k : Row} {crop : Bool}
  {b t j : K}

local notation "d" => s.dial

/-! ## Backward movement -/

variable {x y : Vec K} -- output, input

/-- Aperture preserved (for either direction of sighting). -/
theorem Surf.admit_iff (h : Surf a d f y x) (hw : Weather a s) :
    (d).Admit a j y ↔ (d).Admit a j x := by
  obtain ⟨Y, X, ⟨v, hv, rfl, rfl⟩, ⟨u, hu, rfl, rfl⟩, gap⟩ := h.angle
  rw [Dial.admit_chart hw.ann (q := v) hv, Dial.admit_chart hw.ann (q := u) hu]
  have small := hw.chord_high.of_abs_le (gap.trans (le_abs_self _))
  exact ⟨fun ap => ap.perturb s.scale.Δ_pos.le s.scale.Δ.low small,
    fun ap => ap.perturb s.scale.Δ_pos.le s.scale.Δ.low
      (by rw [← neg_sub]; exact small.neg)⟩

/-- Lower depth test persists (including at the lip if very shallow). -/
theorem Wavelet.backward (h : Wavelet a d f k y x)
    (lip : k = .lip → b ≤ 1e-8 * (d).a) (hx : Fuzzy b (a.level x)) :
    Fuzzy b (a.level y) := by
  have diam := s.diam_pos k
  by_cases shall : a.level y ≤ 1e-7 * k.diam d
  · obtain ⟨_, _, _, _, _, gap⟩ := h.gap
    have pos : 0 ≤ k.ℓ d := by
      change 0 ≤ K.sqrt _
      exact K.sqrt_nonneg _
    exact hx.trans_right ((gap (.inl shall)).trans (sub_le_self _ (by positivity)))
  by_cases l : k = .lip
  · subst k
    exact Fuzzy.of_le ((lip rfl).trans (by
      change ¬_ ≤ 1e-7 * (20 * (d).a) at shall
      linarith only [shall, s.scale.a_pos]))
  apply hx.trans
  apply (h.depth l).change (t := 10000000) _ (by norm_num)
  rw [abs_of_pos diam, map_ofNat]
  linarith only [shall, le_abs_self (a.level y)]

/-! ## Zones -/

namespace Tide

variable {w : Wing K} (h : Tide a s.dial f k crop w)

include h

theorem dark_above (deep : 1.01 * k.diam d ≤ b) : Dark w (above a b) := by
  intro x hx lamp
  have diam := s.diam_pos k
  have bad := (Fuzzy.trans_right hx (h.lamp lamp).upper).coeff (by positivity)
    (show (1 : ℝ) < 1001/1000 by norm_num)
  rw [map_div₀, map_ofNat, map_ofNat] at bad
  linarith only [bad, diam, deep]

theorem dark_lip_above (l : k = .lip) (deep : 30 * (d).a ≤ b) : Dark w (above a b) := by
  subst k
  apply h.dark_above
  change 1.01 * (20 * _) ≤ _
  linarith only [deep, s.scale.a_pos]

theorem dark_shady (hj : j ≤ k.rung) : Dark w (shady a d b t j) :=
  fun _ hx lamp => hx.2 ((h.lamp lamp).admit.mono s.scale.Δ_pos.le hj)

theorem fenced_above (lip : k = .lip → b ≤ 1e-8 * (d).a ∨ 30 * (d).a ≤ b) :
    Fenced w (above a b) := by
  by_cases tiny : k = .lip → b ≤ 1e-8 * (d).a
  · exact fun _ _ sw => (h.swoop sw).backward tiny
  · obtain ⟨l, big⟩ := Classical.not_imp.mp tiny
    exact (h.dark_lip_above l ((lip l).resolve_left big)).fenced

theorem fenced_below (deep : 1.01 * k.diam d ≤ t) : Fenced w (below a t) := by
  intro _ _ sw _
  exact Fuzzy.of_le ((h.lamp sw.lamp_start).upper.trans
    (by linarith only [deep, s.diam_pos k]))

theorem fenced_strip (lip : k = .lip → b ≤ 1e-8 * (d).a ∨ 30 * (d).a ≤ b)
    (deep : 1.01 * k.diam d ≤ t) : Fenced w (strip a b t) :=
  (h.fenced_above lip).inter (h.fenced_below deep)

theorem fenced_shady (hw : Weather a s)
    (lip : k = .lip → b ≤ 1e-8 * (d).a ∨ 30 * (d).a ≤ b)
    (deep : 1.01 * k.diam d ≤ t) : Fenced w (shady a d b t j) :=
  fun _ _ sw hx => ⟨h.fenced_strip lip deep sw hx.1,
    fun hy => hx.2 (((h.swoop sw).surf.admit_iff hw).mp hy)⟩

theorem whole_above (hb : 0 ≤ b) (erosion : 0 < k.tier → 5 * shoal d k crop ≤ b) :
    Whole w (above a b) := by
  intro q hx light shine
  by_contra taper
  obtain ⟨bottom, upper⟩ := h.taper light shine taper
  have pos := Fuzzy.nonneg hx hb
  rcases k.tier_range.1.eq_or_lt with base | big
  · linarith only [bottom base.symm, pos, s.diam_pos k]
  · have bad := Fuzzy.coeff hx pos (show (1 : ℝ) < 3/2 by norm_num)
    rw [map_div₀, map_ofNat, map_ofNat] at bad
    have sh : 0 < shoal d k crop := by
      unfold shoal
      split
      · exact mul_pos (by norm_num) s.scale.W_pos
      · exact mul_pos (by norm_num) s.scale.Ldiam_pos
    linarith only [bad, upper big, erosion big, sh]

theorem whole_tier_zero (ht : k.tier = 0) (hb : 0 ≤ b) : Whole w (above a b) :=
  h.whole_above hb fun hp => (hp.ne' ht).elim

/-! ## Outer zone -/

theorem dark_outer (ht : k.tier ≠ 0) : Dark w (outer a d b) := by
  apply h.dark_shady
  cases k
  · exact (ht rfl).elim
  · exact (ht rfl).elim
  · norm_num [Row.rung]
  · norm_num [Row.rung]

theorem whole_outer (hb : 0 ≤ b) : Whole w (outer a d b) := by
  by_cases ht : k.tier = 0
  · exact (h.whole_tier_zero ht hb).sub (fun _ hx => hx.1.1)
  · exact (h.dark_outer ht).whole

omit h in
private theorem tier_zero_door (hw : Weather a s) (ht : k.tier = 0) :
    1.01 * k.diam d ≤ 2 * (d).Ldiam := by
  cases k
  · change 1.01 * (d).lipDiam ≤ _
    linarith only [hw.lipDiam_Ldiam, s.scale.lipDiam_pos]
  · exact mul_le_mul_of_nonneg_right (by norm_num) s.scale.Ldiam_pos.le
  · cases ht
  · cases ht

theorem fenced_door (hw : Weather a s)
    (lip : k = .lip → b ≤ 1e-8 * (d).a ∨ 30 * (d).a ≤ b) (ht : k.tier = 0) :
    Fenced w ((d).door a b) :=
  h.fenced_strip lip (tier_zero_door hw ht)

theorem fenced_outer (hw : Weather a s)
    (lip : k = .lip → b ≤ 1e-8 * (d).a ∨ 30 * (d).a ≤ b) :
    Fenced w (outer a d b) := by
  by_cases ht : k.tier = 0
  · exact h.fenced_shady hw lip (tier_zero_door hw ht)
  · exact (h.dark_outer ht).fenced

end Tide

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo
