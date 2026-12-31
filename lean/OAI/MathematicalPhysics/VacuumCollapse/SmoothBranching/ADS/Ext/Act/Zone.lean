module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Act.Schedule

/-!
# Zones for activation

Stable spatial zones where we'll maintain accuracy; angular zones
with and without the haze exclusion; footprints for movement.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Act

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Year Set

abbrev back (m : Cut) : ℤ := (m.val : ℤ) - 1

theorem back_mem (m : Cut) : back m ∈ Icc (-1) 31 := by
  unfold back
  exact ⟨by omega, by omega⟩

theorem back_mono : Monotone back :=
  fun _ _ h => sub_le_sub_right (Int.ofNat_le.mpr h) _

theorem back_succ (j : Rank) : back j.succ = j.val := by
  unfold back
  rw [Fin.val_succ, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]

theorem rank_mem (j : Rank) : (j.val : ℤ) ∈ Icc (-1) 31 :=
  back_succ j ▸ back_mem j.succ

theorem station_mem {h : ℝ} (hh : h ∈ stations) : h ∈ Icc 0.05 0.96 :=
  ⟨le_trans (by norm_num) hh.1.le, hh.2.le.trans (by norm_num)⟩

theorem Trim.w_mem (t : Trim) : t.w ∈ Icc 0.982 0.99 :=
  ⟨le_trans (by norm_num) t.w_bounds.1.le, t.w_bounds.2.le⟩

namespace Scene
variable [Zoom] [Request] [Design] [Forecast] (a : Scene)

abbrev buffer : ℝ := 1000 * a.y.B0

/-- Scanner trimmed for stability on discs. -/
def sweep (θ : ℝ) : Set K4 :=
  {x | disc a.buffer x ⊆ a.scan θ}

/-- Zone for accuracy at a position in both current and ahead palettes.
Moves through trims. -/
def zone (t : Trim) (m : Cut) (k : Rank) (v : K) : Set K4 :=
  (a.sweep t.θ \ a.core (back m) t.h v) \ a.shoal (back k.castSucc) t.w v

/-- Angles on which we work during correction steps (`t.h` doubles as
a haze threshold). -/
def bright (t : Trim) (j : Rank) (v : K) (z : Plate.Pt K) : Prop :=
  a.cone t.θ z ∧ (a.plan j).haze v z ≤ K.real t.h

def plume (t : Trim) (j : Rank) (v : K) : Set K4 := a.core j.val t.plume v

def shadow (t : Trim) (j : Rank) (v : K) : Set K4 := a.rim j t.plume v

/-- Lax height for routing information. -/
def air (j : Rank) (v : K) : Set K4 := a.core j.val 0.1 v

/-- Placement and elementary scanner properties needed for zone reasoning. -/
structure Sight : Prop extends a.Verdict where
  sweep_in {θ φ : ℝ} : 0.03 ≤ θ → θ < φ → φ ≤ 0.95 → a.scan φ ⊆ a.sweep θ
  cone_in {θ φ : ℝ} : θ ≤ φ → ∀ {z}, a.cone φ z → a.cone θ z

namespace Sight
variable {a : Scene}
variable {m n : Cut} {i j k l : Rank} {t u : Trim} {v : K} {x : K4}

theorem scan_of_sweep {θ : ℝ} : a.sweep θ ⊆ a.scan θ :=
  fun _ h => h mem_disc_self

theorem zone_sweep : a.zone t m k v ⊆ a.sweep t.θ :=
  fun _ h => h.1.1

theorem plume_mono (he : t ≤ u) : a.plume t j v ⊆ a.plume u j v :=
  patch_anti _ (Trim.plume_strict.antitone he) _

theorem plume_air : a.plume t j v ⊆ a.air j v :=
  patch_anti _ (le_trans (by norm_num) (t.h_lower.trans t.h_plume).le) _

variable (ha : a.Sight)
include ha

theorem sweep_scan : a.sweep t.θ ⊆ a.scan 0.03 := by
  intro x h
  have := ha.sweep_in le_rfl t.θ_bounds.1 t.θ_bounds.2.le (scan_of_sweep h)
  exact scan_of_sweep this

theorem zone_scan : a.zone t m k v ⊆ a.scan 0.03 :=
  zone_sweep.trans ha.sweep_scan

theorem sweep_mono (he : t ≤ u) : a.sweep u.θ ⊆ a.sweep t.θ := by
  obtain h | rfl := he.lt_or_eq
  · exact scan_of_sweep.trans (ha.sweep_in t.θ_bounds.1.le (Trim.θ_strict h) u.θ_bounds.2.le)
  · exact Subset.rfl

theorem zone_mono (he : t ≤ u) (hm : m ≤ n) (hk : k ≤ l) :
    a.zone u n l v ⊆ a.zone t m k v := by
  rintro x ⟨⟨hs, hc⟩, hw⟩
  refine ⟨⟨ha.sweep_mono he hs, fun h => hc ?_⟩, fun h => hw ?_⟩
  · exact ha.terrain.mono (back_mem m).1 (back_mono hm) (back_mem n).2
      (station_mem u.h_mem) v (patch_anti _ (Trim.h_strict.antitone he) v h)
  · exact ha.shoals.mono (back_mem k.castSucc).1 (back_mono (show k.castSucc ≤ l.castSucc from hk))
      (back_mem _).2 u.w_mem v (patch_anti _ (Trim.w_strict.antitone he) v h)

theorem zero_iff : x ∈ a.zone t m 0 v ↔ x ∈ a.sweep t.θ \ a.core (back m) t.h v := by
  have hs : a.shoal (back (0 : Rank).castSucc) t.w v = ∅ :=
    ha.shoals.empty t.w_mem v
  rw [zone, hs, sdiff_empty]

theorem zone_test (hi : i.castSucc ≤ m) : a.zone t m k v ⊆ a.test i v := by
  intro x hx
  refine ⟨ha.zone_scan hx, ?_⟩
  have hx' := ha.zone_mono le_rfl hi le_rfl hx
  exact fun hc => hx'.1.2 (patch_anti _ (station_mem t.h_mem).2 v hc)

theorem zone_testAhead (hl : l ≤ k) : a.zone t m k v ⊆ a.testAhead l v := by
  intro x hx
  refine ⟨ha.zone_scan hx, ?_⟩
  have hx' := ha.zone_mono le_rfl le_rfl hl hx
  exact fun hc => hx'.2 (patch_anti _ t.w_mem.2 v hc)

theorem exit (hs : x ∈ a.scan 0.95)
    (hw : x ∉ a.shoal (back k.castSucc) 0.983 v) :
    x ∈ a.zone t 0 k v := by
  refine ⟨⟨ha.sweep_in t.θ_bounds.1.le t.θ_bounds.2 le_rfl hs, ?_⟩,
    fun h => hw (patch_anti _ t.w_bounds.1.le _ h)⟩
  have : a.core (back 0) t.h v = ∅ :=
    ha.terrain.empty (station_mem t.h_mem) v
  rw [this]
  exact notMem_empty _

/-- Expiry outside plume can draw on claims from before the pass
(window begins with slack). -/
theorem expiry_entry (s : Schedule) {d : ℝ} (h : s.Expiry t k u d) (ht : t ∈ s.window)
    (hx : x ∈ a.zone t s.j.castSucc k v) (hout : x ∉ a.plume u s.j v) :
    x ∈ a.zone s.lo s.j.succ k v := by
  have h0 := ha.zone_mono (s.window_lower ht).le le_rfl le_rfl hx
  refine ⟨⟨h0.1.1, ?_⟩, h0.2⟩
  rw [back_succ]
  exact fun hc => hout (patch_anti _ (s.plume_initial h.window).le _ hc)

theorem bright_mono (he : t ≤ u) {z} (h : a.bright u j v z) :
    a.bright t j v z :=
  ⟨ha.cone_in (Trim.θ_strict.monotone he) h.1,
   h.2.trans (K.real_strictMono.monotone (Trim.h_strict.antitone he))⟩

theorem query {z : Plate.Pt K} (hu : z.2 ⬝ᵥ z.2 = 1)
    (hx : z.1 ∈ a.zone t j.castSucc k v) (hb : a.bright t j v z) :
    Query a.toGeography j v z := by
  refine ⟨hu, ha.zone_test le_rfl hx, ha.cone_in t.θ_bounds.1.le hb.1, hb.2.trans ?_⟩
  have h0 : t.h ≤ 0.99 := t.h_upper.le.trans (by norm_num)
  simpa only [map_ofScientific] using K.real_strictMono.monotone h0

theorem stable_zone (hx : x ∈ a.zone t m k v) {v' y}
    (d : (v', y) ∈ disc a.buffer (v,x)) : y ∈ a.zone t m k v' := by
  have he : (v,x) ∈ disc a.buffer (v',y) := (mem_disc.mp d).sub_symm
  rw [disc_prod] at d
  have hs : y ∈ a.sweep t.θ := (disc_subset d.2).trans (zone_sweep hx)
  refine ⟨⟨hs, fun hc => hx.1.2 ?_⟩, fun hw => hx.2 ?_⟩
  · exact ha.terrain.stable (back_mem _) (station_mem t.h_mem) trivial trivial he hc
  · exact ha.shoals.stable (back_mem _) t.w_mem (ha.sweep_scan hs) (ha.zone_scan hx) he hw

theorem zone_stable (hx : x ∈ a.zone t m k v) : disc a.buffer x ⊆ a.zone t m k v :=
  fun _ hy => ha.stable_zone hx (by rw [disc_prod]; exact ⟨mem_disc_self, hy⟩)

theorem plume_shadow : a.plume t j v ⊆ a.shadow t j v :=
  ha.mantle.inner j t.plume_mem _

theorem shadow_plume (hu : u.plume ≤ t.plume - berth) :
    a.shadow t j v ⊆ a.plume u j v :=
  (ha.mantle.outer j t.plume_mem _).trans (patch_anti _ hu _)

theorem shadow_air : a.shadow t j v ⊆ a.air j v := by
  apply (ha.mantle.outer j t.plume_mem _).trans
  apply patch_anti
  have hb : berth ≤ 4⁻¹ := by
    unfold berth
    rw [← one_div, ← one_div (4 : ℝ)]
    apply one_div_le_one_div_of_le (by norm_num)
    calc
      (4 : ℝ) = 2^2 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by decide)
  have h0 := t.h_lower.trans t.h_plume
  linarith only [hb, h0]

theorem not_air (hq : a.Quiet v x) : x ∉ a.air j v :=
  fun hc => hq.core <|
    ha.terrain.mono (rank_mem j).1 (rank_mem j).2 le_rfl ⟨le_rfl, by norm_num⟩ _
      (patch_anti _ (by norm_num : (0.05 : ℝ) ≤ 0.1) _ hc)

theorem air_away (h : x ∉ a.air j v) : disc a.buffer x ⊆ (a.air j v)ᶜ := by
  intro y hy h'
  refine h (ha.terrain.stable (rank_mem _) ?_ trivial trivial ?_ h')
  · constructor <;> norm_num
  · rw [disc_prod]
    exact ⟨mem_disc_self, (mem_disc.mp hy).sub_symm⟩

theorem plume_away (h : x ∉ a.plume t j v) : disc a.buffer x ⊆ (a.plume t j v)ᶜ := by
  intro y hy h'
  refine h (ha.terrain.stable (rank_mem _) (station_mem t.plume_mem) trivial trivial ?_ h')
  rw [disc_prod]
  exact ⟨mem_disc_self, (mem_disc.mp hy).sub_symm⟩

theorem shadow_away (h : x ∉ a.shadow t j v) : disc a.buffer x ⊆ (a.shadow t j v)ᶜ := by
  intro y hy h'
  exact h (ha.mantle.stable j t.plume_mem _ _ h' (mem_disc.mp hy).sub_symm)

end Sight
end Scene

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Act
