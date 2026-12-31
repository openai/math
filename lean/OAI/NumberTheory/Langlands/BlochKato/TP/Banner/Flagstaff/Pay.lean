module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Banner.Flagstaff.Site.Patch
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.Pigment.HueSwatch

/-!
# The cost of the two patches
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Banner.Flagstaff

open Studio

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]

open Y Gait

/-- Pricing inequalities for the patch. C = patch constant,
u = marker price constant, s = number of places.
N is the final exponent. -/
structure Tariff (C : ℝ) (u s N : ℕ) : Prop where
  radius (k : ℕ) (H : ℝ) (hH : 2 ≤ H) :
    H ^ C * (H ^ C * (16 * H ^ u)) ≤ (2 ^ k * H) ^ N
  cost (k : ℕ) (H : ℝ) (hH : 2 ≤ H) :
    ((u : ℝ) * 1 / H + s * (u * (days k + 1) / H)) +
      (C * (1 + s * days k) / H + C * (s * days k) / H) ≤ (2 * 2 ^ k) ^ N / H

lemma tariff {C : ℝ} (hC : 1 ≤ C) (u s : ℕ) : ∃ N, Tariff C u s N := by
  let T := u + 2 * s * (u : ℝ) + C * (1 + 2 * s)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt T (by norm_num : (1 : ℝ) < 2)
  let j := ⌈C⌉₊
  let N := max n (max 10 (j + (j + (4 + u))))
  refine ⟨N, fun k H hH => ?_, fun k H hH => ?_⟩
  · have H₁ : 1 ≤ H := by linarith
    have le : H ^ C ≤ H ^ j := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le H₁ (Nat.le_ceil C)
    calc
      _ ≤ H ^ (j + (j + (4 + u))) := by
        have b : 16 ≤ H ^ 4 := by
          exact (show (16 : ℝ) ≤ 2 ^ 4 by norm_num).trans (by gcongr)
        rw [pow_add, pow_add, pow_add]; gcongr
      _ ≤ H ^ N := pow_le_pow_right₀ H₁ ((le_max_right ..).trans (le_max_right ..))
      _ ≤ _ := pow_le_pow_left₀ (by linarith)
        (le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by norm_num))) _
  · rw [← mul_div_assoc, ← add_div, ← add_div, ← add_div]
    apply div_le_div_of_nonneg_right _ (by linarith)
    have d : 1 ≤ days k :=
      one_le_pow₀ (by simp only [dy, Nat.cast_pow]; apply one_le_pow₀; norm_num)
    calc
      _ ≤ u * days k + s * (u * (days k + days k)) +
          (C * (days k + s * days k) + C * (s * days k)) := by gcongr
      _ = T * days k := by dsimp [T]; ring
      _ ≤ (2 ^ N : ℝ) * (2 ^ k) ^ N := by
        refine mul_le_mul (hn.le.trans (pow_le_pow_right₀ (by norm_num) (le_max_left ..)))
          ?_ (by linarith) (by positivity)
        rw [days, dy, Nat.cast_pow, Nat.cast_ofNat]
        exact pow_le_pow_right₀ (one_le_pow₀ (by norm_num))
          ((le_max_left ..).trans (le_max_right ..))
      _ = _ := (mul_pow ..).symm

namespace Site

variable {D : Cadre K} {dye : D.Pigment} {S : Finset (Place ℚ)}
    {u m N : ℕ} [NeZero m] {C H : ℝ} (c : Site D S)

local notation "low" => dye.low m
local notation "V" => (D.M (Coef.pair m))

private lemma diff {E : Point} {A : Type} [AddCommGroup A] [Module E.R A]
    {P : ℝ → Set A} (b : Scale.Expense.Ball E P)
    {x z r} (hr : 1 ≤ r) (hx : x ∈ P r) (hz : z ∈ P r) :
    x - z ∈ P (16 * r) := by
  have h : -z ∈ P (4 * r) := by simpa using b.zsmul hr (-1) hz
  have e := b.add hr (by linarith : 1 ≤ 4 * r) hx h
  rwa [max_eq_right (by linarith), ← mul_assoc, show (4 : ℝ) * 4 = 16 by norm_num,
    ← sub_eq_add_neg] at e

private lemma two_patch {y : D.X (Coef.pair m) c.page}
    (san : dye.Sane C) (mo : Monotone (D.X (Coef.pair m)))
    {g} (reads : c.Reads g y)
    {r} (hr : 1 ≤ r) (hg : ∀ v ∈ S, g v ∈ low (c.perch v) r)
    (hH : 2 ≤ H) :
    D.E.Force (C * boxVol D.b c.room / H + C * boxVol D.b c.page / H)
      (fun t => t • (y : V) ∈ low c.page (H ^ C * (H ^ C * r))) := by
  have sw := san m
  -- Patch at the grid of cut depths, targeting the room.
  refine (sw.patch c.room_high c.x c.apart c.fee hr y (mo c.page_le y.property) ?_ hH).bind ?_
  · intro p hp
    obtain ⟨v, hv, rfl⟩ := c.mem_grid.mp hp
    exact ⟨_, _, c.extra_cut _, sw.larger (roomy (c.perch_nn v))
      (le_add_of_nonneg_left c.room_nn) hr (hg v hv), reads v hv⟩
  intro t ht
  simp only [mul_smul]
  have esc : 1 ≤ H ^ C := Real.one_le_rpow (by linarith) (zero_le_one.trans sw.one_le)
  -- Patch again at a singleton away from the header, targeting the page.
  refine sw.patch c.page_high c.x (.singleton c.aux_nn) c.rebate
    (one_le_mul_of_one_le_of_one_le esc hr) _
    (Submodule.smul_mem _ (D.E.of t) y.property) ?_ hH
  intro p hp
  obtain rfl := Finset.mem_singleton.mp hp
  refine ⟨c.header, _, c.header_aux, ?_, sub_self (t • (y : V)) ▸ Submodule.zero_mem _⟩
  have e : c.page + Finsupp.single c.x c.header = c.room :=
    sub_eq_iff_eq_add.mp c.page_eq.symm |>.symm
  rwa [e]

/-- If the local answers admit the marker price, we get a price
for any matching page pulse. -/
lemma pay {y : D.X (Coef.pair m) c.page} {r a : ℝ}
    (san : dye.Sane C) (mo : Monotone (D.X (Coef.pair m)))
    (tar : Tariff C u S.card N) (hH : 2 ≤ H) (hr : 1 ≤ r) (ha : 1 ≤ a)
    (f : Place ℚ → ℝ → V)
    (reads : c.Reads (fun v => f v c.h - f (firstPlace S) 1) y)
    (price : ∀ v h, 1 ≤ h →
      D.E.Force (u * h / H) (fun t =>
        t • f v h ∈ low ((h - 1) • tack K c.x (berth v)).1 (r * a * H ^ u))) :
    D.E.Force ((2 * 2 ^ c.k) ^ N / H)
      (fun t => t • (y : V) ∈ low c.page (a * (2 ^ c.k * H) ^ N * r)) := by
  have sw := san m
  have esc : 1 ≤ H ^ C := Real.one_le_rpow (by linarith) (zero_le_one.trans sw.one_le)
  have sz : 1 ≤ r * a * H ^ u := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hr ha) (one_le_pow₀ (by linarith))
  have sg : 1 ≤ 16 * (r * a * H ^ u) := by linarith
  -- Force low local answers, including for normalization.
  have start := (price (firstPlace S) 1 le_rfl).and
    (Point.Force.finset S fun v _ => price v _ c.h_one)
  rw [Finset.sum_const, nsmul_eq_mul] at start
  refine (start.bind ?_).mono (tar.cost c.k H hH)
  rintro t ⟨top, local'⟩
  rw [← c.room_vol, ← c.page_vol]
  refine (c.two_patch san mo (reads.smul (D.E.of t)) sg ?_ hH).imp ?_
  · intro v hv
    simp only [sub_self, zero_smul] at top
    simp only [Pi.smul_apply, smul_sub]
    apply diff (sw.ball (roomy (c.perch_nn v))) sz
    · rw [c.perch_tack]; exact local' v hv
    · exact sw.larger (roomy le_rfl) (c.perch_nn v) sz top
  · intro z hz
    rw [mul_smul]
    refine (sw.ball c.page_high).mono (one_le_mul_of_one_le_of_one_le esc
      (one_le_mul_of_one_le_of_one_le esc sg)) ?_ hz
    calc
      _ = a * (H ^ C * (H ^ C * (16 * H ^ u))) * r := by ring
      _ ≤ _ := by gcongr; exact tar.radius _ _ hH

end Site

end OAI.NumberTheory.Langlands.BlochKato.TP.Banner.Flagstaff
