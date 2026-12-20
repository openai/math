module

public import OAI.NumberTheory.BSD.C14.Separate.Seed

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C14.Separate
open Real

@[money_unfold] def charge (C w a : ℝ) (d : ℕ) : ℝ :=
  C * a * log (100 * w * d / a)

@[money_unfold] def ask (r : ℝ) (k : ℕ) : ℝ :=
  1 / (r ^ 2 * (k + 2 : ℝ) ^ 2)

@[money_unfold] def thin (r : ℝ) (d k : ℕ) : ℝ :=
  1 / (r * d * (k + 1 : ℝ)) ^ 6

@[money_unfold] def rad (s : Seed) (w : ℝ) (k : ℕ) : ℝ :=
  min (2 * s.C / √w) (1 / dy k)

structure Fits (s : Seed) (u : ShaFiniteness.Param) (n d : ℕ) (w a b r : ℝ) : Prop where
  active : s.Active u
  H_dvd : s.H ∣ n
  divides : n ∣ u.D
  npos : 0 < n
  dpos : 0 < d
  width : 1 ≤ w
  apos : 0 < a
  shallow : a ≤ 0.1
  digit : 1 ≤ b
  big : exp 1e50 ≤ r
  cap : r ≤ u.D
  grid : d * (w / (n : ℝ)^2) ≤ a
  charge_le : charge s.C w a d ≤ 1 / r
  wide : (r * d * log (100*w)) ^ 100 * s.H * b * s.C ≤ √w

variable {s : Seed} {u : ShaFiniteness.Param} {n d : ℕ} {w a b r : ℝ}

lemma Fits.round_le (h : Fits s u n d w a b r) (k : ℕ) (hk : dy k ≤ n) :
    τ u ≤ ask r k / 100 := by
  money only [h.cap, h.big, hk, Nat.le_of_dvd u.D_pos h.divides]

lemma Fits.τ_le (h : Fits s u n d w a b r) :
    τ u ≤ 1 / r ^ 2 := by money only [h.cap, h.big]

lemma Fits.rpos (h : Fits s u n d w a b r) : 0 < r := by money only [h.big]

/-- Fixed tester (`f` and `h` held fixed in the final detection). -/
lemma Seed.Active.small (hs : s.Active u) :
    Fits s u u.D 1 s.f (2 * (s.h : ℝ)) s.m s.t := by
  rw [s.h_cast, s.f_cast]
  refine ⟨hs, hs.H_dvd, dvd_refl _, u.D_pos, by decide,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · money only
  · money only
  · money only
  · money only
  · money only
  · money
  · money
  · money only
  · money only

private lemma suppression (w c : ℝ) (hw : exp 1e20 ≤ w) (hc : 1 ≤ c) (k : ℕ) :
    min (2 * c / √w) (1 / dy k) * (k + 1 : ℝ)^30 ≤
      c / √w * log (100*w) ^ 80 := by money

private lemma edge_aux (H C : ℝ) (hw : 1 ≤ w) (hb : 1 ≤ b) (hd : 0 < d)
    (hH : 1 ≤ H) (hc : 1 ≤ C) (hr : exp 1e50 ≤ r)
    (hwide : (r * d * log (100*w)) ^ 100 * H * b * C ≤ √w)
    (k : ℕ) :
    100 * log (H^2) * √√(100 * H * (d * b * min (2 * C / √w) (1 / dy k))) ≤ thin r d k := by
  have big : exp 1e20 ≤ w := by money
  money [suppression w C big hc k]

lemma Fits.edge (h : Fits s u n d w a b r) (k : ℕ) (hk : dy k ≤ n) :
    100 * log ((s.H : ℝ)^2) * √√(18 * s.H * (d * b * rad s w k + 3 / n)) ≤ thin r d k := by
  apply le_trans _ (edge_aux _ _ h.width h.digit h.dpos (by money only) s.cost.1 h.big h.wide k)
  gcongr 3
  · money only
  · change _ ≤ _ * (d * b * rad s w k)
    have floor : 1 / (n : ℝ) ≤ rad s w k := by
      apply le_min
      · money only [h.grid, h.shallow, h.width, h.dpos, h.npos]
      · gcongr
        · have := NeZero.pos (dy k); positivity
    generalize rad s w k = x at *
    generalize s.H = H
    money only [floor, h.digit, h.dpos]

def bridgeWidth (k : ℕ) : ℚ := (dy k : ℚ)^2 / (k : ℚ)^12

@[money_unfold]
def bridgeDepth (k : ℕ) : ℝ := 100 / (k : ℝ)^12

lemma bridgeWidth_cast (k : ℕ) :
    (bridgeWidth k : ℝ) = (dy k : ℝ)^2 / (k : ℝ)^12 := by unfold bridgeWidth; push_cast; rfl

/-- Two-bit doubling comparison. Slots of width growing with grid level. -/
lemma Seed.Active.bridge (hs : s.Active u) {k : ℕ} (hk : s.start ≤ k) (hk' : k ≤ last u) :
    Fits s u (dy k) 2 (bridgeWidth k) (bridgeDepth k) 1 ((k : ℝ)^4) := by
  rw [bridgeWidth_cast]
  refine ⟨hs, s.H_dvd_m.trans (dy_dvd hk), dy_dvd_D hk', NeZero.pos _, by decide,
    ?_, ?_, ?_, le_rfl, ?_, ?_, ?_, ?_, ?_⟩
  · money only [hk]
  · money only [hk]
  · money only [hk]
  · money only [hk]
  · money only [hk']
  · money only [hk]
  · money only [hk]
  · money (budget := 1000000) only [hk]

/-- Large return spans, highly many factors. Allows a range around `wid`. -/
lemma Seed.Active.large (hs : s.Active u) (lo : u.X ^ 1000000000 ≤ w) (hi : w ≤ u.X ^ 4000000000) :
    Fits s u u.D u.d w (2 * u.P ^ (-0.5 : ℝ)) u.W (u.X ^ 40) := by
  refine ⟨hs, hs.H_dvd, dvd_refl _, u.D_pos, u.d_pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · money only [lo]
  · money only
  · money only
  · money only
  · money only
  · money only
  · money only [hi]
  · have hc : 1 ≤ s.C ∧ s.C ≤ u.X := by money only [hs]
    generalize s.C = C at *
    money only [lo, hi, hc]
  · have hc : 1 ≤ s.C ∧ s.C ≤ u.X := by money only [hs]
    have hh : 1 ≤ (s.H : ℝ) ∧ (s.H : ℝ) ≤ u.X := by money only [hs]
    generalize s.H = H at *
    generalize s.C = C at *
    money only [lo, hi, hc, hh]

end OAI.NumberTheory.BSD.C14.Separate
