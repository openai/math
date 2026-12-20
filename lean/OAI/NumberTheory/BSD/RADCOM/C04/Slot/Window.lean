module

public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.DepthBasic
public import OAI.NumberTheory.BSD.RADCOM.ST.LogDensity

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Box

open Filter Topology

variable (B A : Box)

/-- Primes giving a one-step downward shift of A into B (on bands). -/
def window : Finset Nat.Primes :=
  logWindow (A.hi - B.hi) (Set.Icc 0 (B.ell - A.ell))

/-- Duration permitted for crossing from B to A. -/
def windowDepth (p : Nat.Primes) : ℝ :=
  A.nuLo * pWeight p * (B.h - A.h)

theorem mem_window {p : Nat.Primes} :
    p ∈ B.window A ↔ A.band.translate (-logPrime p) ≤ B.band := by
  rw [window, mem_logWindow (bddAbove_Icc), Set.mem_Icc, Band.le_def]
  simp only [Band.ell, Band.lo_translate, Band.hi_translate]
  constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith

variable {B A}

theorem windowDepth_nonneg (h : A.h ≤ B.h) (p : Nat.Primes) :
    0 ≤ B.windowDepth A p := by
  have := pWeight_pos p
  have := sub_nonneg.mpr h
  unfold windowDepth
  positivity

theorem windowDepth_eq (B A : Box) (p : Nat.Primes) :
    B.windowDepth A p =
      logPrime p * (A.band.translate (-logPrime p)).nuLo * (B.h - A.h) := by
  rw [windowDepth, pWeight, Band.nuLo_translate, Real.exp_neg, exp_logPrime]
  ring

theorem cross_window (h : A.h ≤ B.h) {p : Nat.Primes} (hp : p ∈ B.window A) :
    Cross p (B.windowDepth A p) B A := by
  refine ⟨-1, ?_⟩
  simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul]
  refine ⟨⟨(mem_window ..).mp hp,h⟩,fun _ ↦ ?_⟩
  have hv : (A.band.translate (-logPrime p)).nuLo ≤ A.nuLo :=
    Real.exp_le_exp.mpr (by simp [(logPrime_pos p).le])
  rw [min_eq_right hv, windowDepth_eq]

/-- For fixed high box, windows of disjoint low boxes are disjoint. -/
theorem disjoint_window_left {C : Box} (h : B.band.Disj C.band) (A : Box) :
    Disjoint (B.window A) (C.window A) :=
  Finset.disjoint_left.mpr fun _ hb hc ↦ Band.not_disj_self _
    (h.mono ((mem_window ..).mp hb) ((mem_window ..).mp hc))

variable (B A)

private theorem tends_left :
    Tendsto (fun z : ℝ ↦ A.hi - (B.hi + z)) atBot atTop := by
  refine tendsto_atTop.2 fun b ↦ ?_
  filter_upwards [eventually_le_atBot (A.hi - B.hi - b)] with z hz
  linarith

private theorem tends_right :
    Tendsto (fun z : ℝ ↦ A.hi + z - B.hi) atTop atTop := by
  refine tendsto_atTop.2 fun b ↦ ?_
  filter_upwards [eventually_ge_atTop (B.hi - A.hi + b)] with z hz
  linarith

theorem eventually_window_left {P : Nat.Primes → Prop} (h : ∀ᶠ p in cofinite, P p) :
    ∀ᶠ z in atBot, ∀ p ∈ (B.translate z).window A, P p := by
  simp only [window, band_translate, Band.hi_translate, Band.ell_translate]
  exact (tends_left B A).eventually (eventually_logWindow bddBelow_Icc h)

theorem eventually_window_right {P : Nat.Primes → Prop} (h : ∀ᶠ p in cofinite, P p) :
    ∀ᶠ z in atTop, ∀ p ∈ B.window (A.translate z), P p := by
  simp only [window, band_translate, Band.hi_translate, Band.ell_translate]
  exact (tends_right B A).eventually (eventually_logWindow bddBelow_Icc h)

theorem tendsto_window_left {w : Nat.Primes → ℝ} {d : ℝ} (hd : LogDensity w d)
    (hell : A.ell ≤ B.ell) :
    Tendsto (fun z ↦ ∑ p ∈ (B.translate z).window A, w p) atBot
      (𝓝 ((B.ell - A.ell)*d)) := by
  simpa only [window, band_translate, Band.hi_translate, Band.ell_translate,
    Function.comp_def, sub_zero] using
    (hd.tendsto_Icc (sub_nonneg.mpr hell)).comp (tends_left B A)

theorem tendsto_window_right {w : Nat.Primes → ℝ} {d : ℝ} (hd : LogDensity w d)
    (hell : A.ell ≤ B.ell) :
    Tendsto (fun z ↦ ∑ p ∈ B.window (A.translate z), w p) atTop
      (𝓝 ((B.ell - A.ell)*d)) := by
  simpa only [window, band_translate, Band.hi_translate, Band.ell_translate,
    Function.comp_def, sub_zero] using
    (hd.tendsto_Icc (sub_nonneg.mpr hell)).comp (tends_right B A)

theorem tendsto_windowDepth_left (hpnt : LogDensity pWeight 1) (hell : A.ell ≤ B.ell) :
    Tendsto (fun z ↦ ∑ p ∈ (B.translate z).window A, (B.translate z).windowDepth A p)
        atBot
      (𝓝 (A.nuLo * (B.ell - A.ell) * (B.h - A.h))) := by
  simpa only [windowDepth, h_translate, ← Finset.sum_mul, ← Finset.mul_sum, mul_one] using
    ((B.tendsto_window_left A hpnt hell).const_mul A.nuLo).mul_const (B.h - A.h)

theorem tendsto_windowDepth_right (hpnt : LogDensity pWeight 1) (hell : A.ell ≤ B.ell) :
    Tendsto (fun z ↦ (∑ p ∈ B.window (A.translate z), B.windowDepth (A.translate z) p) /
        (A.translate z).nuLo)
      atTop (𝓝 ((B.ell - A.ell) * (B.h - A.h))) := by
  simp only [windowDepth, h_translate, ← Finset.sum_mul, ← Finset.mul_sum]
  have hh := B.tendsto_window_right A hpnt hell
  rw [mul_one] at hh
  refine (hh.mul_const _).congr fun z ↦ ?_
  rw [mul_assoc, mul_div_cancel_left₀ _ (by positivity)]

end OAI.NumberTheory.BSD.RADCOM.Box
