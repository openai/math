module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.ParabolicPairingHodgeSplitting

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.ParabolicPairing
open Topology Filter Complex
open scoped ContDiff ComplexConjugate

open Matrix
open OAI.NumberTheory.Transcendence.MumfordTate.Spec OAI.NumberTheory.Transcendence.MumfordTate.H.VHS

variable {n : Type} [DecidableEq n] [Fintype n]

structure LocalCurrent (n : Type) [DecidableEq n] [Fintype n] where
  B : Pairing n
  F : ℂ → Filtration n
  p : ℤ
  γ : ℂ → n → ℂ
  b : ℂ → n → ℂ

namespace LocalCurrent
variable (S : LocalCurrent n)

def L (z : ℂ) := low S.B S.p (S.F z) (S.γ z)
def H (z : ℂ) := high S.B S.p (S.F z) (S.γ z)
def X := ∂ₚ S.L
def Y := ∂ₘ S.H

def φ (z : ℂ) := S.B.h (S.L z) (S.L z)
def W (z : ℂ) := ∂ₚ S.φ z + S.B.h (S.b z) (S.γ z)

structure Ok (w : ℤ) (z : ℂ) : Prop where
  anti : ∀ z, OAI.NumberTheory.Transcendence.IteratedPeriods.Antipodal S.B w (S.F z)
  hor : Horizontal S.F z
  smooth : ContDiffAt ℝ ∞ S.γ z
  sm_b : ContDiffAt ℝ ∞ S.b z
  dm : ∂ₘ S.γ z = -S.b z
  dp : ∂ₚ S.b z = 0

lemma sum (z : ℂ) : S.γ z = S.H z + S.L z := (add_sub_cancel ..).symm

variable {S} {w : ℤ} {z : ℂ}

namespace Ok

variable (h : S.Ok w z)
include h

lemma pos (t) : S.B.Positive (S.F t) := (h.anti t).1
lemma lo (t) : ReturnEstimates S.B (S.F t) S.p (S.L t) := low_mem (h.pos t)
lemma hi (t) : S.H t ∈ S.F t S.p := high_mem (h.pos t)

lemma high_sm : ContDiffAt ℝ ∞ S.H z := ParabolicPairing.high_sm h.pos h.hor h.smooth
lemma low_sm : ContDiffAt ℝ ∞ S.L z := h.smooth.sub h.high_sm

lemma φ_sm : ContDiffAt ℝ ∞ S.φ z := h_sm _ h.low_sm h.low_sm

lemma W_sm : ContDiffAt ℝ ∞ S.W z :=
  (dd_smooth _ h.φ_sm).add (h_sm _ h.sm_b h.smooth)

lemma dL : DifferentiableAt ℝ S.L z := h.low_sm.differentiableAt (by simp)
lemma dH : DifferentiableAt ℝ S.H z := h.high_sm.differentiableAt (by simp)
lemma db : DifferentiableAt ℝ S.b z := h.sm_b.differentiableAt (by simp)

lemma dX : DifferentiableAt ℝ S.X z :=
  (dd_smooth _ h.low_sm).differentiableAt (by simp)
lemma dY : DifferentiableAt ℝ S.Y z :=
  (dd_smooth _ h.high_sm).differentiableAt (by simp)

lemma ddL (b) : ReturnEstimates S.B (S.F z) (if b then S.p+1 else S.p) (dd b S.L z) :=
  low_dd h.pos h.hor h.dL (.of_forall h.lo) _

lemma ddH (b) : dd b S.H z ∈ S.F z (if b then S.p else S.p-1) :=
  high_dd h.anti h.hor h.dH (.of_forall h.hi) _

lemma dd_sum (b) : dd b S.γ z = dd b S.H z + dd b S.L z :=
  (dd_congr b (.of_forall S.sum)).trans (dd_add _ h.dH h.dL)

lemma dm_low : ∂ₘ S.L z = -S.b z - S.Y z := by
  rw [← h.dm, h.dd_sum, Y, add_sub_cancel_left]

lemma orth : S.B.h (S.L z) (S.Y z) = 0 :=
  (h.lo z).flip (h.ddH true)

lemma W_eq : S.W z = S.B.h (S.L z) (S.X z) + S.B.h (S.b z) (S.H z) := by
  unfold W φ
  rw [dd_h _ h.dL h.dL, Bool.not_false, h.dm_low, S.sum z]
  have e : S.B.h (S.Y z) (S.L z) = 0 := h.lo z _ (h.ddH true)
  simp only [map_sub, map_neg, LinearMap.sub_apply, LinearMap.neg_apply, e, map_add, X]
  ring

end Ok

lemma dm_X (hok : ∀ᶠ z in 𝓝 z, S.Ok w z) : ∂ₘ S.X z = -∂ₚ S.Y z := by
  have h := hok.self_of_nhds
  rw [X, dd_comm _ _ h.low_sm, dd_congr false (hok.mono fun _ g => g.dm_low),
    dd_sub _ h.db.fun_neg h.dY, dd_neg, h.dp, neg_zero, zero_sub]

lemma identity (hok : ∀ᶠ z in 𝓝 z, S.Ok w z) :
    ∂ₘ S.W z = S.B.h (S.X z) (S.X z) - S.B.h (S.Y z) (S.Y z) := by
  have h := hok.self_of_nhds
  have e := dd_congr false (hok.mono fun _ g => g.orth)
  rw [dd_h _ h.dL h.dY, Bool.not_false, h.dm_low, map_sub, map_neg,
    LinearMap.sub_apply, LinearMap.neg_apply, dd_const] at e
  rw [dd_congr true (hok.mono fun _ g => g.W_eq),
    dd_add _ (h_diff _ h.dL h.dX) (h_diff _ h.db h.dH),
    dd_h _ h.dL h.dX, dd_h _ h.db h.dH, Bool.not_true, dm_X hok, map_neg, h.dp, map_zero,
    LinearMap.zero_apply, ← X, ← Y]
  linear_combination -e

lemma real (hok : ∀ᶠ z in 𝓝 z, S.Ok w z) : (∂ₘ S.W z).im = 0 :=
  conj_eq_iff_im.mp (show star _ = _ by rw [identity hok, star_sub, star_h, star_h])

lemma graded (h : S.Ok w z) (ha : ∂ₚ S.γ z ∈ S.F z (S.p - 1))
    (hb : ReturnEstimates S.B (S.F z) (S.p + 1) (S.b z)) :
    S.X z ∈ S.F z (S.p - 1) ∧ ReturnEstimates S.B (S.F z) (S.p + 1) (S.Y z) := by
  constructor
  · rw [X, ← sub_eq_of_eq_add' (h.dd_sum false)]
    exact sub_mem ha (h.ddH false)
  · rw [Y, ← sub_eq_of_eq_add (h.dd_sum true), h.dm]
    exact hb.neg.sub (h.ddL true)

lemma signed (hok : ∀ᶠ z in 𝓝 z, S.Ok w z)
    (ha : ∂ₚ S.γ z ∈ S.F z (S.p - 1))
    (hb : ReturnEstimates S.B (S.F z) (S.p + 1) (S.b z)) :
    let c := -((-1:ℝ)^S.p * (∂ₘ S.W z).re)
    0 ≤ c ∧ (c = 0 → S.X z = 0 ∧ S.Y z = 0) := by
  have h := hok.self_of_nhds
  have pos (p : ℤ) (x) (hx : x ∈ S.F z p) (hl : ReturnEstimates S.B (S.F z) (p+1) x) :
      0 ≤ (-1:ℝ)^p * (S.B.h x x).re ∧ ((-1:ℝ)^p * (S.B.h x x).re = 0 → x = 0) := by
    by_cases h0 : x = 0
    · simp [h0]
    have hp := (h.pos z).pos p x hx h0 hl
    exact ⟨hp.le, fun h' => (hp.ne' h').elim⟩
  obtain ⟨hx, hy⟩ := graded h ha hb
  have ⟨nx, px⟩ := pos _ _ hx (by rw [sub_add_cancel]; exact h.ddL false)
  have ⟨ny, py⟩ := pos S.p (S.Y z) (h.ddH true) hy
  dsimp only
  have e (a b : ℝ) : -((-1)^S.p * (a-b)) = (-1)^(S.p-1) * a + (-1)^S.p * b := by
    rw [zpow_sub₀ (by norm_num), zpow_one]
    ring
  rw [identity hok, sub_re, e, add_eq_zero_iff_of_nonneg nx ny]
  exact ⟨add_nonneg nx ny, fun t => ⟨px t.1, py t.2⟩⟩

lemma deriv_high (h : S.Ok w z) (hx : S.X z = 0) (hy : S.Y z = 0) :
    HasDerivAt S.H (∂ₚ S.γ z) z := by
  rw [h.dd_sum, ← X, hx, add_zero]
  exact hasDerivAt_dp h.dH hy

end LocalCurrent

variable {B : Pairing n} {p : ℤ} {A : Filtration n}

def corr (B : Pairing n) (t u : n → ℂ) : ℂ :=
  B.h u (t+u) + B.h t u

lemma corr_real {t u : n → ℂ} : star (corr B t u) = corr B t u := by
  rw [corr, map_add, star_add, star_add, star_h, star_h, star_h]
  ring

lemma corr_filtered (ha : B.Positive A) {x f u : n → ℂ}
    (hf : f ∈ A p) (hu : ReturnEstimates B A p u) :
    B.h (low B p A x) (low B p A x) + corr B (x-f) u =
      B.h (low B p A (x-f+u)) (low B p A (x-f+u)) := by
  have hl : low B p A (x-f+u) = low B p A x + u := by
    rw [low, low, high, mulVec_add, mulVec_sub, ← high, ← high, ← high,
      high_zero ha hu, high_fix ha hf]
    abel
  have hx : x-f = low B p A x + (high B p A x - f) := by rw [low]; abel
  have hg := sub_mem (high_mem (p := p) (x := x) ha) hf
  rw [hl, hx]
  simp only [corr, map_add, LinearMap.add_apply, hu _ hg, hu.flip hg]
  ring

variable {γ f u t : ℂ → n → ℂ} {z : ℂ}

lemma corr_sm (B : Pairing n) (ht : ContDiffAt ℝ ∞ t z) (hu : ContDiffAt ℝ ∞ u z) :
    ContDiffAt ℝ ∞ (fun z => corr B (t z) (u z)) z :=
  (h_sm B hu (ht.add hu)).add (h_sm B ht hu)

lemma shift (B : Pairing n) (hg : DifferentiableAt ℝ γ z)
    (hf : DifferentiableAt ℂ f z)
    (du : DifferentiableAt ℝ u z) (hu : ∂ₚ u z = 0)
    {b : n → ℂ} (hm : ∂ₘ γ z = -b) :
    B.h b (γ z) =
      (B.h b (f z) - B.h (u z) (∂ₚ γ z - ∂ₚ f z)) +
      ∂ₚ (fun z => corr B (γ z - f z) (u z)) z +
      B.h (b - ∂ₘ u z) (γ z - f z + u z) := by
  have df := hf.restrictScalars ℝ
  have dt := hg.fun_sub df
  have ds := dt.fun_add du
  unfold corr
  rw [dd_add _ (h_diff B du ds) (h_diff B dt du),
    dd_h _ du ds, dd_h _ dt du, dd_add _ dt du, Bool.not_false,
    dd_sub _ hg df, dd_sub _ hg df, dm_zero hf, hu, hm]
  simp
  ring
