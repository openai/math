module

public import OAI.NumberTheory.ABC.HeightPrice.Offers
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.ArchOnly
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.Arithmetic
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Sum

namespace OAI.NumberTheory.ABC.HeightPrice

open Real NumberField
open OAI.NumberTheory.Transcendence Tensor Arith Gauge
open OAI.NumberTheory.ExtendedRiemannHypothesis Price Price.Height

variable {K X : Type} [Field K] [NumberField K]

variable [Finite X]

/-- T has price h, and cheaper tensors F and A save g.
At finite places subtract F, at infinity subtract A; the result
obeys the norm bounds. -/
public structure Patched (H : ColdPrice K) (L : Layout Plane X)
    (T : X → K) (h g : ℝ) (a : Place K → ℝ) (F A : X → K) : Prop where
  fee : H.val L T = ↑h
  fcheap : H.val L F ≤ ↑(h - g)
  acheap : H.val L A ≤ ↑(h - g)
  fin (v : FinPlace K) : Bound (.fin v) (T - F) (a (.fin v))
  inf (w : InfinitePlace K) : Bound (.inf w) (T - A) (a (.inf w))

variable {H : ColdPrice K} {s : Finset Plane} {L : Layout Plane X} {T F A : X → K}
  {h g θ μ : ℝ} {a b : Place K → ℝ}

private theorem Patched.amplify (p : Patched H L T h g a F A)
    (hs : s.Nonempty) (hL : L.supp ⊆ s)
    (hθ : θ ∈ Set.Ioo 0 1) (hg : 2 * toll s + 1 ≤ θ * g)
    (hb : ∀ v, Bound v T (b v)) (hab : ∀ v, a v ≤ b v) (n : ℕ) :
    Patched H (L.pow n) (tpow T n) (n * h) n
      (fun v => n * blend v θ (a v) (b v)) (cut T F n θ) (cut T A n θ) where
  fee := fee_pow p.fee n
  fcheap := cut_fee hs hL p.fee.le p.fcheap hθ.1 hg n
  acheap := cut_fee hs hL p.fee.le p.acheap hθ.1 hg n
  fin v := cut_bound (p.fin v) (hb _) (hab _) hθ.2.le n
  inf w := cut_bound (p.inf w) (hb _) (hab _) hθ.2.le n

private theorem Patched.endgame (p : Patched H L T h g a F A) (ho : ArchOnly H)
    (hs : s.Nonempty) (hL : L.supp ⊆ s)
    (hθ : θ ∈ Set.Ioo 0 1) (hg : 2 * toll s + 1 ≤ θ * (g - 2 * toll s))
    {D : ℝ} (hD : 0 ≤ D)
    (hover : ∀ w, Bound (.inf w) (T - F) (a (.inf w) + D))
    (ha : HasMean a μ)
    (hμ : μ + (θ * D + 3) < -Price.Height.cost K) : False := by
  have ht : toll s < g := by
    have h0 := toll_nonneg H hs
    have := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hg) hθ.1.le
    linarith only [this, h0]
  have hl := fee_lower hs hL p.fee p.fcheap ht
  have hnz : T - F ≠ 0 := fun he => by simp [he] at hl
  -- Integral rescaling with slack at infinity.
  let extra := θ * D + 3
  obtain ⟨c, hc, hi, hw⟩ := rescale hnz (ha.add (hasMean_arch extra)) hμ (by
    intro v x
    rw [ga_fin, add_zero]
    exact p.fin v x)
  let U := c • (T - F)
  let Y := c • (A - F)
  have hu : U ≠ 0 := smul_ne_zero hc hnz
  have hu' : h - toll s ≤ H.real L U := by
    apply WithBot.coe_le_coe.mp
    rw [← H.val_eq_real L hu, show U = c • (T - F) from rfl, fee_smul H L hc]
    exact hl
  have hy : H.val L Y ≤ ↑(H.real L U - (g - 2 * toll s)) := by
    rw [show Y = c • (A - F) from rfl, fee_smul H L hc]
    exact (fee_sub hs hL p.acheap p.fcheap).trans (WithBot.coe_le_coe.mpr (by linarith only [hu']))
  apply ho L hu hi
  intro n
  refine ⟨tpow U n - cut U Y n θ, cut U Y n θ, (sub_add_cancel ..).symm, fun w => ?_, ?_⟩
  · have hc' : (Place.inf w).abv c ≤ exp (-(a (.inf w) + extra)) := by
      simpa only [ga_inf, Place.abv_inf, InfinitePlace.coe_apply] using hw w
    have hU : Bound (.inf w) U (D - extra) :=
      ((hover w).smul hc').mono (by linarith only)
    have hE : Bound (.inf w) (U - Y) (-extra) := by
      rw [show U - Y = c • (T - A) by
        unfold U Y
        rw [← smul_sub, sub_sub_sub_cancel_right]]
      exact ((p.inf w).smul hc').mono (by linarith only)
    exact (cut_bound hE hU (by linarith only [hD]) hθ.2.le n).mono
      (le_of_eq (by rw [blend, ga_inf]; dsimp only [extra]; ring))
  · rw [mul_sub, mul_one]
    exact cut_fee hs hL (H.val_eq_real L hu).le hy hθ.1 hg n

open Filter Topology

-- Auxiliary choices here and in Height.
public theorem small (hμ : μ < 0) (D : ℝ) :
    ∃ θ ∈ Set.Ioo (0 : ℝ) 1, μ + θ * D < 0 := by
  have hc : Continuous (fun t => μ + t * D) := by fun_prop
  have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), μ + t * D < 0 :=
    hc.continuousWithinAt.eventually (gt_mem_nhds (by simpa))
  exact ((eventually_mem_set.mpr (Ioo_mem_nhdsGT zero_lt_one)).and h1).exists

public theorem large (hθ : 0 < θ) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C < n * θ :=
  (tendsto_natCast_atTop_atTop.atTop_mul_const hθ).eventually_gt_atTop _

/-- Impossible to have a large enough gap *and* maintain negative mean
after amplifying. No assumption on the archimedean growth of F. -/
public theorem Patched.obstruction (p : Patched H L T h g a F A) (ho : ArchOnly H)
    (hs : s.Nonempty) (hL : L.supp ⊆ s)
    (hθ : θ ∈ Set.Ioo 0 1) (hg : 2 * toll s + 1 ≤ θ * g)
    (hb : ∀ v, Bound v T (b v)) (hab : ∀ v, a v ≤ b v)
    (ha : HasMean (fun v => blend v θ (a v) (b v)) μ) (hμ : μ < 0) : False := by
  obtain ⟨D, hD, hF⟩ := bound_inf (T - F) (fun w => a (.inf w))
  obtain ⟨θ', hθ', hμ'⟩ := small hμ D
  obtain ⟨n, hn, hg'⟩ := ((large (neg_pos.mpr hμ') (Price.Height.cost K + 3)).and
    (large hθ'.1 (2 * toll s + 1 + θ' * (2 * toll s)))).exists
  refine (p.amplify hs hL hθ hg hb hab n).endgame ho hs ((L.supp_pow n).trans hL)
    hθ' (by linarith only [hg']) (mul_nonneg (Nat.cast_nonneg n) hD)
    (fun w => ?_) (ha.const_mul n) (by linarith only [hn])
  -- F's size overhead D has become n*D.
  exact (cut_bound (hF w) ((hb _).mono (le_add_of_nonneg_right hD))
    (by gcongr; exact hab _) hθ.2.le n).mono (le_of_eq (by unfold blend; ring))

end OAI.NumberTheory.ABC.HeightPrice
