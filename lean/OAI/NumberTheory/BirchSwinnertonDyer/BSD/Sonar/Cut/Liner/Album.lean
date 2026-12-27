module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Cut.Strike
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Independence
import OAI.NumberTheory.BirchSwinnertonDyer.Audio
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.IsAV.Tone
import Mathlib.NumberTheory.LSeries.Injectivity

/-!
# Uniqueness of Euler-log partial sums from absolute convergence
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Cut

namespace Liner

open BSDSpec.Abelian BSDSpec.Sonar Filter Real

variable {ι κ : Type}

/-- Absolute convergence and values of a Dirichlet series. -/
structure Album (n : ι → ℕ) (c : ι → ℝ) (g : ℝ → ℝ) : Prop where
  ladder : Ladder (fun i => log (n i))
  series (x) (hx : 1/2 < x) :
    HasSum (fun i => c i * exp (-x * log (n i))) (g x)

namespace Album

variable {n : ι → ℕ} {c : ι → ℝ} {g : ℝ → ℝ}
variable (h : Album n c g)

private def batch (n : ι → ℕ) (c : ι → ℝ) (k : ℕ) : ℝ :=
  ∑' i : ↥(n ⁻¹' {k}), c i

private lemma group (w : ℕ → ℝ) {v : ℝ} (h : HasSum (fun i => c i * w (n i)) v) :
    HasSum (fun k => batch n c k * w k) v := by
  refine (h.tsum_fiberwise n).congr_fun (fun k => ?_)
  rw [batch, ← tsum_mul_right]
  exact tsum_congr fun i => by rw [show n i = k from i.2]

include h

private lemma zero : batch n c 0 = 0 := by
  have : IsEmpty ↥(n ⁻¹' {0}) := by
    constructor
    intro i
    have p := h.ladder.pos i
    simp [show n i = 0 from i.2] at p
  simp [batch]

private lemma play (x : ℝ) (hx : 1/2 < x) :
    HasSum (LSeries.term (fun k => (batch n c k : ℂ)) x) (g x : ℂ) := by
  have s := group (fun k => exp (-x * log k)) (h.series x hx)
  refine (Complex.hasSum_ofReal.mpr s).congr_fun fun k => ?_
  rw [LSeries.term_def]
  split
  next hk => simp [hk, h.zero]
  next hk =>
    rw [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg,
      Complex.natCast_log, neg_mul, mul_comm (x:ℂ), Complex.exp_neg,
      ← Complex.cpow_def_of_ne_zero (by exact_mod_cast hk), div_eq_mul_inv]

private lemma converges : LSeries.abscissaOfAbsConv (fun k => (batch n c k : ℂ)) < ⊤ := by
  have s : LSeriesSummable _ _ := (h.play 1 (by norm_num)).summable
  exact s.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _)

private lemma cut (y : ℝ) :
    HasSum (fun k => batch n c k * (if log k ≤ y then 1 else 0))
      (front (fun i => log (n i)) c y) :=
  group (fun k => if log k ≤ y then 1 else 0)
    ((h.ladder.front_sum c y).congr_fun fun i => by split <;> simp)

lemma front_eq {m : κ → ℕ} {d : κ → ℝ} {f : ℝ → ℝ} (j : Album m d f) (e : g =ᶠ[atTop] f) :
    front (fun i => log (n i)) c = front (fun i => log (m i)) d := by
  have b : batch n c = batch m d := by
    funext k
    rcases eq_or_ne k 0 with rfl|hk
    · rw [h.zero, j.zero]
    apply Complex.ofReal_injective
    refine LSeries.eq_of_LSeries_eventually_eq h.converges j.converges ?_ hk
    exact (e.and (eventually_gt_atTop (1/2))).mono fun x ⟨he, hx⟩ =>
      ((h.play x hx).tsum_eq.trans (congrArg Complex.ofReal he)).trans (j.play x hx).tsum_eq.symm
  funext y
  exact (h.cut y).unique (b.symm ▸ j.cut y)

end Album

variable {K : Type} [Field K] [NumberField K] {A : Points K}

@[expose] def track (D : EulerProduct K) : ℝ → ℝ :=
  front (time q) (ear q (tones D))

private lemma amp_real (h : A.IsAV) (i) :
    (ear q (tones A.euler) i : ℂ) = amp q (tones A.euler) i := by
  rw [ear, ← Complex.conj_eq_iff_re]
  simp [amp, h.conj_tones]

lemma record (h : A.IsAV) (z : ℂ) (hz : 1/2 < z.re) :
    ∃ u : ℂ,
      HasSum (fun i => ear q (tones A.euler) i * Complex.exp (-z * time q i)) u ∧
        Complex.exp (-u) = A.euler.L (1+z) := by
  simp_rw [amp_real h]
  exact played h.wellTuned z hz

@[expose] def value (D : EulerProduct K) (x : ℝ) := -log (D.L (1+x)).re

lemma plays (h : A.IsAV) (x : ℝ) (hx : 1/2 < x) :
    HasSum (fun i => ear q (tones A.euler) i * exp (-x * time q i)) (value A.euler x) ∧
      A.euler.L (1+x) = Complex.exp (-value A.euler x : ℂ) := by
  obtain ⟨u, s, l⟩ := record h x hx
  simp_rw [← Complex.ofReal_neg, ← Complex.ofReal_mul,
    ← Complex.ofReal_exp, ← Complex.ofReal_mul] at s
  have k := s.map Complex.reCLM Complex.reCLM.continuous
  simp only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re] at k
  have eq := s.unique (Complex.hasSum_ofReal.mpr k)
  have v : value A.euler x = u.re := by
    rw [value, ← l, eq, ← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.ofReal_re, log_exp, neg_neg,
      Complex.ofReal_re]
  rw [v]
  exact ⟨k, by rw [← l, ← eq]⟩

private lemma album (h : A.IsAV) :
    Album (size q) (ear q (tones A.euler)) (value A.euler) :=
  ⟨time_ladder (band K), fun x hx => (plays h x hx).1⟩

lemma track_eq {K' : Type} [Field K'] [NumberField K'] {A' : Points K'}
    (h : A.IsAV) (h' : A'.IsAV)
    (e : ∀ s : ℂ, 3/2 < s.re → A.euler.L s = A'.euler.L s) :
    track A.euler = track A'.euler := by
  apply (album h).front_eq (album h')
  filter_upwards [eventually_gt_atTop (1/2)] with x hx
  rw [value, value, e _ (by simp; linarith)]

end Liner

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Cut
