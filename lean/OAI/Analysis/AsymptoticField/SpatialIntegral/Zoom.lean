module

public import OAI.Analysis.AsymptoticField.SpatialIntegral.Basic
public import OAI.Analysis.AsymptoticField.SpatialIntegral.Param
public import OAI.Analysis.AsymptoticField.VectorOps
import OAI.Analysis.AsymptoticField.SpatialIntegral.Mass
import OAI.Analysis.AsymptoticField.DirectionalJets
import OAI.Analysis.AsymptoticField.Ultrametric
import Mathlib.Topology.MetricSpace.Ultra.Pi

/-!
# Local-to-global integral bound by zooming at variable scales

We want to pay an estimate A times rectangle volume, but only have
**local** estimates A times ball volume against cutoffs. The available
test scale can even vary from point to point, with no coherence requirement.

First do uniform test scale r. By Fubini, average tests with a translated
standard cutoff (mass norm `r^d`).

Now suppose at each nonzero point x we have estimates in some window ending
at a scale r(x) ≤ u; window width uniform in log scale. Choose t below u,
near enough to be in any window ending in (t,u]. Seek a uniform estimate at t.
In any failing ball with cutoff φ, the local scales at all nonzero points
of the product must be ≤ t (else test φ at that point instead). Thus
recurse inside that ball on `φ • f` with new upper bound t. If the available
scales are bounded below uniformly, recursion ends.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section
namespace SpatialIntegral

open Set Metric

section

variable [Scale] {d : ℕ}

variable {Y : Type} {F : ℕ → Type} [Model Y F] [NormedAddCommGroup Y]
  [NormedSpace 𝓡 Y]

/-- Local test bound at one radius. -/
def BallTestBound (x : AsymptoticVector d) (r : ℝ) (f : AsymptoticVector d → Y) (A : ℝ) : Prop :=
  ∀ (φ : AsymptoticVector d → 𝓡), BallTest x r φ →
    ‖spaceIntegral (fun y => φ y • f y)‖ ≤ A * r ^ d

end

variable [Scale] {d : ℕ} {Y : Type} {F : ℕ → Type} [Model Y F]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y F]
variable {f : AsymptoticVector d → Y} {x : AsymptoticVector d} {r A B : ℝ}

/-! ## Ball tests -/

variable {φ : AsymptoticVector d → 𝓡}

theorem BallTest.spaceable (hp : BallTest x r φ) : Spaceable φ :=
  rectSpace hp.reg.ni (fun _ hy => rectBall (hp.small hy))

theorem BallTest.move (hp : BallTest x r φ) {y} (hy : ‖y - x‖ ≤ r) :
    BallTest y r φ where
  reg := hp.reg
  jetNorm := hp.jetNorm
  zero _ hz := by_contradiction fun hn => hz.not_ge (um_trans' (hp.small hn) hy)

omit [ModelVectorSpace Y F] in
theorem BallTestBound.mono (h : BallTestBound x r f A) (hr : 0 < r)
    (hab : A ≤ B) : BallTestBound x r f B :=
  fun φ hp => (h φ hp).trans (mul_le_mul_of_nonneg_right hab (pow_pos hr d).le)

theorem BallTestBound.of_le (hf : NearlyInternal f) (hr : 0 < r)
    (h : ∀ y, ‖y - x‖ ≤ r → ‖f y‖ ≤ A) : BallTestBound x r f A := by
  intro φ hp
  have ha := (norm_nonneg _).trans (h x (by simpa using hr.le))
  apply norm_spaceIntegral_le_ball (hp.reg.ni.smul hf) x hr.le
  · exact fun y hy => hp.small (left_ne_zero_of_smul hy)
  · intro y
    by_cases hy : φ y = 0
    · rw [hy, zero_smul, norm_zero]; exact ha
    exact um_smul_left (hp.cost y) (h y (hp.small hy))

theorem BallTestBound.add {g : AsymptoticVector d → Y}
    (h : BallTestBound x r f A) (k : BallTestBound x r g A)
    (hf : NearlyInternal f) (hg : NearlyInternal g) :
    BallTestBound x r (fun y => f y + g y) A := by
  intro φ hp
  simp only [smul_add]
  rw [spaceIntegral_add ((BallTest.spaceable hp).smul_right hf)
    ((BallTest.spaceable hp).smul_right hg)]
  have : IsUltrametricDist Y := ModelVectorSpace.ultraDist
  exact um_add (h φ hp) (k φ hp)

omit [ModelVectorSpace Y F] in
theorem BallTestBound.smul (h : BallTestBound x r f A) {y s}
    (hp : BallTest y s φ) (hle : r ≤ s) :
    BallTestBound x r (fun z => φ z • f z) A :=
  fun _ hq => by simpa only [mul_smul] using h _ (hq.mul hp hle)

/-! ## Uniform-scale bound -/

theorem mass_ballTest (d : ℕ) (hr : 0 < r) :
    ∃ φ : AsymptoticVector d → 𝓡, BallTest 0 r φ ∧ r ^ d ≤ ‖spaceIntegral φ‖ := by
  obtain ⟨φ, hp⟩ := exists_ballMask (0 : AsymptoticVector d) hr
  refine ⟨φ, hp.toBallTest, (one_mul _).symm.trans_le
    (lower_spaceIntegral (x := 0) hr (BallTest.spaceable hp.toBallTest) hp.nonneg (fun y hy => ?_))⟩
  rw [hp.near (mem_ball_iff_norm.mp hy), norm_one]

private theorem reflect (hp : BallTest 0 r φ) (x) :
    BallTest x r (fun y => φ (-y + x)) := by
  simp only [add_comm _ x]
  exact {
    reg := hp.reg.after ((RegularOn.const x).add RegularOn.id.neg)
    jetNorm y := JetBound.comp_affine x (-ContinuousLinearMap.id 𝓡 _) (hp.jetNorm _)
      (fun v hv => (norm_neg v).trans_le hv)
    zero y hy := hp.zero _ (by rw [sub_zero, ← sub_eq_add_neg, norm_sub_rev]; exact hy)
  }

theorem norm_spaceIntegral_le_zoom_uniform (hf : NearlyInternal f)
    (c : AsymptoticVector d) (R : Fin d → ℝ)
    (hs : ∀ x, f x ≠ 0 → ∀ i, ‖x i - c i‖ ≤ R i)
    (hr : 0 < r) (hle : ∀ i, r ≤ R i)
    (h : ∀ x, BallTestBound x r f A) :
    ‖spaceIntegral f‖ ≤ A * ∏ i, R i := by
  obtain ⟨φ, hp, hm⟩ := mass_ballTest d hr
  obtain ⟨hg, eq⟩ := spaceIntegral_smul_both (rectSpace hf hs) (BallTest.spaceable hp)
  apply le_of_mul_le_mul_left _ (pow_pos hr d)
  apply (mul_le_mul_of_nonneg_right hm (norm_nonneg _)).trans
  rw [← norm_smul, ← eq, ← mul_assoc, mul_comm _ A]
  refine norm_spaceIntegral_le_rect hg.ni
    c R (fun i => hr.le.trans (hle i)) ?_ (fun x => h x _ (reflect hp x))
  intro x hx
  change SRect c R x
  by_contra h
  have e : (fun y => φ (-y + x) • f y) = fun _ => 0 :=
    funext fun y => by_contradiction fun hn =>
      h (SRect.move (hs y (right_ne_zero_of_smul hn)) hle
        (um_symm ((reflect hp x).small (left_ne_zero_of_smul hn))))
  exact hx (by rw [e, spaceIntegral_zero])

/-! ## Recursion -/

/-- The local tests may use a window of scales chosen at each point. The
lower bound `m` for the chosen scales and the fractional window size should
be uniform, but do not affect the bound. -/
theorem norm_spaceIntegral_le_zoom [NeZero d]
    (hf : NearlyInternal f) (c : AsymptoticVector d) (R : Fin d → ℝ)
    (hR : ∀ i, 0 < R i) (hs : ∀ x, f x ≠ 0 → ∀ i, ‖x i - c i‖ ≤ R i)
    (ha : 0 ≤ A) {m τ : ℝ} (hm : 0 < m) (hτ : 1 < τ)
    (h : ∀ x, f x ≠ 0 → ∃ r, m ≤ r ∧ (∀ i, r ≤ R i) ∧
      ∀ r', r / τ < r' → r' < r → BallTestBound x r' f A) :
    ‖spaceIntegral f‖ ≤ A * ∏ i, R i := by
  obtain ⟨b, hb, hb'⟩ := exists_between hτ
  obtain ⟨j, hj⟩ := Finite.exists_min R
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (R j / m) hb
  rw [div_lt_iff₀' hm] at hn
  induction n generalizing f c R with
  | zero =>
    rw [pow_zero, mul_one] at hn
    apply norm_spaceIntegral_le_rect hf c R (fun i => (hR i).le) hs
    intro x
    by_cases hx : f x = 0
    · simpa [hx] using ha
    obtain ⟨_, hr, hr', _⟩ := h x hx
    exact (hn.not_ge (hr.trans (hr' j))).elim
  | succ n ih =>
    have hb₀ := zero_lt_one.trans hb
    let u := R j
    have hu : 0 < u := hR j
    let t := u / b
    have ht : 0 < t := div_pos hu hb₀
    have ht₁ : t ≤ u := div_le_self hu.le hb.le
    have ht₂ : t < m * b ^ n := (div_lt_iff₀ hb₀).mpr (by rwa [mul_assoc, ← pow_succ])
    apply norm_spaceIntegral_le_zoom_uniform hf c R hs ht (fun i => ht₁.trans (hj i))
    intro z φ hp
    by_contra bad
    -- Bad test at radius t: all relevant windows end at or below t.
    apply bad
    rw [show t ^ d = ∏ _ : Fin d, t from by simp]
    refine ih (hp.reg.ni.smul hf) z _ (fun _ => ht)
      (fun x hx => rectBall (hp.small (left_ne_zero_of_smul hx))) ?_ (fun _ => le_rfl) ht₂
    intro x hx
    obtain ⟨r, hmr, hru, hw⟩ := h x (right_ne_zero_of_smul hx)
    have hrt : r ≤ t := by
      by_contra! htr
      have hl : r / τ < t :=
        (div_le_div_of_nonneg_right (hru j) (hb₀.trans hb').le).trans_lt
          (div_lt_div_of_pos_left hu hb₀ hb')
      exact bad (hw t hl htr φ (BallTest.move hp (hp.small (left_ne_zero_of_smul hx))))
    exact ⟨r, hmr, fun _ => hrt, fun t' h₁ h₂ => (hw t' h₁ h₂).smul hp (h₂.le.trans hrt)⟩

end SpatialIntegral

end

end OAI.Analysis.AsymptoticField
