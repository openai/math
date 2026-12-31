module

import OAI.Analysis.NormEstimates.ProductBound.FiniteProduct
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.Glass

import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic
import OAI.Analysis.Calculus.JetBounds.Derivative
import OAI.Analysis.VectorCalculus.MatrixIdentities
import OAI.Analysis.Calculus.Gevrey.Calculus

/-! # Shear templates

Quantitative details for I "One frequency doubling".

All unit profiles are periodically repeated cutoffs or cutoff lines;
we only need to pay an absolute Gevrey constant for them. The tilt
and mask profiles are designed together. Checking small intervals
around four stretches of phase shows that, around any phase, at
least one of the two has unit absolute slope throughout (safety).
The mask vanishes on target rows.

The shear jet estimate at a variable pitch and amplitude: control
the line profiles at the amplitude (here bounded by constant × pitch
× surge), pull back in the longitudinal coordinate, then differentiate
the shear. The resulting jet cost on the vorticity/impulse matrix has
just **linear** dependence on surge. We also give the explicit Jacobian.
-/

open OAI.Analysis.Calculus.Gevrey OAI.Analysis.Calculus.JetBounds OAI.Analysis.NormEstimates
open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
open Set Filter Real

namespace VorticityPreparation.LayerGeneration.Purify

namespace Plate

variable {x : ℝ}

/-! ## Unit profile specifications -/

/-- Raw profiles with support margin. -/
structure Margin (f : ℝ → ℝ) : Prop where
  lo {x : ℝ} : x ≤ 0.04 → f x = 0
  hi {x : ℝ} : 0.96 ≤ x → f x = 0

variable {f : ℝ → ℝ}

theorem Margin.frac (m : Margin f) (hl : -0.04 ≤ x) (hu : x ≤ 1.04) :
    f (Int.fract x) = f x := by
  rcases lt_or_ge x 0 with h | h
  · rw [← Int.fract_add_one x, Int.fract_eq_self.mpr ⟨by lintrop [hl], by lintrop [h]⟩]
    exact (m.hi (by lintrop [hl])).trans (m.lo (by lintrop [h])).symm
  rcases lt_or_ge x 1 with h' | h'
  · rw [Int.fract_eq_self.mpr ⟨h, h'⟩]
  rw [← Int.fract_sub_one x, Int.fract_eq_self.mpr ⟨by lintrop [h'], by lintrop [hu]⟩]
  exact (m.lo (by lintrop [hu])).trans (m.hi (by lintrop [h'])).symm

theorem Margin.read (m : Margin f) (j : ℤ)
    (hl : -0.04 ≤ x - j) (hu : x - j ≤ 1.04) : f (Int.fract x) = f (x - j) := by
  rw [← Int.fract_sub_intCast x j]
  exact m.frac hl hu

theorem Margin.stamp (m : Margin f) (hf : LocallyGevrey f) :
    ∀ᶠ C in atTop, Stamp C (fun x => f (Int.fract x)) := by
  obtain ⟨r, hr, A, _, jet⟩ := hf.gOn.jetOn (isCompact_Icc (a := 0) (b := 1))
  filter_upwards [eventually_ge_atTop A, eventually_ge_atTop r⁻¹] with C ha hc
  refine ⟨fun _ => congrArg f (Int.fract_add_one _), ?_⟩
  intro k x
  let j := ⌊x⌋
  have lo : 0 ≤ x - j := Int.fract_nonneg _
  have hi : x - j ≤ 1 := (Int.fract_lt_one _).le
  have sj : -(j : ℝ) + x ∈ Icc 0 1 := by rw [neg_add_eq_sub]; exact ⟨lo, hi⟩
  apply JetBoundAt.congr (((jet k _ sj).shift.shrink (by pay [hr, hc])).weaken ha)
  have near := (isOpen_Ioo.preimage (continuous_id.sub continuous_const)).mem_nhds
    (show x - j ∈ Ioo (-0.04) 1.04 from ⟨by lintrop [lo], by lintrop [hi]⟩)
  filter_upwards [near] with y hy
  rw [neg_add_eq_sub]
  exact m.read j hy.1.le hy.2.le

theorem left (a b) (h : x ≤ a - 0.01) : lpCut a b x = 0 :=
  mul_eq_zero_of_left (smoothTransition.zero_of_nonpos (by lintrop [h])) _

theorem right (a b) (h : b + 0.01 ≤ x) : lpCut a b x = 0 :=
  mul_eq_zero_of_right _ (smoothTransition.zero_of_nonpos (by lintrop [h]))

theorem on (a b) (l : a ≤ x) (u : x ≤ b) : lpCut a b x = 1 := by
  rw [lpCut, smoothTransition.one_of_one_le (by lintrop [l]),
    smoothTransition.one_of_one_le (by lintrop [u]), one_mul]

theorem mask : Margin rawMask where
  lo h := by rw [rawMask, left _ _ (by lintrop [h]), left _ _ (by lintrop [h]), add_zero, zero_mul]
  hi h := by rw [rawMask, right _ _ (by lintrop [h]), right _ _ (by lintrop [h]), add_zero, zero_mul]

theorem tilt : Margin rawTilt where
  lo h := by rw [rawTilt, left _ _ (by lintrop [h]), left _ _ (by lintrop [h]), sub_self, zero_mul]
  hi h := by rw [rawTilt, right _ _ (by lintrop [h]), right _ _ (by lintrop [h]), sub_self, zero_mul]

theorem slide : Margin rawSlide :=
  ⟨fun h => left _ _ (by lintrop [h]), fun h => right _ _ (by lintrop [h])⟩

theorem amp₁ : Margin rawF where
  lo h := by rw [rawF, left _ _ (by lintrop [h]), neg_zero]
  hi h := by rw [rawF, right _ _ (by lintrop [h]), neg_zero]

theorem amp₂ : Margin rawG where
  lo h := by rw [rawG, left _ _ (by lintrop [h]), zero_mul]
  hi h := by rw [rawG, right _ _ (by lintrop [h]), zero_mul]

theorem cut (a b : ℝ) : GevreyAt (lpCut a b) x :=
  (gevreyAt_const.add (gevreyAt_const.mul (gevreyAt_id.sub gevreyAt_const))).smoothTransition.mul
    (gevreyAt_const.add (gevreyAt_const.mul (gevreyAt_const.sub gevreyAt_id))).smoothTransition

theorem maskG : ∀ᶠ C in atTop, Stamp C maskProfile := by
  filter_upwards [mask.stamp (fun _ =>
    ((cut ..).add (cut ..)).mul gevreyAt_id)] with C h
  have e : maskProfile = fun x => rawMask (Int.fract (-0.2 + x)) :=
    funext fun _ => by rw [neg_add_eq_sub]; rfl
  rw [e]
  exact ⟨fun x => by rw [← add_assoc, Int.fract_add_one],
    fun k x => (h.jet k (-0.2 + x)).shift⟩

theorem mask_zero (h : OnRows 0.04 x) : maskProfile x = 0 := by
  change rawMask (Int.fract (x - 0.2)) = 0
  obtain ⟨j, h | ⟨b, h⟩⟩ := h
  · unfold dataRow at h
    obtain ⟨l, u⟩ := abs_le.mp h
    rw [mask.read j (by lintrop [l]) (by lintrop [u])]
    exact mask.lo (by lintrop [u])
  cases b <;> dsimp [pilotRow] at h <;> obtain ⟨l, u⟩ := abs_le.mp h <;>
    rw [mask.read j (by lintrop [l]) (by lintrop [u]), rawMask]
  · rw [left _ _ (by lintrop [u]), left _ _ (by lintrop [u])]
    simp
  · rw [right _ _ (by lintrop [l]), left _ _ (by lintrop [u])]
    simp

theorem tilt_lo (j : ℤ) (h : x - j ∈ Icc 0.10 0.41) : tiltProfile x = -(x - j) := by
  change rawTilt (Int.fract x) = _
  rw [tilt.read j (by lintrop [h.1]) (by lintrop [h.2]), rawTilt,
    left _ _ (by lintrop [h.2]), on _ _ h.1 h.2]
  simp

theorem tilt_hi (j : ℤ) (h : x - j ∈ Icc 0.60 0.90) : tiltProfile x = x - j := by
  change rawTilt (Int.fract x) = _
  rw [tilt.read j (by lintrop [h.1]) (by lintrop [h.2]), rawTilt,
    on _ _ h.1 h.2, right _ _ (by lintrop [h.1])]
  simp

theorem mask_slope (j : ℤ) (h : x - j ∈ Icc 0.39 0.62 ∪ Icc 0.88 1.12) :
    maskProfile x = x - 0.2 - j := by
  change rawMask (Int.fract (x - 0.2)) = _
  rcases h with h | h <;>
    rw [mask.read j (by lintrop [h.1]) (by lintrop [h.2]), rawMask]
  · rw [on _ _ (by lintrop [h.1]) (by lintrop [h.2]), left _ _ (by lintrop [h.2]), add_zero, one_mul]
  · rw [right _ _ (by lintrop [h.1]), on _ _ (by lintrop [h.1]) (by lintrop [h.2]), zero_add, one_mul]

theorem safety (x : ℝ) :
    (∃ b, ∀ y, |y - x| ≤ 0.01 → tiltProfile y = tiltProfile x + face b * (y - x)) ∨
    (∀ y, |y - x| ≤ 0.01 → maskProfile y = maskProfile x + (y - x)) := by
  -- Work on an unwrapped phase with .01 margin.
  let j := ⌊x - 0.11⌋
  have l : 0 ≤ x - 0.11 - j := Int.fract_nonneg _
  have u : x - 0.11 - j < 1 := Int.fract_lt_one _
  have refl : |x - x| ≤ 0.01 := by norm_num
  suffices (∃ s, ∀ y, |y - x| ≤ 0.01 → tiltProfile y = face s * (y - j)) ∨
      (∀ y, |y - x| ≤ 0.01 → maskProfile y = y - 0.2 - j) by
    rcases this with ⟨s, h⟩ | h
    · refine .inl ⟨s, ?_⟩; intro y hy; rw [h y hy, h x refl]; ring
    · right; intro y hy; rw [h y hy, h x refl]; lintrop []
  rcases le_total (x - j) 0.40 with h | l
  · refine .inl ⟨true, fun y hy => ?_⟩
    obtain ⟨a, b⟩ := abs_le.mp hy
    rw [tilt_lo j ⟨by lintrop [l, a], by lintrop [h, b]⟩]; simp [face]
  rcases le_total (x - j) 0.61 with h | l
  · right; intro y hy
    obtain ⟨a, b⟩ := abs_le.mp hy
    exact mask_slope j (Or.inl ⟨by lintrop [l, a], by lintrop [h, b]⟩)
  rcases le_total (x - j) 0.89 with h | l
  · refine .inl ⟨false, fun y hy => ?_⟩
    obtain ⟨a, b⟩ := abs_le.mp hy
    rw [tilt_hi j ⟨by lintrop [l, a], by lintrop [h, b]⟩]; simp [face]
  right; intro y hy
  obtain ⟨a, b⟩ := abs_le.mp hy
  exact mask_slope j (Or.inr ⟨by lintrop [l, a], by lintrop [u, b]⟩)

theorem stencil : ∀ᶠ C in atTop, Stencil C := by
  filter_upwards [eventually_ge_atTop 2, maskG,
    tilt.stamp (fun _ => ((cut ..).sub (cut ..)).mul gevreyAt_id),
    slide.stamp (fun _ => cut ..), amp₁.stamp (fun _ => (cut ..).neg),
    amp₂.stamp (fun _ => (cut ..).mul gevreyAt_id)] with C c m t s f g
  refine ⟨c, m, t, s, f, g, mask_zero, tilt_lo, tilt_hi, ?_, ?_, ?_, safety, ?_, ?_, ?_, ?_, ?_⟩
  · intro x j h
    change rawSlide (Int.fract x) = _
    unfold dataRow at h
    obtain ⟨a, b⟩ := abs_le.mp h
    rw [slide.read j (by lintrop [a]) (by lintrop [b])]
    exact left _ _ (by lintrop [b])
  · intro x j b h
    change rawSlide (Int.fract x) = _
    cases b <;> dsimp [pilotRow] at h <;> obtain ⟨a, b⟩ := abs_le.mp h <;>
      rw [slide.read j (by lintrop [a]) (by lintrop [b])] <;>
      exact on _ _ (by lintrop [a]) (by lintrop [b])
  · intro x
    exact ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _),
      ProductBound.le_one (smoothTransition.le_one _) (smoothTransition.nonneg _)
        (smoothTransition.le_one _)⟩
  all_goals intro x h
  · change rawF (Int.fract x) = _
    rw [amp₁.frac (by lintrop [h.1]) (by lintrop [h.2]), rawF, left _ _ (by lintrop [h.2]), neg_zero]
  · change rawF (Int.fract x) = _
    rw [amp₁.frac (by lintrop [h.1]) (by lintrop [h.2]), rawF, on _ _ h.1 h.2]
  · change rawF (Int.fract x) = _
    rw [amp₁.frac (by lintrop [h.1]) (by lintrop [h.2]), rawF, right _ _ (by lintrop [h.1]), neg_zero]
  · change rawG (Int.fract x) = _
    rw [amp₂.frac (by lintrop [h.1]) (by lintrop [h.2]), rawG, left _ _ (by lintrop [h.2]), zero_mul]
  · change rawG (Int.fract x) = _
    rw [amp₂.frac (by lintrop [h.1]) (by lintrop [h.2]), rawG, on _ _ h.1 h.2, one_mul]

end Plate

open scoped FastVector

/-! ## Exact Jacobian -/

section Jacobian

variable {x C : ℝ} {f : ℝ → ℝ}

theorem Stamp.hd (h : Stamp C f) : HasDerivAt f (deriv f x) x :=
  ((h.jet 1 x).smooth.differentiableAt (by simp)).hasDerivAt

theorem Stamp.slow (h : Stamp C f) (D : ℝ) (a : ℝ) :
    HasDerivAt (fun y => a * f (y / D)) (a / D * deriv f (x / D)) x := by
  rw [div_eq_mul_one_div a, mul_assoc, mul_comm (1 / D)]
  exact (h.hd.comp x ((hasDerivAt_id' x).div_const D)).const_mul _

theorem Stamp.fast (h : Stamp C f) (D : ℝ) :
    HasDerivAt (fun y => f (D * y)) (deriv f (D * x) * D) x := by
  exact h.hd.comp x (by simpa only [mul_one] using ((hasDerivAt_id' x).const_mul D))

theorem column {g : ℝ → R3} {v : R3} (i : Fin 3) {X : R3}
    (hd : HasDerivAt g v (X i)) :
    HasFDerivAt (fun Y : R3 => g (Y i)) (outer (𝕜 := ℝ) v (unitVec i)) X := by
  refine (hd.hasFDerivAt.comp X (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro Y
  simp

theorem Stencil.deriv {p : TierBudgets} (st : Stencil C) (g : Shear) (s : Setting p) (X) :
    HasFDerivAt (g.jump s) (outer (𝕜 := ℝ) (g.slope s X) (unitVec g.coord)) X := by
  have stripe : 0 < p.stripe := by payfund []
  cases g with
  | mask =>
    have h := st.mask.slow (x := X 1) p.stripe p.stripe
    rw [div_self stripe.ne', one_mul] at h
    exact column 1 (h.smul_const _)
  | tilt odd =>
    have h := st.tilt.slow (x := X 1) p.stripe (p.stripe * face odd)
    rw [mul_div_cancel_left₀ _ stripe.ne'] at h
    exact column 1 (h.smul_const _)
  | slide => exact column 1 ((st.slide.slow p.stripe _).smul_const _)
  | amplify odd =>
    have hp : 0 < p.ampFreq := by payfund []
    have k := (st.g.fast (x := X (tx odd)) p.ampFreq).div_const p.ampFreq
    rw [mul_div_cancel_right₀ _ hp.ne'] at k
    have j := (st.f.fast (x := X (tx odd)) p.ampFreq).const_mul (s.A / p.ampFreq)
    rw [← mul_assoc, mul_right_comm _ _ p.ampFreq, div_mul_cancel₀ _ hp.ne'] at j
    exact column (tx odd) ((k.smul_const _).add (j.smul_const _))

end Jacobian

namespace Plate
variable {C : ℝ}

/-! ## Pricing the shear -/

theorem line {f : ℝ → ℝ} (h : Stamp C f) (a cost : ℝ) (ha : |a| * C ≤ cost) :
    Engraving C⁻¹ cost (fun t => a * f t) :=
  ⟨(fun x => congrArg _ (h.per x)), fun k x =>
    ((JetBoundAt.const a).smul (h.jet k x)).weaken ha⟩

theorem blank {cost} (h : 0 ≤ cost) : Engraving C⁻¹ cost (fun _ => 0) :=
  ⟨fun _ => rfl, fun _ _ => (JetBoundAt.const _).weaken (by simpa)⟩

variable {p : TierBudgets}

abbrev charge (s : Setting p) (g : Shear) (C : ℝ) :=
  C * (g.pitch p * g.surge s)

structure Priced (s : Setting p) (g : Shear) (C : ℝ) : Prop where
  stencil : Stencil C
  pitch : 0 < g.pitch p
  surge : 1 ≤ g.surge s
  u : Engraving C⁻¹ (charge s g C) (g.u s)
  v : Engraving C⁻¹ (charge s g C) (g.v s)
  hard : 32 * C ^ 2 ≤ p.hard

theorem pitch_interval (g : Shear) :
    g.pitch p ∈ Icc (p.tierBudget 225000)⁻¹ (p.V ^ (0.26 : ℝ)) := by
  unfold Shear.pitch; split <;> constructor <;> payfund []

variable {s : Setting p}

theorem priced (st : Stencil C) (hp : 32 * C ^ 2 ≤ p.hard)
    (leg : LegalPath s) (g : Shear) : Priced s g C := by
  have c := st.big
  have gain := Tuned.gain leg
  have h : 0 < s.h := by payfund [leg.hmin]
  have surge : 1 ≤ g.surge s := by
    unfold Shear.surge
    split
    · payfund [gain.1]
    · payfund [h, leg.hmax]
    · exact le_rfl
  have pitch : 0 < g.pitch p := by payfund [(pitch_interval (p := p) g).1]
  have nn : 0 ≤ charge s g C := by pay [pitch, surge, c]
  refine ⟨st, pitch, surge, ?_, ?_, hp⟩
  · cases g with
    | mask =>
      dsimp [charge, Shear.pitch, Shear.surge]
      exact line st.mask _ _ (by payfund [c])
    | tilt o =>
      dsimp [charge, Shear.pitch, Shear.surge]
      exact line st.tilt _ _ (by payfund [c, norm_face o])
    | slide =>
      dsimp [charge, Shear.pitch, Shear.surge]
      exact line st.slide _ _ (by payfund [c, h])
    | amplify o =>
      rw [show (Shear.amplify o).u s = (fun t => p.ampFreq⁻¹ * ampG t) from
        funext fun t => div_eq_inv_mul ..]
      dsimp [charge, Shear.pitch, Shear.surge]
      exact line st.g _ _ (by payfund [c, gain.1])

  · cases g with
    | amplify o =>
      dsimp [charge, Shear.pitch, Shear.surge]
      exact line st.f _ _ (by payfund [c, gain.1, norm_face o])
    | _ => exact blank nn

variable {g : Shear}

/-- From the unit-profile jets to the physical jump in cells. -/
theorem Priced.jump (h : Priced s g C) (k X) :
    JetBoundAt k 2 (g.pitch p / C) (g.jump s) X (2 * charge s g C) := by
  let L : R3 →L[ℝ] ℝ := (g.pitch p)⁻¹ • EuclideanSpace.proj g.coord
  have sz : ‖L‖ * (g.pitch p / C) ≤ C⁻¹ := by
    rw [show ‖L‖ = _ from norm_smul _ _]
    pay [h.pitch, h.stencil.big, norm_euc_proj_le (𝕜 := ℝ) g.coord]
  have linejet {f} (hf : Engraving C⁻¹ (charge s g C) f) (i) :
      JetBoundAt k 2 (g.pitch p / C) (fun Y => f (0 + L Y) • aim g.axis i) X (charge s g C) := by
    apply ((JetBoundAt.pull L (hf.jet ..) sz).smul (JetBoundAt.const _)).weaken
    simp [aim]
  rw [two_mul]
  convert (linejet h.u 0).add (linejet h.v 1) using 1
  funext Y
  have e := g.yaw_eq s Y
  rw [yaw, Shear.longitude, div_eq_inv_mul] at e
  simp only [zero_add]
  exact (add_left_cancel e).symm

/-- The derivative costs scale like inverse pitch, just as budgeted. -/
theorem Priced.mat (h : Priced s g C) (b k X) :
    JetBoundAt k 2 (g.pitch p / p.hard) (g.mat s b) X (p.hard * g.surge s) := by
  have d := (h.jump (k + 1) X).fderiv_quarter (by pay [h.pitch, h.stencil.big])
  rw [show fderiv ℝ (g.jump s) = _ from funext fun Y => (h.stencil.deriv g s Y).fderiv] at d
  have j (e : ℝ) (he : ‖e‖ = 1) :
      JetBoundAt k 2 (g.pitch p / p.hard) (g.jac s e) X (p.hard * g.surge s) := by
    refine (((JetBoundAt.const _).add (d.const_smul e)).shrink ?_).weaken ?_
    · pay [h.pitch, h.stencil.big, h.hard]
    rw [he, norm_one]
    pay [h.pitch, h.stencil.big, h.surge, h.hard]
  cases b
  · exact (j (-1) (by simp)).map_of_le_one _ norm_transpCLM_le
  · exact j 1 (by simp)

theorem Priced.petit (h : Priced s g C) (leg : LegalPath s) (ne : g ≠ .slide) :
    2 * charge s g C ≤ p.V ^ (0.26 : ℝ) := by
  have c := h.stencil.big
  have hc := h.hard
  cases g <;> dsimp [charge, Shear.pitch, Shear.surge]
  · payfund [c, hc]
  · payfund [c, hc]
  · payfund [c, hc, Tuned.gain leg]
  · contradiction

theorem Priced.ink (h : Priced s g C) (leg : LegalPath s) {f}
    (hf : Engraving C⁻¹ (charge s g C) f) :
    Ink p s.h f := by
  have c := h.stencil.big
  have hc := h.hard
  refine ⟨hf.per, fun k x => ((hf.jet k x).shrink (by payfund [c, hc])).weaken ?_⟩
  by_cases ne : g ≠ .slide
  · have pos : 0 ≤ charge s g C := by pay [c, h.pitch, h.surge]
    payfund [leg.hmin, leg.hmax, pos, h.petit leg ne]
  replace ne := not_ne_iff.mp ne
  subst g
  dsimp [charge, Shear.pitch, Shear.surge]
  payfund [c, hc, leg.hmin]

theorem plates (st : Stencil C) (hp : 32 * C ^ 2 ≤ p.hard)
    (st' : Stencil p.hard) (s : Setting p) (leg : LegalPath s) :
    Plates s p.hard := by
  have h := priced st hp leg
  have short {g : Shear} (ne : g ≠ .slide) (X) : ‖g.jump s X‖ ≤ p.V ^ (0.26 : ℝ) :=
    ((h g).jump 0 X).norm_le.trans ((h g).petit leg ne)
  refine ⟨st', pitch_interval,
    fun g => ⟨(h g).ink leg (h g).u, (h g).ink leg (h g).v⟩,
    ?_, ?_, fun g => (h g).surge, fun g => (h g).mat, ?_, short, ?_⟩
  · intro g X
    rw [Shear.jac, one_smul]
    exact (hasFDerivAt_id X).add (st.deriv g s X)
  · intro g X
    rw [Shear.jac, neg_one_smul, ← sub_eq_add_neg]
    exact (hasFDerivAt_id X).sub (st.deriv g s X)
  · intro o X
    apply ((h (.amplify o)).jump 0 X).norm_le.trans
    dsimp [charge, Shear.pitch, Shear.surge]
    payfund [st.big, hp, Tuned.gain leg]
  · intro g X
    by_cases e : g = .slide
    · subst g
      simp only [Shear.jump, Shear.u, norm_smul, norm_unitVec]
      have hh := st.slide_unit (X 1 / p.stripe)
      payfund [leg.hmin, hh.1, hh.2]
    exact (short e X).trans (by payfund [leg.hmin, leg.hmax])

end Plate

namespace GlassAPI

public theorem stencil : ∃ C, Stencil C := Plate.stencil.exists

/-- Profile prices for all shear operations at common budget `p.hard`. -/
public theorem plates :
    ∀ᶠ p in funded, ∀ s : Setting p, LegalPath s → Plates s p.hard := by
  have ht : Tendsto TierBudgets.hard funded atTop := tendsto_atTop.mpr Tuned.hard_big
  obtain ⟨C, c⟩ := stencil
  filter_upwards [Tuned.hard_big (32 * C ^ 2), ht.eventually Plate.stencil]
    with p hp st using Plate.plates c hp st

end GlassAPI

end VorticityPreparation.LayerGeneration.Purify

end

end OAI.MathematicalPhysics.NavierStokes
