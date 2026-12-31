module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Panel.Coords

/-!
# Rounded maxima

We also use rounded creases for time clocks and miscellaneous trims.
Here `mx ε x y` is a smooth majorant agreeing with `max` if the
arguments differ by `ε` or more. In fact the rounding only occupies
width `ε/20`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Host

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter Set World.Panel
open scoped ContDiff Topology

def mx (ε x y : ℝ) : ℝ := y + ε * bend ((x - y) / ε)

/-- Weight of the first argument. -/
def wx (ε x y : ℝ) : ℝ := deriv bend ((x - y) / ε)

variable {ε x y : ℝ}

lemma wx_mem (ε x y) : wx ε x y ∈ Icc 0 1 := deriv_bend _

lemma left_le_mx (he : 0 < ε) (x y) : x ≤ mx ε x y :=
  sub_le_iff_le_add'.mp ((div_le_iff₀' he).mp (le_bend _))

lemma right_le_mx (he : 0 < ε) (x y) : y ≤ mx ε x y :=
  le_add_of_nonneg_right (mul_nonneg he.le (bend_nonneg _))

private lemma left (he : 0 < ε) (h : 1/20 ≤ (x - y) / ε) : mx ε x y = x := by
  rw [mx, bend_hi h, mul_div_cancel₀ _ he.ne', add_sub_cancel]

private lemma right (h : (x - y) / ε ≤ -(1/20)) : mx ε x y = y := by
  rw [mx, bend_lo h, mul_zero, add_zero]

lemma mx_left (he : 0 < ε) (h : y + ε ≤ x) : mx ε x y = x :=
  left he ((le_div_iff₀ he).mpr (by linarith))

lemma mx_right (he : 0 < ε) (h : x + ε ≤ y) : mx ε x y = y :=
  right ((div_le_iff₀ he).mpr (by linarith))

lemma wx_left (he : 0 < ε) (h : y + ε ≤ x) : wx ε x y = 1 := by
  have h' : 1 / 20 < (x - y) / ε := (lt_div_iff₀ he).mpr (by linarith)
  have hh : bend =ᶠ[𝓝 ((x-y)/ε)] id :=
    (le_mem_nhds h').mono fun _ => bend_hi
  rw [wx, hh.deriv_eq, deriv_id]

lemma wx_right (he : 0 < ε) (h : x + ε ≤ y) : wx ε x y = 0 := by
  have h' : (x - y) / ε < -(1 / 20) := (div_lt_iff₀ he).mpr (by linarith)
  have hh : bend =ᶠ[𝓝 ((x-y)/ε)] fun _ => 0 :=
    (ge_mem_nhds h').mono fun _ => bend_lo
  rw [wx, hh.deriv_eq, deriv_const]

/-- Either an exact branch, or within the narrow strip. -/
lemma mx_cases (he : 0 < ε) (x y) :
    mx ε x y = x ∨ mx ε x y = y ∨
      mx ε x y < x + ε ∧ mx ε x y < y + ε := by
  rcases le_total (1/20) ((x-y)/ε) with h | h
  · exact .inl (left he h)
  right
  rcases le_total ((x-y)/ε) (-(1/20)) with g | g
  · exact .inl (right g)
  right
  have hu := mul_le_mul_of_nonneg_left (bend_small g h).1 he.le
  have hl := (le_div_iff₀ he).mp g
  unfold mx
  constructor <;> linarith only [hu, hl, he]

lemma mx_lt (he : 0 < ε) (x y) : mx ε x y < max x y + ε := by
  have hx : x + ε ≤ max x y + ε := add_le_add_left (le_max_left _ _) _
  rcases mx_cases he x y with h | h | h
  · exact h.trans_lt ((lt_add_of_pos_right _ he).trans_le hx)
  · exact h.trans_lt ((le_max_right ..).trans_lt (lt_add_of_pos_right _ he))
  · exact h.1.trans_le hx

lemma mx_reaches_left (he : 0 < ε) (h : y + ε ≤ mx ε x y) :
    mx ε x y = x := by
  rcases mx_cases he x y with e | e | e
  · exact e
  · rw [e] at h; exact False.elim ((lt_add_of_pos_right y he).not_ge h)
  · exact False.elim (e.2.not_ge h)

lemma mx_reaches_right (he : 0 < ε) (h : x + ε ≤ mx ε x y) :
    mx ε x y = y := by
  rcases mx_cases he x y with e | e | e
  · rw [e] at h; exact False.elim ((lt_add_of_pos_right x he).not_ge h)
  · exact e
  · exact False.elim (e.1.not_ge h)

lemma continuous_mx (ε : ℝ) :
    Continuous (fun p : ℝ × ℝ => mx ε p.1 p.2) :=
  continuous_snd.add (continuous_const.mul (contDiff_bend.continuous.comp
    ((continuous_fst.sub continuous_snd).div_const _)))

section

variable {X : Type*} [TopologicalSpace X] {x : X} {f g : X → ℝ}

lemma continuousAt_mx (ε : ℝ) (hf : ContinuousAt f x) (hg : ContinuousAt g x) :
    ContinuousAt (fun y => mx ε (f y) (g y)) x :=
  (continuous_mx ε).continuousAt.comp (hf.prodMk_nhds hg)

lemma mx_left_germ (he : 0 < ε)
    (hf : ContinuousAt f x) (hg : ContinuousAt g x) (h : g x + ε ≤ f x) :
    (fun y => mx ε (f y) (g y)) =ᶠ[𝓝 x] f := by
  have h' : 1 / 20 < (f x - g x) / ε := (lt_div_iff₀ he).mpr (by linarith)
  exact (((hf.sub hg).div_const ε).eventually (le_mem_nhds h')).mono fun _ => left he

lemma mx_right_germ (he : 0 < ε)
    (hf : ContinuousAt f x) (hg : ContinuousAt g x) (h : f x + ε ≤ g x) :
    (fun y => mx ε (f y) (g y)) =ᶠ[𝓝 x] g := by
  have h' : (f x - g x) / ε < -(1 / 20) := (div_lt_iff₀ he).mpr (by linarith)
  exact (((hf.sub hg).div_const ε).eventually (ge_mem_nhds h')).mono fun _ => right

end

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {x : X} {f g : X → ℝ} {k : ℕ∞ω}

lemma cd_mx (hk : k ≤ ∞) (ε : ℝ)
    (hf : ContDiffAt ℝ k f x) (hg : ContDiffAt ℝ k g x) :
    ContDiffAt ℝ k (fun y => mx ε (f y) (g y)) x :=
  hg.add (contDiffAt_const.mul
    ((contDiff_bend.of_le hk).contDiffAt.comp x ((hf.sub hg).div_const ε)))

lemma fderiv_mx (he : 0 < ε)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    fderiv ℝ (fun y => mx ε (f y) (g y)) x =
      wx ε (f x) (g x) • fderiv ℝ f x + (1 - wx ε (f x) (g x)) • fderiv ℝ g x := by
  have h : HasFDerivAt (fun y => (f y - g y) / ε)
      (ε⁻¹ • (fderiv ℝ f x - fderiv ℝ g x)) x := by
    simp only [div_eq_inv_mul]
    exact (hf.hasFDerivAt.sub hg.hasFDerivAt).const_smul ε⁻¹
  have b := (contDiff_bend.differentiable (by decide) _).hasDerivAt.comp_hasFDerivAt x h
  refine (hg.hasFDerivAt.add (b.const_smul ε)).fderiv.trans ?_
  change _ + ε • (wx ε (f x) (g x) • (ε⁻¹ • _)) = _
  rw [smul_comm ε, smul_inv_smul₀ he.ne', smul_sub, sub_smul, one_smul]
  abel

/-- Only the active branches need to be smooth. -/
lemma cd_mx_active (hk : k ≤ ∞) (he : 0 < ε)
    (hf : ContinuousAt f x) (hg : ContinuousAt g x)
    (hfd : g x < f x + ε → ContDiffAt ℝ k f x)
    (hgd : f x < g x + ε → ContDiffAt ℝ k g x) :
    ContDiffAt ℝ k (fun y => mx ε (f y) (g y)) x := by
  rcases le_or_gt (g x + ε) (f x) with h | h
  · exact (hfd (by linarith)).congr_of_eventuallyEq (mx_left_germ he hf hg h)
  rcases le_or_gt (f x + ε) (g x) with h' | h'
  · exact (hgd h).congr_of_eventuallyEq (mx_right_germ he hf hg h')
  exact cd_mx hk ε (hfd h') (hgd h)

lemma fderiv_mx_active (he : 0 < ε)
    (hf : ContinuousAt f x) (hg : ContinuousAt g x)
    (hfd : g x < f x + ε → DifferentiableAt ℝ f x)
    (hgd : f x < g x + ε → DifferentiableAt ℝ g x) :
    fderiv ℝ (fun y => mx ε (f y) (g y)) x =
      wx ε (f x) (g x) • fderiv ℝ f x + (1 - wx ε (f x) (g x)) • fderiv ℝ g x := by
  rcases le_or_gt (g x + ε) (f x) with h | h
  · rw [(mx_left_germ he hf hg h).fderiv_eq, wx_left he h, sub_self,
      one_smul, zero_smul, add_zero]
  rcases le_or_gt (f x + ε) (g x) with h' | h'
  · rw [(mx_right_germ he hf hg h').fderiv_eq, wx_right he h', sub_zero,
      zero_smul, one_smul, zero_add]
  exact fderiv_mx he (hfd h') (hgd h)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Host
