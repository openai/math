module
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Residues on a rectangle

The boundary integral is normalized by `1 / (2πi)`.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped Real Topology
open Complex Set Filter MeasureTheory

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Rectangle

def xy (x y : ℝ) : ℂ := x + y * I
@[simp] lemma xy_re (x y : ℝ) : (xy x y).re = x := by simp [xy]
@[simp] lemma xy_im (x y : ℝ) : (xy x y).im = y := by simp [xy]

def verticalEdge (f : ℂ → ℂ) (x c d : ℝ) : ℂ :=
  (∫ t in c..d, f (xy x t)) / (2 * π)

def horizontalEdge (f : ℂ → ℂ) (y a b : ℝ) : ℂ :=
  (∫ t in a..b, f (xy t y)) / (2 * π * I)

def boundaryIntegral (f : ℂ → ℂ) (a b c d : ℝ) : ℂ :=
  verticalEdge f b c d - verticalEdge f a c d + (horizontalEdge f c a b - horizontalEdge f d a b)

def closedRect (a b c d : ℝ) : Set ℂ := (uIcc a b) ×ℂ (uIcc c d)
def innerRect (a b c d : ℝ) : Set ℂ := (Ioo a b) ×ℂ (Ioo c d)

variable {f g : ℂ → ℂ} {a b c d x y : ℝ}

def edges (a b c d : ℝ) := closedRect a b c d \ innerRect a b c d

private lemma mem_verticalEdge (hx : x = a ∨ x = b) (hy : y ∈ uIcc c d) : xy x y ∈ edges a b c d := by
  rcases hx with rfl|rfl <;> simp [edges, closedRect, innerRect, mem_reProdIm, hy]

private lemma mem_horizontalEdge (hy : y = c ∨ y = d) (hx : x ∈ uIcc a b) : xy x y ∈ edges a b c d := by
  rcases hy with rfl|rfl <;> simp [edges, closedRect, innerRect, mem_reProdIm, hx]

lemma verticalEdge_sub (hf : ContinuousOn (fun y => f (xy x y)) (uIcc c d))
    (hg : ContinuousOn (fun y => g (xy x y)) (uIcc c d)) :
    verticalEdge (fun z => f z - g z) x c d = verticalEdge f x c d - verticalEdge g x c d := by
  rw [verticalEdge, verticalEdge, verticalEdge, intervalIntegral.integral_sub hf.intervalIntegrable
    hg.intervalIntegrable, sub_div]

lemma horizontalEdge_sub (hf : ContinuousOn (fun x => f (xy x y)) (uIcc a b))
    (hg : ContinuousOn (fun x => g (xy x y)) (uIcc a b)) :
    horizontalEdge (fun z => f z - g z) y a b = horizontalEdge f y a b - horizontalEdge g y a b := by
  rw [horizontalEdge, horizontalEdge, horizontalEdge, intervalIntegral.integral_sub hf.intervalIntegrable
    hg.intervalIntegrable, sub_div]

lemma verticalEdge_continuousOn {s : Set ℂ} (hf : ContinuousOn f s)
    (hx : ∀ ⦃y⦄, y ∈ uIcc c d → xy x y ∈ s) :
    ContinuousOn (fun y => f (xy x y)) (uIcc c d) :=
  hf.comp' (by unfold xy; fun_prop) hx

lemma horizontalEdge_continuousOn {s : Set ℂ} (hf : ContinuousOn f s)
    (hy : ∀ ⦃x⦄, x ∈ uIcc a b → xy x y ∈ s) :
    ContinuousOn (fun x => f (xy x y)) (uIcc a b) :=
  hf.comp' (by unfold xy; fun_prop) hy

lemma boundaryIntegral_sub (hf : ContinuousOn f (edges a b c d)) (hg : ContinuousOn g (edges a b c d)) :
    boundaryIntegral (fun z => f z - g z) a b c d = boundaryIntegral f a b c d - boundaryIntegral g a b c d := by
  unfold boundaryIntegral
  have V (x : ℝ) (h : x = a ∨ x = b) := verticalEdge_sub (verticalEdge_continuousOn hf (fun ⦃_⦄ => mem_verticalEdge h))
    (verticalEdge_continuousOn hg (fun ⦃_⦄ => mem_verticalEdge h))
  have H (y : ℝ) (h : y = c ∨ y = d) := horizontalEdge_sub (horizontalEdge_continuousOn hf (fun ⦃_⦄ => mem_horizontalEdge h))
    (horizontalEdge_continuousOn hg (fun ⦃_⦄ => mem_horizontalEdge h))
  rw [V b (.inr rfl), V a (.inl rfl), H c (.inl rfl), H d (.inr rfl)]
  abel

lemma boundaryIntegral_mul (m : ℂ) :
    boundaryIntegral (fun z => m * f z) a b c d = m * boundaryIntegral f a b c d := by
  unfold boundaryIntegral verticalEdge horizontalEdge
  simp only [intervalIntegral.integral_const_mul]
  ring

lemma verticalEdge_congr (h : ∀ y ∈ uIcc c d, f (xy x y) = g (xy x y)) :
    verticalEdge f x c d = verticalEdge g x c d := by
  unfold verticalEdge; congr 1; exact intervalIntegral.integral_congr h

lemma horizontalEdge_congr (h : ∀ x ∈ uIcc a b, f (xy x y) = g (xy x y)) :
    horizontalEdge f y a b = horizontalEdge g y a b := by
  unfold horizontalEdge; congr 1; exact intervalIntegral.integral_congr h

lemma boundaryIntegral_congr (h : EqOn f g (edges a b c d)) : boundaryIntegral f a b c d = boundaryIntegral g a b c d :=
  congrArg₂ (·+·) (congrArg₂ (·-·)
    (verticalEdge_congr fun _ hy => h (mem_verticalEdge (.inr rfl) hy))
    (verticalEdge_congr fun _ hy => h (mem_verticalEdge (.inl rfl) hy)))
    (congrArg₂ (·-·)
    (horizontalEdge_congr fun _ hx => h (mem_horizontalEdge (.inl rfl) hx))
    (horizontalEdge_congr fun _ hx => h (mem_horizontalEdge (.inr rfl) hx)))

lemma boundaryIntegral_zero (h : DifferentiableOn ℂ f (closedRect a b c d)) :
    boundaryIntegral f a b c d = 0 := by
  have T := integral_boundary_rect_eq_zero_of_differentiableOn f
    (xy a c) (xy b d) (by simpa only [xy_re, xy_im])
  simp only [xy_re, xy_im, smul_eq_mul] at T
  unfold boundaryIntegral verticalEdge horizontalEdge
  have : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  unfold xy
  linear_combination T

private lemma int_log {l : ℝ → ℂ} (v : ℂ) {m : ℂ} (hm : m ≠ 0)
    (hl : ∀ t, HasDerivAt l v t) (hs : ∀ t, m * l t ∈ slitPlane) :
    v * (∫ t in a..b, (l t)⁻¹) = log (m * l b) - log (m * l a) := by
  have hne (t) := right_ne_zero_of_mul (slitPlane_ne_zero (hs t))
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => log (m * l t)) ?_ ?_
  · intro t _
    have e := (hasDerivAt_log (hs t)).scomp t ((hl t).const_mul m)
    rw [smul_eq_mul, show m * v * (m * l t)⁻¹ = v * (l t)⁻¹ by field_simp] at e
    exact e
  · refine Continuous.intervalIntegrable (continuous_const.mul ?_) _ _
    exact (continuous_iff_continuousAt.mpr (fun t => (hl t).continuousAt)).inv₀ hne

private lemma log_neg_pos {z : ℂ} (h : 0 < z.im) : log (-z) = log z - π * I := by
  simp only [log, norm_neg, arg_neg_eq_arg_sub_pi_of_im_pos h, ofReal_sub]
  ring

private lemma log_neg_neg {z : ℂ} (h : z.im < 0) : log (-z) = log z + π * I := by
  simp only [log, norm_neg, arg_neg_eq_arg_add_pi_of_im_neg h, ofReal_add]
  ring

lemma boundaryIntegral_inv {p : ℂ} (hp : p ∈ innerRect a b c d) :
    boundaryIntegral (fun z => (z-p)⁻¹) a b c d = 1 := by
  obtain ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩ := mem_reProdIm.mp hp
  have co (t : ℝ) : HasDerivAt ofReal 1 t := by simpa using! ofRealCLM.hasDerivAt (x := t)
  have H (y t) : HasDerivAt (fun s => xy s y - p) 1 t :=
    ((co t).add_const _).sub_const _
  have V (x t) : HasDerivAt (fun s => xy x s - p) I t := by
    unfold xy
    simpa only [one_mul] using ((((co t).mul_const I).const_add (x : ℂ)).sub_const p)
  have C := int_log (a := a) (b := b) 1 one_ne_zero (H c)
    (fun _ => Or.inr (by simpa using sub_ne_zero.mpr hc.ne))
  have D := int_log (a := a) (b := b) 1 one_ne_zero (H d)
    (fun _ => Or.inr (by simpa using sub_ne_zero.mpr hd.ne'))
  have B := int_log (a := c) (b := d) I one_ne_zero (V b)
    (fun _ => Or.inl (by simpa using sub_pos.mpr hb))
  have A := int_log (a := c) (b := d) I (neg_ne_zero.mpr one_ne_zero) (V a)
    (fun _ => Or.inl (by simpa using sub_pos.mpr ha))
  simp only [one_mul, neg_mul] at A B C D
  rw [log_neg_pos (by simpa), log_neg_neg (by simpa)] at A
  unfold boundaryIntegral verticalEdge horizontalEdge
  have : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  simp only [one_div]
  linear_combination B - A + C - D

lemma rect_nhds {p : ℂ} (hp : p ∈ innerRect a b c d) :
    closedRect a b c d ∈ 𝓝 p := by
  refine mem_of_superset ((isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds hp) ?_
  intro z hz
  obtain ⟨hx, hy⟩ := mem_reProdIm.mp hz
  exact mem_reProdIm.mpr ⟨Icc_subset_uIcc (Ioo_subset_Icc_self hx),
    Icc_subset_uIcc (Ioo_subset_Icc_self hy)⟩

/-- Rectangle residue theorem for finitely many simple poles. -/
lemma residues {s : Finset ℂ} {r : ℂ → ℂ} (hs : ∀ p ∈ s, p ∈ innerRect a b c d)
    (hf : DifferentiableOn ℂ f (closedRect a b c d \ s))
    (hr : ∀ p ∈ s, Tendsto (fun z => f z * (z-p)) (𝓝[≠] p) (𝓝 (r p))) :
    boundaryIntegral f a b c d = ∑ p ∈ s, r p := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
    rw [Finset.sum_empty]
    exact boundaryIntegral_zero (by simpa using hf)
  | @insert p s hp ih =>
    have hi := hs p (Finset.mem_insert_self ..)
    let j := fun z => r p * (z-p)⁻¹
    let g := fun z => f z - j z
    let u := closedRect a b c d \ s
    let G := Function.update g p ((𝓝[≠] p).limUnder g)
    have dj (z : ℂ) (hz : z ≠ p) : DifferentiableAt ℂ j z := by
      have := sub_ne_zero.mpr hz
      unfold j
      fun_prop
    have dG : DifferentiableOn ℂ G u := by
      apply differentiableOn_update_limUnder_of_isLittleO
      · exact inter_mem (rect_nhds hi) (s.finite_toSet.isClosed.isOpen_compl.mem_nhds hp)
      · refine (hf.mono ?_).sub (fun z hz => (dj z hz.2).differentiableWithinAt)
        intro z hz
        exact ⟨hz.1.1, fun h => (Finset.mem_insert.mp h).elim hz.2 hz.1.2⟩
      · rw [Asymptotics.isLittleO_iff_tendsto]
        · have hz : Tendsto (fun z : ℂ => z - p) (𝓝[≠] p) (𝓝 (p-p)) :=
            tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.sub_const p)
          have hh := ((hr p (Finset.mem_insert_self ..)).sub_const (r p)).sub
            (hz.const_mul (g p))
          simp only [sub_self, mul_zero] at hh
          refine hh.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with z hz'
          have := sub_ne_zero.mpr (show z ≠ p from hz')
          dsimp [g, j]
          field_simp
        · simp [sub_eq_zero]
    have rest : boundaryIntegral G a b c d = ∑ q ∈ s, r q := by
      refine ih (fun q hq => hs q (Finset.mem_insert_of_mem hq)) dG ?_
      intro q hq
      have hqp : q ≠ p := ne_of_mem_of_not_mem hq hp
      have hj := tendsto_nhdsWithin_of_tendsto_nhds (s := {q}ᶜ)
        ((dj q hqp).continuousAt.tendsto.mul (tendsto_id.sub_const q))
      have t := (hr q (Finset.mem_insert_of_mem hq)).sub hj
      simp only [id_eq, sub_self, mul_zero, sub_zero] at t
      refine t.congr' ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds (compl_singleton_mem_nhds hqp)]
        with z (hz : z ≠ p)
      simp [G, hz, g, sub_mul]
    have outside {z} (hz : z ∈ edges a b c d) : z ≠ p :=
      fun e => hz.2 (e.symm ▸ hi)
    have eg : EqOn G g (edges a b c d) := fun _ hz => Function.update_of_ne (outside hz) ..
    have cf : ContinuousOn f (edges a b c d) := hf.continuousOn.mono fun _ hz =>
      ⟨hz.1, fun hm => hz.2 (hs _ hm)⟩
    have cj : ContinuousOn j (edges a b c d) := fun z hz =>
      (dj z (outside hz)).continuousAt.continuousWithinAt
    rw [Finset.sum_insert hp, ← rest, boundaryIntegral_congr eg, boundaryIntegral_sub cf cj]
    unfold j
    rw [boundaryIntegral_mul, boundaryIntegral_inv hi, mul_one]
    abel

end OAI.NumberTheory.ExtendedRiemannHypothesis.Rectangle
