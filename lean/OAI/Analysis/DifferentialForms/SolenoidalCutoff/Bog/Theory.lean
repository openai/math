module

public import OAI.Analysis.DifferentialForms.SolenoidalCutoff.Bog.Cartan
public import OAI.Analysis.VectorCalculus.DifferentialOperators
import OAI.Analysis.Calculus.JetBounds.Derivative
import Mathlib.Analysis.InnerProductSpace.Dual
import OAI.Analysis.VectorCalculus.Complex

/-!
# Estimates and identities for the homotopies

All operators satisfy `DifferentialForms.SolenoidalCutoff.Bog.On` on natural input and output domains, a
package of linearity and estimates on finite-order jets. They also satisfy their
familiar differential identities. The constants in the package are uniform in
the number of derivative orders estimated.

Here we prove the properties for trim (composing operator estimates)
and assemble all the estimates with uniform constants.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.Analysis.DifferentialForms

@[expose] public noncomputable section

open Set Filter Metric _root_.MeasureTheory
open scoped ContDiff Topology

namespace SolenoidalCutoff.Bog
open scoped FastNormed FastVector

def trimCost (K r R : ℝ) : ℝ := K * (R / (R - r)) ^ 2

theorem trimCost_half (K : ℝ) {R} (h : 0 < R) :
    trimCost K (R / 2) R = 4 * K := by
  rw [trimCost, sub_half, div_div_eq_mul_div, mul_div_cancel_left₀ _ h.ne']
  ring

variable {𝕜 : Type} [RCLike 𝕜] {a x : R3} {r R : ℝ}
local notation "V₃" => V 3 𝕜

section Estimates

def span (r R : ℝ) := (R - r) / 262144

/-- A cutoff with buffer. -/
structure Cut (a : R3) (u v h : ℝ) (χ : R3 → ℝ) : Prop where
  inner {x : R3} : dist x a ≤ u → χ =ᶠ[𝓝 x] fun _ => 1
  outer {x : R3} : v ≤ dist x a → χ =ᶠ[𝓝 x] fun _ => 0
  smooth : ContDiff ℝ ∞ χ
  pos : 0 < h
  jetNorm {k : ℕ} {x : R3} : JetBoundAt k 2 (4 * h) χ x 36

variable {χ : R3 → ℝ} {u v h : ℝ}

theorem cut_make (hh : 0 < h) (hu : u < r) (hv : R < v) (hr : 0 ≤ r)
    (hw : 4 * h ≤ (R - r) / 8192) : Cut a u v h (cutBall a r R) where
  smooth := contDiff_cutBall
  pos := hh
  jetNorm := (jetAt_cutBall hr (by linarith)).shrink hw
  inner hx := by
    filter_upwards [closedBall_mem_nhds_of_mem (hx.trans_lt hu)] with _ hy
    exact cutBall_one (by linarith) hy
  outer {x} hx := by
    filter_upwards [((continuous_id.dist continuous_const).tendsto x)
      (Ioi_mem_nhds (hv.trans_le hx))] with _ hy
    exact cutBall_zero hr (by linarith) (le_of_lt hy)

def mid (r R : ℝ) := r + 3 * (R - r) / 8

theorem inner_cut (hr : 0 < r) (hR : r < R) :
    Cut a r (mid r R) (span r R) (innerCut a r R) := by
  unfold mid span innerCut
  apply cut_make <;> linarith

theorem outer_cut (hr : 0 < r) (hR : r < R) :
    Cut a (mid r R) R (span r R) (outerCut a r R) := by
  unfold mid span outerCut
  apply cut_make <;> linarith

theorem Cut.grad_inner (c : Cut a u v h χ) (hx : dist x a ≤ u) :
    grad χ =ᶠ[𝓝 x] 0 :=
  (eventuallyEq_diffOp (e := (c.inner hx)) grad_op).trans (Eventually.of_forall (grad_op.const _))

theorem Cut.grad_outer (c : Cut a u v h χ) (hx : v ≤ dist x a) :
    grad χ =ᶠ[𝓝 x] 0 :=
  (eventuallyEq_diffOp (e := (c.outer hx)) grad_op).trans (Eventually.of_forall (grad_op.const _))

theorem grad_of_deriv {k : ℕ} {σ A}
    (hd : JetBoundAt k σ h (fderiv ℝ χ) x A) :
    JetBoundAt k σ h (grad χ) x A := by
  let L : (R3 →L[ℝ] ℝ) ≃ₗᵢ[ℝ] R3 := (InnerProductSpace.toDual ℝ R3).symm
  have he : grad χ = fun y => L (fderiv ℝ χ y) := by
    funext y
    rw [← innerSL_grad]
    exact (L.apply_symm_apply _).symm
  rw [he]
  exact hd.isom L

theorem Cut.grad_jetNorm {k : ℕ} (c : Cut a u v h χ) :
    JetBoundAt k 2 h (grad χ) x (36 / h) := by
  have hd := (c.jetNorm (k := k + 1) (x := x)).fderiv_half
    (mul_pos (by norm_num) c.pos) one_le_two
  rw [show 4 * h / 2 ^ (2 : ℝ) = h by rw [Real.rpow_two]; ring] at hd
  exact grad_of_deriv hd

variable {s t : Set R3}

theorem Cut.body_on (c : Cut a u v h χ) (hs : s.Nonempty)
    (hst : t ∩ closedBall a v ⊆ s) :
    On 𝕜 (body (𝕜 := 𝕜) χ) s t 36 h := by
  refine on_mult c.pos.le hs (scalar 𝕜 V₃) χ (by norm_num) c.smooth
    (fun hσ _ hw _ _ => c.jetNorm.mono le_rfl hσ (hw.trans (by linarith [c.pos]))) ?_
  intro x hx
  rcases lt_or_ge (dist x a) v with hx | hx
  · left
    exact mem_of_superset (inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds_of_mem hx))) hst
  · exact .inr (c.outer hx)

theorem Cut.body_tail_on (c : Cut a u v h χ) :
    On 𝕜 (body (𝕜 := 𝕜) (fun y => χ y - 1)) univ t 37 h := by
  refine on_mult c.pos.le univ_nonempty (scalar 𝕜 V₃) _ (by norm_num)
    (c.smooth.sub contDiff_const) ?_ (fun _ _ => .inl univ_mem)
  intro k σ w hσ _ hw x _
  exact ((c.jetNorm.mono le_rfl hσ (hw.trans (by linarith [c.pos]))).sub
    (JetBoundAt.const 1)).weaken (by norm_num)

theorem Cut.grad_on
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F]
    (c : Cut a u v h χ) (hs : s.Nonempty) (hu : {x | u < dist x a ∧ dist x a < v} ⊆ s)
    (L : Bil 𝕜 R3 E F) :
    On 𝕜 (fun f x => L.map (grad χ x) (f x)) s t (36 / h) h := by
  refine on_mult c.pos.le hs L _ (div_nonneg (by norm_num) c.pos.le)
    (contDiff_grad c.smooth (by simp)) (fun hσ _ hw _ _ => c.grad_jetNorm.mono le_rfl hσ hw) ?_
  intro x hx
  rcases le_or_gt (dist x a) u with hi | hi
  · exact .inr (c.grad_inner hi)
  rcases le_or_gt v (dist x a) with ho | ho
  · exact .inr (c.grad_outer ho)
  · left
    apply mem_nhdsWithin_of_mem_nhds
    exact mem_of_superset (((continuous_id.dist continuous_const).tendsto x)
      (Ioo_mem_nhds hi ho)) hu

def ratio (r R : ℝ) := R / (R - r)
def returnCost : ℝ := 36864 * 36 * 262144
def totalCost : ℝ := 36 + 37 * returnCost + 72 * 262144 * returnCost

abbrev shell (a : R3) (r R : ℝ) := closedBall a R \ ball a r

theorem shell_nonempty (hr : 0 < r) (hR : r < R) :
    (shell a r R).Nonempty := by
  obtain ⟨x, hx⟩ := (NormedSpace.sphere_nonempty (E := R3) (x := a)).mpr hr.le
  have hx' : dist x a = r := hx
  exact ⟨x, hx'.le.trans hR.le, not_lt_of_ge hx'.ge⟩

theorem source_on (hr : 0 < r) (hR : r < R) (hs : shell a r R ⊆ s) :
    On 𝕜 (source (𝕜 := 𝕜) (outerCut a r R)) s t (36 / span r R) (span r R) := by
  refine (outer_cut hr hR).grad_on ((shell_nonempty hr hR).mono hs) ?_ (bDot 𝕜)
  rintro x ⟨hi, ho⟩
  exact hs ⟨ho.le, not_lt_of_ge ((show r ≤ mid r R by unfold mid; linarith).trans hi.le)⟩

theorem bogDiv_on (hR : 0 < R) :
    On 𝕜 (bogDiv (𝕜 := 𝕜) a R) (inputs a R) univ (36864 * R) (R / 32768) := by
  rw [bogDiv_eq]
  exact bog_on hR _ _

theorem return_on (hr : 0 < r) (hR : r < R) (hs : shell a r R ⊆ s) :
    On 𝕜 (returnField (𝕜 := 𝕜) a r R) s univ (returnCost * ratio r R) (span r R) := by
  have he : returnCost * ratio r R = (36864 * R) * (36 / span r R) := by
    unfold returnCost ratio span
    rw [div_div_eq_mul_div]
    ring
  rw [he]
  exact ((bogDiv_on (hr.trans hR)).shrink (by unfold span; linarith)).comp
    (source_on hr hR hs)

theorem cost_bound (hr : 0 < r) (hR : r < R) :
    36 + 37 * (returnCost * ratio r R) +
      36 / span r R * ((2 * R) * (returnCost * ratio r R)) ≤ trimCost totalCost r R := by
  have h : 1 ≤ ratio r R := (le_div_iff₀ (sub_pos.mpr hR)).mpr (by linarith)
  rw [trimCost, totalCost, ← ratio, add_mul, add_mul]
  apply add_le_add (add_le_add (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ h)) ?_)
  · unfold ratio span
    rw [div_div_eq_mul_div]
    exact le_of_eq (by ring)
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_self_pow₀ h (by decide))
      (by unfold returnCost; norm_num)

theorem total_lower : 262144 ≤ totalCost := by norm_num [totalCost, returnCost]

theorem trim_on (hr : 0 < r) (hR : r < R)
    (hs : shell a r R ⊆ s) (hst : t ∩ closedBall a R ⊆ s) :
    On 𝕜 (trim (𝕜 := 𝕜) a r R) s t (trimCost totalCost r R) ((R - r) / totalCost) := by
  have hR' := (hr.trans hR).le
  have hne := (shell_nonempty hr hR).mono hs
  have hb := (outer_cut hr hR).body_on (𝕜 := 𝕜) hne hst
  have hg := return_on (𝕜 := 𝕜) hr hR hs
  have hp := (starCurl_on hR').shrink (by unfold span; linarith)
    |>.comp (hg.restrict (subset_univ (closedBall a R)))
  have hw : On 𝕜 (wedge (𝕜 := 𝕜) (innerCut a r R)) (closedBall a R) t
      (36 / span r R) (span r R) := by
    refine (inner_cut hr hR).grad_on (nonempty_closedBall.mpr hR') ?_ (bCross 𝕜)
    rintro x ⟨-, ho⟩
    exact ho.le.trans (by unfold mid; linarith)
  rw [show trim a r R (𝕜 := 𝕜) = _ from funext trim_eq]
  exact hb.plus ((inner_cut hr hR).body_tail_on.comp hg)
    |>.plus (hw.comp hp) |>.weaken hne (cost_bound hr hR)
    |>.shrink (div_le_div_of_nonneg_left (sub_nonneg.mpr hR.le) (by norm_num) total_lower)

section
variable
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F]

theorem finalize_star {L : (R3 → E) → R3 → F} (hR : 0 < R)
    (h : On 𝕜 L (closedBall a R) t (2 * R) R) :
    On 𝕜 L (closedBall a R) t (totalCost * R) R :=
  h.weaken (nonempty_closedBall.mpr hR.le) (by gcongr; linarith [total_lower])

theorem finalize_bog (hR : 0 < R) (L : Bil 𝕜 R3 E F) (n : ℕ) :
    On 𝕜 (bog a R (L.map · ·) n) (inputs a R) univ (totalCost * R) (R / totalCost) :=
  (bog_on hR L n).weaken (nonempty_closedBall.mpr (by positivity))
    (by gcongr; linarith [total_lower]) |>.shrink (by gcongr; linarith [total_lower])

end

theorem totalCost_le : totalCost ≤ 1e40 := by norm_num [totalCost, returnCost]

theorem one_le_totalCost : 1 ≤ totalCost := le_trans (by norm_num) total_lower

theorem totalCost_pos : 0 < totalCost := zero_lt_one.trans_le one_le_totalCost

variable (𝕜)

theorem starGrad_est (a : R3) {R : ℝ} (hR : 0 < R) :
    On 𝕜 (starGrad (𝕜 := 𝕜) a) (closedBall a R) (closedBall a R) (totalCost * R) R :=
  finalize_star hR (starGrad_on hR.le)

theorem starCurl_est (a : R3) {R : ℝ} (hR : 0 < R) :
    On 𝕜 (starCurl (𝕜 := 𝕜) a) (closedBall a R) (closedBall a R) (totalCost * R) R :=
  finalize_star hR (starCurl_on hR.le)

theorem starDiv_est (a : R3) {R : ℝ} (hR : 0 < R) :
    On 𝕜 (starDiv (𝕜 := 𝕜) a) (closedBall a R) (closedBall a R) (totalCost * R) R :=
  finalize_star hR (starDiv_on hR.le)

theorem bogCurl_est (a : R3) {R : ℝ} (hR : 0 < R) :
    On 𝕜 (bogCurl (𝕜 := 𝕜) a R) (closedBall a (3 * R)) univ (totalCost * R) (R / totalCost) := by
  rw [bogCurl_eq]
  exact finalize_bog hR _ _

theorem bogDiv_est (a : R3) {R : ℝ} (hR : 0 < R) :
    On 𝕜 (bogDiv (𝕜 := 𝕜) a R) (closedBall a (3 * R)) univ (totalCost * R) (R / totalCost) := by
  rw [bogDiv_eq]
  exact finalize_bog hR _ _

theorem trim_full (a : R3) {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    On 𝕜 (trim (𝕜 := 𝕜) a r R) (closedBall a R) univ (trimCost totalCost r R) ((R - r) / totalCost) :=
  trim_on hr hR sdiff_subset inter_subset_right

theorem trim_tail (a : R3) {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    On 𝕜 (trim (𝕜 := 𝕜) a r R) (closedBall a R \ ball a r) (ball a r)ᶜ
      (trimCost totalCost r R) ((R - r) / totalCost) :=
  trim_on hr hR subset_rfl (fun _ h => ⟨h.2, h.1⟩)

end Estimates

/-!
## Trim is solenoidal

See the explanation at `trim`. For C¹ data we shouldn't apply the classical
div-of-curl identity to an expression which might not be C²: instead we expand
the relevant terms so that only one derivative is used on the data.
-/

variable {f g : R3 → V 3 𝕜} {χ : R3 → ℝ} {u v h : ℝ}

theorem div_body (hc : DifferentiableAt ℝ χ x) (hf : DifferentiableAt ℝ f x) :
    coordDivergence (body χ f) x = source χ f x + χ x • (coordDivergence f x : 𝕜) := by
  have hc' : DifferentiableAt ℝ (fun y => (χ y : 𝕜)) x :=
    RCLike.ofRealCLM.differentiableAt.comp _ hc
  have he : body χ f = fun y => (χ y : 𝕜) • f y := by
    funext y
    simp [body]
  rw [he, coordDivergence_op.smul hc' hf, divgSym, grad_ofReal, source]
  simp [RCLike.real_smul_eq_coe_mul]

theorem Cut.vec_grad (c : Cut a u v h χ) :
    DifferentiableAt ℝ (fun y => ofRealVec 𝕜 (grad χ y)) x :=
  (ofRealVec 𝕜).differentiableAt.comp _
    ((contDiff_grad c.smooth (k := 1) (by norm_num)).differentiable one_ne_zero _)

theorem Cut.div_wedge (c : Cut a u v h χ) (hf : DifferentiableAt ℝ f x) :
    coordDivergence (wedge χ f) x = -source χ (curl f) x := by
  unfold wedge
  rw [coordDivergence_cross c.vec_grad hf, curl_ofRealVec,
    curl_grad ((c.smooth.of_le (nat_le_infty 2)).contDiffAt)]
  simp [source]

theorem smooth_starCurl (hg : ContDiff ℝ 1 g) :
    ContDiff ℝ 1 (starCurl a g) :=
  contDiff_iff_contDiffAt.mpr fun x =>
    (starCurl_on (R := dist x a) dist_nonneg).smooth (by simp)
      (fun _ _ => hg.contDiffAt) x (mem_closedBall.mpr le_rfl)

theorem curl_restore (hg : ContDiff ℝ 1 g)
    (hd : EqOn (coordDivergence g) 0 (closedBall a v)) (hx : x ∈ closedBall a v) :
    curl (starCurl a g) x = g x := by
  rw [curl_starCurl (fun _ _ => hg.contDiffAt),
    (starDiv_on (dist_nonneg.trans (mem_closedBall.mp hx))).eq_zero hd hx, Pi.zero_apply, sub_zero]

/-- Restore a solenoidal field on the inside, while remaining solenoidal. -/
def restore (a : R3) (χ : R3 → ℝ) (g : R3 → V₃) :=
  body χ g + wedge χ (starCurl a g)

theorem Cut.restore_solution (c : Cut a u v h χ) (hg : ContDiff ℝ 1 g)
    (hd : EqOn (coordDivergence g) 0 (closedBall a v)) (x : R3) :
    DifferentiableAt ℝ (restore a χ g) x ∧ coordDivergence (restore a χ g) x = 0 := by
  have hc := c.smooth.differentiable (by simp) x
  have h₁ := hg.differentiable one_ne_zero x
  have h₂ := (smooth_starCurl (a := a) hg).differentiable one_ne_zero x
  have hb : DifferentiableAt ℝ (body χ g) x := hc.smul h₁
  have hw : DifferentiableAt ℝ (wedge χ (starCurl a g)) x := differentiableAt_cross c.vec_grad h₂
  refine ⟨hb.add hw, ?_⟩
  rw [restore, coordDivergence_op.add_pi hb hw]
  rw [div_body hc h₁, c.div_wedge h₂]
  rcases le_total (dist x a) v with hx | hx
  · rw [source, source, curl_restore hg hd hx, hd hx]
    simp
  · rw [(c.outer hx).self_of_nhds, source, source, (c.grad_outer hx).self_of_nhds]
    simp

theorem Cut.body_div (c : Cut a u v h χ)
    (hf : C 1 f (closedBall a v)) (hd : EqOn (coordDivergence f) 0 (closedBall a v)) :
    coordDivergence (body χ f) = source χ f := by
  funext x
  rcases le_total (dist x a) v with hx | hx
  · rw [div_body (c.smooth.differentiable (by simp) x)
      ((hf x hx).differentiableAt one_ne_zero), hd hx]
    simp
  · have he : body χ f =ᶠ[𝓝 x] 0 := by
      filter_upwards [c.outer hx] with y hy
      rw [body, hy, zero_smul, Pi.zero_apply]
    rw [coordDivergence_op.congr he, coordDivergence_op.zero, source, (c.grad_outer hx).self_of_nhds]
    simp

theorem Cut.support_body (c : Cut a u v h χ) :
    Function.support (body χ f) ⊆ closedBall a v :=
  fun x hx => le_of_not_gt fun h => hx (by rw [body, (c.outer h.le).self_of_nhds, zero_smul])

theorem Cut.support_source (c : Cut a u v h χ) :
    Function.support (source χ f) ⊆ closedBall a v := by
  intro x hx
  change dist x a ≤ v
  refine le_of_not_gt fun h => hx ?_
  rw [source, (c.grad_outer h.le).self_of_nhds]
  simp

theorem trim_split :
    trim a r R f =
    body (outerCut a r R) f - returnField a r R f +
      restore a (innerCut a r R) (returnField a r R f) := by
  rw [trim_eq]
  funext x
  simp only [restore, Pi.add_apply, Pi.sub_apply, body, sub_smul, one_smul]
  abel

theorem trim_solution (hr : 0 < r) (hR : r < R)
    (hf : C 1 f (closedBall a R)) (hd : EqOn (coordDivergence f) 0 (closedBall a R)) :
    coordDivergence (trim a r R f) = 0 := by
  let χ := outerCut a r R
  let g := returnField a r R f
  have c := outer_cut (a := a) hr hR
  have he := c.body_div hf hd
  have hR' := hr.trans hR
  have hn : (1 : ℕ∞ω) ≤ ∞ := by simp
  have hb : ContDiff ℝ 1 (body χ f) :=
    (c.body_on (nonempty_closedBall.mpr hR'.le) inter_subset_right).contDiff hn hf
  have hs := (source_on hr hR sdiff_subset).contDiff hn hf
  have hg := (return_on hr hR sdiff_subset).contDiff hn hf
  have hi : ∫ y, source χ f y = 0 := by
    rw [← he]
    exact integral_coordDivergence_zero hb (HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall ..) c.support_body)
  have hdiv : coordDivergence g = source χ f := by
    funext x
    exact (coordDivergence_bogDiv hR' hs c.support_source x).trans (by rw [hi, smul_zero, sub_zero])
  have hmid : EqOn (coordDivergence g) 0 (closedBall a (mid r R)) := by
    intro x hx
    rw [hdiv, source, (c.grad_inner hx).self_of_nhds]
    simp
  rw [trim_split]
  funext x
  have hb' := hb.differentiable one_ne_zero x
  have hg' := hg.differentiable one_ne_zero x
  obtain ⟨ha, hz⟩ := (inner_cut hr hR).restore_solution hg hmid x
  rw [coordDivergence_op.add_pi (hb'.sub hg') ha, coordDivergence_op.sub_pi hb' hg', he, hdiv, hz,
    sub_self, add_zero, Pi.zero_apply]

theorem trim_inside (hr : 0 < r) (hR : r < R) :
    EqOn (trim a r R f) f (closedBall a r) := by
  intro x hx
  have ci := inner_cut (a := a) hr hR
  have co := outer_cut (a := a) hr hR
  have hm := (mem_closedBall.mp hx).trans (show r ≤ mid r R by unfold mid; linarith)
  rw [trim_eq]
  simp [body, wedge, (ci.inner hx).self_of_nhds, (co.inner hm).self_of_nhds,
    (ci.grad_inner hx).self_of_nhds]

theorem trim_support (hr : 0 < r) (hR : r < R) :
    Function.support (trim a r R f) ⊆ closedBall a R := by
  intro x hx
  by_contra hn
  apply hx
  have ho := le_of_not_ge (show ¬dist x a ≤ R from hn)
  have hm := (show mid r R ≤ R by unfold mid; linarith).trans ho
  have ci := inner_cut (a := a) hr hR
  have co := outer_cut (a := a) hr hR
  have hg : returnField a r R f x = 0 := by
    by_contra hg
    exact hn (support_bogDiv (hr.trans hR) co.support_source hg)
  rw [trim_eq]
  simp [body, wedge, hg, (co.outer ho).self_of_nhds, (ci.grad_outer hm).self_of_nhds]

/-! ### Real compatibility -/

theorem integral_ofRealVec {X : Type} [MeasurableSpace X] {μ : Measure X}
    (f : X → R3) :
    (∫ x, ofRealVec 𝕜 (f x) ∂μ) = ofRealVec 𝕜 (∫ x, f x ∂μ) := by
  exact (ofRealVecLI 𝕜).integral_comp_comm f

theorem starCurl_zero : starCurl a (𝕜 := 𝕜) 0 = 0 := by
  funext y
  simp [starCurl, star_def, rayK, i₂]

theorem starCurl_ofRealVec (f : R3 → R3) :
    starCurl a (fun y => ofRealVec 𝕜 (f y)) x = ofRealVec 𝕜 (starCurl a f x) := by
  simp only [starCurl, ← map_smul, star_def, rayK, i₂, ← map_neg, integral_ofRealVec, cross_ofRealVec]
  simp

theorem bogCurl_ofRealVec (f : R3 → R3) :
    bogCurl a R (fun y => ofRealVec 𝕜 (f y)) x = ofRealVec 𝕜 (bogCurl a R f x) := by
  simp only [bogCurl, slide, ← map_smul, cross_ofRealVec,
    bog_def, kernel, i₂, ← map_neg, integral_ofRealVec]
  simp

theorem bogDiv_ofReal (f : R3 → ℝ) :
    bogDiv a R (fun y => (f y : 𝕜)) x = ofRealVec 𝕜 (bogDiv a R f x) := by
  have he (t : ℝ) (u : R3) :
      slide a R (fun y => (f y : 𝕜)) t x u = RCLike.ofReal (slide a R f t x u) := by
    simp [slide, RCLike.real_smul_eq_coe_mul]
  have hm (b : ℝ) (u : R3) :
      -((b : 𝕜) • ofRealVec 𝕜 u) = ofRealVec 𝕜 (-(b • ofRealVec ℝ u)) := by simp
  simp only [bogDiv, bog_def, kernel, i₃, pow_zero, neg_one_smul, he, hm, integral_ofRealVec]

theorem return_ofRealVec (f : R3 → R3) :
    returnField a r R (fun y => ofRealVec 𝕜 (f y)) =
    fun x => ofRealVec 𝕜 (returnField a r R f x) := by
  have he (χ : R3 → ℝ) :
      source χ (fun y => ofRealVec 𝕜 (f y)) = fun x => RCLike.ofReal (source χ f x) := by
    funext x
    simp [source, dot_ofRealVec]
  unfold returnField
  rw [he]
  exact funext fun _ => bogDiv_ofReal _

theorem trim_ofRealVec (f : R3 → R3) :
    trim a r R (fun y => ofRealVec 𝕜 (f y)) =
    fun x => ofRealVec 𝕜 (trim a r R f x) := by
  simp [trim_eq, return_ofRealVec, wedge, body, starCurl_ofRealVec, cross_ofRealVec]

/-- Compactly supported vector potential by the homotopy identity. -/
theorem curl_bogCurl_solution (hR : 0 < R) (hf : ContDiff ℝ 1 f)
    (hs : Function.support f ⊆ closedBall a R) (hd : coordDivergence f = 0) :
    curl (bogCurl a R f) = f := by
  rw [curl_bogCurl hR hf hs, hd,
    (eqOn_univ _ _).mp ((bogDiv_on (𝕜 := 𝕜) (a := a) hR).eq_zero (fun _ _ => rfl)), sub_zero]

/-- The curl of the primitive corrects a smooth field to a solenoidal one. -/
theorem curl_bogCurl_prop (hR : 0 < R) (hf : ContDiff ℝ ∞ f)
    (hs : Function.support f ⊆ closedBall a R) :
    ContDiff ℝ ∞ (curl (bogCurl a R f)) ∧
    Function.support (curl (bogCurl a R f)) ⊆ closedBall a R ∧
    coordDivergence (curl (bogCurl a R f)) = 0 :=
  have hc := (bogCurl_est 𝕜 a hR).global le_rfl hf
  ⟨contDiff_curl hc (by simp),
   subset_closure.trans (curl_op.tsupport_subset.trans (closure_minimal
     (support_bogCurl hR hs) isClosed_closedBall)),
   funext fun _ => coordDivergence_curl ((hc.of_le (by decide)).contDiffAt)⟩

end SolenoidalCutoff.Bog

end

end OAI.Analysis.DifferentialForms
