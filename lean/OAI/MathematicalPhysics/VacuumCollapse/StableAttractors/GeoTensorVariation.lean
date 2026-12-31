module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorHigher
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate

-- begin internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing.GeoTensorTactic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Diff.GeoTensorBridge
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Diff.GeoTensorDiffVariation
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorMatDeriv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPartialScale
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul

-- end internal

/-!
# First variation identities

Concrete counterparts of the formulas, and agreement
with differentiation along a line of metrics. As with `Identities`,
`Bridge` and `take_jet_value` do the transfer from an abstract identity.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open scoped Accelerate

open Extensions
open scoped Est TensRing

open _root_.Filter Topology

variable {d : ℕ} {x : X d} {g h : X d → Mat d}

-- begin internal
-- First section: transfer from DiffVariation

local notation "Δ" => Diff.jet (Fin d) ℝ
open scoped Diff

-- end internal

theorem dChrist_nabla (hg : MetricAt 1 g x) (hh : CAt 1 h x)
    (hs : ∀ᶠ y in 𝓝 x, (h y).Symm) (a i j : Fin d) :
    dChrist g h x a i j = ∑ k, (g x).inv a k *
      (nabla2 g h x i j k + nabla2 g h x j i k - nabla2 g h x k i j) / 2 := /-impl-/ by
  obtain ⟨G, Gi, P, g', gi'⟩ := Diff.exists_pair hg
  obtain ⟨K, h', sym⟩ := Diff.exists_J2_symm hh hs
  rw [(Diff.matches_dChrist 0 g' gi'.lower h').val,
    (Diff.matches_nabla2 0 g' gi'.lower h').val, gi'.val]
  take_jet_value (Δ).dChrist_nabla P sym a i j

theorem dRic_symm (hg : MetricAt 2 g x) (hh : CAt 2 h x)
    (hs : ∀ᶠ y in 𝓝 x, (h y).Symm) :
    (dRic g h x).Symm := /-impl-/ by
  obtain ⟨G, Gi, P, g', gi'⟩ := Diff.exists_pair hg
  obtain ⟨K, h', sym⟩ := Diff.exists_J2_symm hh hs
  intro i j
  rw [(Diff.matches_dRic 0 g' gi'.lower h').val]
  take_jet_value (Δ).dRic_symm P sym i j

theorem dEin_symm (hg : MetricAt 2 g x) (hh : CAt 2 h x)
    (hs : ∀ᶠ y in 𝓝 x, (h y).Symm) :
    (dEin g h x).Symm := /-impl-/
  ((dRic_symm hg hh hs).sub (hg.isMetric.symm.smul _)).sub (hs.self_of_nhds.smul _)

theorem dRic_nabla (hg : MetricAt 2 g x) (hh : CAt 2 h x)
    (hs : ∀ᶠ y in 𝓝 x, (h y).Symm) (i j : Fin d) :
    let H := nabla3 g (nabla2 g h) x
    2 * dRic g h x i j = ∑ k, ∑ l, (g x).inv k l *
      (H k i j l + H k j i l - H k l i j - (H i j k l + H j i k l) / 2) := /-impl-/ by
  obtain ⟨G, Gi, P, g', gi'⟩ := Diff.exists_pair hg
  obtain ⟨K, h', sym⟩ := Diff.exists_J2_symm hh hs
  dsimp only
  rw [(Diff.matches_dRic 0 g' gi'.lower h').val,
    (Diff.matches_nabla3 0 g'.lower gi'.lower (Diff.matches_nabla2 1 g' gi'.lower h')).val,
    gi'.val]
  take_jet_value (Δ).dRic_nabla P sym i j

theorem dRic_wave (hg : MetricAt 2 g x) (hh : CAt 2 h x)
    (hs : ∀ᶠ y in 𝓝 x, (h y).Symm) (i j : Fin d) :
    2 * dRic g h x i j = -box2 g h x i j +
      nabla1 g (div2 g h) x i j + nabla1 g (div2 g h) x j i -
      hess g (fun y => (g y).trace (h y)) x i j +
      (∑ k, ∑ l, (g x).inv k l * (ric g x i k * h x j l + ric g x j k * h x i l)) -
      2 * ∑ k, ∑ l, ∑ a, ∑ b,
        riem g x i k j l * (g x).inv k a * (g x).inv l b * h x a b := /-impl-/ by
  obtain ⟨G, Gi, P, g', gi'⟩ := Diff.exists_pair hg
  obtain ⟨K, h', sym⟩ := Diff.exists_J2_symm hh hs
  rw [(Diff.matches_dRic 0 g' gi'.lower h').val,
    (Diff.matches_box2 0 g' gi'.lower h').val,
    (Diff.matches_nabla1 0 g'.lower gi'.lower (Diff.matches_div2 1 g' gi'.lower h')).val,
    (Diff.matches_hess 0 g'.lower gi'.lower (Diff.matches_trace 2 gi' h')).val,
    (Diff.matches_ric 0 g' gi'.lower).val, (Diff.matches_riem 0 g' gi'.lower).val,
    gi'.val, h'.val]
  take_jet_value (Δ).dRic_wave P sym i j

theorem dEin_bianchi_add (hg : MetricAt 3 g x) (hh : CAt 3 h x)
    (hs : ∀ᶠ y in 𝓝 x, (h y).Symm) (Λ : ℝ) :
    div2 g (dEin g h + Λ • h) x = -dDiv2 g h (ein g + Λ • g) x := /-impl-/ by
  obtain ⟨G, Gi, P, g', gi'⟩ := Diff.exists_pair hg
  obtain ⟨K, h', sym⟩ := Diff.exists_J2_symm hh hs
  have e := (Diff.matches_ein 1 g' gi'.lower).add (g'.const_smul Λ).lower
  have de := (Diff.matches_dEin 1 g' gi'.lower h').add (h'.const_smul Λ).lower
  rw [(Diff.matches_div2 0 g'.lower gi'.lower de).val,
    (Diff.matches_dDiv2 0 g'.lower gi'.lower h'.lower e).val,
    (Δ).dEin_bianchi_add P sym (fun i => Jet.diff_const i Λ)]
  funext i
  simp

theorem dEin_bianchi (hg : MetricAt 3 g x) (hh : CAt 3 h x)
    (hs : ∀ᶠ y in 𝓝 x, (h y).Symm) :
    div2 g (dEin g h) x = -dDiv2 g h (ein g) x := /-impl-/ by
  simpa using dEin_bianchi_add hg hh hs 0

variable {V : X d → X d} {f : X d → ℝ}

theorem dRic_lie (hg : MetricAt 3 g x) (hV : CAt 3 V x) :
    dRic g (lie V g) x = lie V (ric g) x := /-impl-/ by
  obtain ⟨G, Gi, P, g', gi'⟩ := Diff.exists_pair hg
  obtain ⟨W, w⟩ := Diff.exists_J1 hV
  rw [(Diff.matches_dRic 0 g'.lower gi'.lower (Diff.matches_lie 2 w g')).val,
    (Diff.matches_lie 0 w.lower (Diff.matches_ric 1 g' gi'.lower)).val, (Δ).dRic_lie P]

theorem dScal_lie (hg : MetricAt 3 g x) (hV : CAt 3 V x) :
    dScal g (lie V g) x = ∑ i, V x i * pd i (scal g) x := /-impl-/ by
  obtain ⟨G, Gi, P, g', gi'⟩ := Diff.exists_pair hg
  obtain ⟨W, w⟩ := Diff.exists_J1 hV
  simp only [(Diff.matches_dScal 0 g'.lower gi'.lower (Diff.matches_lie 2 w g')).val, w.val,
    ((Diff.matches_scal 1 g' gi'.lower).pd (l := 0) _ le_rfl).val]
  take_jet_value (Δ).dScal_lie P W

theorem dEin_lie (hg : MetricAt 3 g x) (hV : CAt 3 V x) :
    dEin g (lie V g) x = lie V (ein g) x := /-impl-/ by
  obtain ⟨G, Gi, P, g', gi'⟩ := Diff.exists_pair hg
  obtain ⟨W, w⟩ := Diff.exists_J1 hV
  rw [(Diff.matches_dEin 0 g'.lower gi'.lower (Diff.matches_lie 2 w g')).val,
    (Diff.matches_lie 0 w.lower (Diff.matches_ein 1 g' gi'.lower)).val, (Δ).dEin_lie P]

theorem dRic_conformal (hg : MetricAt 2 g x) (hf : CAt 2 f x) :
    dRic g (fun y => f y • g y) x =
      -((((d : ℝ) - 2) / 2) • hess g f x) - (box g f x / 2) • g x := /-impl-/ by
  obtain ⟨G, Gi, P, g', gi'⟩ := Diff.exists_pair hg
  have wf := hf.matchesJet
  rw [(Diff.matches_dRic 0 g' gi'.lower (g'.smul wf)).val,
    (Diff.matches_hess 0 g'.lower gi'.lower wf).val,
    (Diff.matches_box 0 g'.lower gi'.lower wf).val, g'.val]
  funext i j
  take_jet_value (Δ).dRic_conformal P (jetAt f x) i j

theorem dScal_conformal (hg : MetricAt 2 g x) (hf : CAt 2 f x) :
    dScal g (fun y => f y • g y) x =
      -(((d : ℝ) - 1) * box g f x) - f x * scal g x := /-impl-/ by
  obtain ⟨G, Gi, P, g', gi'⟩ := Diff.exists_pair hg
  have wf := hf.matchesJet
  rw [(Diff.matches_dScal 0 g' gi'.lower (g'.smul wf)).val,
    (Diff.matches_scal 0 g' gi'.lower).val, (Diff.matches_box 0 g'.lower gi'.lower wf).val, wf.val]
  take_jet_value (Δ).dScal_conformal P (jetAt f x)

theorem dRic_self (hg : MetricAt 2 g x) :
    dRic g g x = 0 := /-impl-/ by
  obtain ⟨G, Gi, P, g', gi'⟩ := Diff.exists_pair hg
  rw [(Diff.matches_dRic 0 g' gi'.lower g').val, (Δ).dRic_self P]
  rfl

/-! ## Linearity -/

theorem dChrist_add (g : X d → Mat d) {h k : X d → Mat d}
    (hh : CAt 1 h x) (hk : CAt 1 k x) :
    dChrist g (h + k) x = dChrist g h x + dChrist g k x := /-impl-/ by
  funext a i j
  unfold dChrist Mat.dInv Mat.mm
  have p (b : Fin d) : pd b (h + k) x = pd b h x + pd b k x :=
    pd_add _ hh.diff1 hk.diff1
  simp only [p, Pi.add_apply, Pi.neg_apply]
  tens_ring

theorem dRic_add {h k : X d → Mat d} (hg : MetricAt 2 g x)
    (hh : CAt 2 h x) (hk : CAt 2 k x) :
    dRic g (h + k) x = dRic g h x + dRic g k x := /-impl-/ by
  obtain ⟨G, Gi, _, g', gi'⟩ := Diff.exists_pair hg
  obtain ⟨H, h'⟩ := Diff.exists_J2 hh
  obtain ⟨K, k'⟩ := Diff.exists_J2 hk
  rw [(Diff.matches_dRic 0 g' gi'.lower (h'.add k')).val,
    (Diff.matches_dRic 0 g' gi'.lower h').val, (Diff.matches_dRic 0 g' gi'.lower k').val,
    (Δ).dRic_add]
  rfl

theorem dChrist_smul (g : X d → Mat d) (c : ℝ) (h : X d → Mat d) :
    dChrist g (c • h) = c • dChrist g h := /-impl-/ by
  funext y a i j
  unfold dChrist Mat.dInv Mat.mm
  simp only [pd_const_real_smul, Pi.smul_apply, smul_eq_mul, Pi.neg_apply]
  tens_ring

theorem dRic_smul (g : X d → Mat d) (c : ℝ) (h : X d → Mat d) :
    dRic g (c • h) = c • dRic g h := /-impl-/ by
  funext y i j
  unfold dRic dCurvature
  simp only [dChrist_smul, pd_const_real_smul, Pi.smul_apply, smul_eq_mul]
  tens_ring

/-!
## Agreement with differentiation

The step requiring care is differentiating spatial derivatives of Γ:
the metric has only two derivatives here. We use a substitution at
first-jet level: Γ is a smooth function F of J = (metric, ∂ metric).
So we only need an interchange lemma `mixed` for varying such a composite.
Differentiate its chain-rule expression; only F itself needs two derivatives
and mixed partials swapped.
-/

-- begin internal

section
variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private theorem pd_line {a b : X d → E}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) (i : Fin d) (t : ℝ) :
    pd i (a + t • b) x = pd i a x + t • pd i b x := by
  have hs : DifferentiableAt ℝ (t • b) x := hb.const_smul t
  exact (pd_add i ha hs).trans (by rw [pd_const_real_smul]; rfl)

/-- Differentiate spatial derivative of a smooth function of varying data.
Only the outer function needs second mixed derivatives. -/
private theorem mixed {F : E → Y} {a b : X d → E} (hF : CAt 2 F (a x))
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) (i : Fin d) :
    HasDerivAt (fun t : ℝ => pd i (fun y => F (a y + t • b y)) x)
      (pd i (fun y => fderiv ℝ F (a y) (b y)) x) 0 := by
  have h2 := (hF.fderiv_c (l := 1) le_rfl).diff1
  rw [pd_eval i (A := fun y => fderiv ℝ F (a y)) (h2.comp x ha) hb,
    pd_chain i h2 ha, hF.isSymmSndFDerivAt (by simp) (pd i a x) (b x)]
  have h := (h2.along_line (b x)).clm_apply (hasDerivAt_affine (pd i a x) (pd i b x) 0)
  simp only [zero_smul, add_zero] at h
  apply h.congr_of_eventuallyEq
  have ht : Tendsto (fun t : ℝ => a x + t • b x) (𝓝 0) (𝓝 (a x)) := by
    simpa only [ContinuousAt, zero_smul, add_zero] using
      (hasDerivAt_affine (a x) (b x) 0).continuousAt
  filter_upwards [ht (hF.ev (by decide))] with t hF
  have hs : DifferentiableAt ℝ (t • b) x := hb.const_smul t
  rw [pd_chain i (f := fun y => a y + t • b y) (hF.diff (by decide)) (ha.add hs)]
  exact congrArg _ (pd_line ha hb i t)

end

private theorem inv_variation (hne : (g x).det ≠ 0) (h : X d → Mat d) :
    HasDerivAt (fun t : ℝ => ((g + t • h) x).inv) ((g x).dInv (h x)) 0 := by
  have hF : CAt 1 Mat.inv (g x) := by est
  rw [← Mat.fderiv_inv hne]
  exact hF.diff1.along_line _

-- end internal

theorem christ_variation (hg : MetricAt 1 g x) (hh : CAt 1 h x) :
    HasDerivAt (fun t : ℝ => christ (g + t • h) x) (dChrist g h x) 0 := /-impl-/ by
  have hi := inv_variation hg.det h
  have p (i : Fin d) :
      HasDerivAt (fun t : ℝ => pd i (g + t • h) x) (pd i h x) 0 := by
    simp_rw [pd_line hg.reg.diff1 hh.diff1]
    exact hasDerivAt_affine ..
  simp only [hasDerivAt_pi] at hi p ⊢
  intro k i j
  unfold christ dChrist
  apply HasDerivAt.fun_sum
  intro l _
  simpa only [zero_smul, add_zero, add_div] using
    ((hi k l).fun_mul (((p i j l).fun_add (p j i l)).fun_sub (p l i j))).div_const 2

-- begin internal

private theorem pd_christ_var (hg : MetricAt 2 g x) (hh : CAt 2 h x) (i : Fin d) :
    HasDerivAt (fun t : ℝ => pd i (christ (g + t • h)) x) (pd i (dChrist g h) x) 0 := by
  let J (m : X d → Mat d) (y : X d) : Mat d × Arr3 d := (m y, fun i => pd i m y)
  let F (p : Mat d × Arr3 d) : Arr3 d := fun k i j => ∑ l,
    p.1.inv k l * (p.2 i j l + p.2 j i l - p.2 l i j) / 2
  have hF : CAt 2 F (J g x) := by
    unfold F
    est
    exact hg.det
  have jg : CAt 1 (J g) x := by have := hg.reg; unfold J; est
  have jh : CAt 1 (J h) x := by unfold J; est
  have ge := (hg.lower (l := 1) (by decide)).ev (by decide)
  have he : ∀ᶠ y in 𝓝 x, CAt 1 h y := (hh.lower (by decide)).ev (by decide)
  have f : ∀ᶠ y in 𝓝 x, ∀ t : ℝ, christ (g + t • h) y = F (J g y + t • J h y) := by
    filter_upwards [ge, he] with y gy hy t
    change F (J (g + t • h) y) = _
    simp only [J, pd_line gy.reg.diff1 hy.diff1]
    rfl
  -- Uniqueness of the variation at each y relates the two formulas.
  have df : dChrist g h =ᶠ[𝓝 x] (fun y => fderiv ℝ F (J g y) (J h y)) := by
    filter_upwards [ge, he, f, jg.continuousAt (hF.ev (by decide))] with y gy hy fy hf
    apply (christ_variation gy hy).unique
    simp only [fy]
    exact (hf.diff (by decide)).along_line _
  rw [pd_congr _ df]
  apply (mixed hF jg.diff1 jh.diff1 i).congr_of_eventuallyEq
  exact Eventually.of_forall fun t => pd_congr i (f.mono fun _ fy => fy t)

private theorem curv_var (hg : MetricAt 2 g x) (hh : CAt 2 h x) :
    HasDerivAt (fun t : ℝ => curvature (christ (g + t • h)) x)
      (dCurvature (christ g) (dChrist g h) x) 0 := by
  have e := christ_variation (hg.lower (by decide)) (hh.lower (by decide))
  have p := pd_christ_var hg hh
  simp only [hasDerivAt_pi] at e p ⊢
  intro a b i j
  unfold curvature dCurvature
  apply ((p i a j b).fun_sub (p j a i b)).fun_add
  apply HasDerivAt.fun_sum
  intro c _
  have d := ((e a i c).fun_mul (e c j b)).fun_sub ((e a j c).fun_mul (e c i b))
  simp only [zero_smul, add_zero] at d
  convert d using 1
  ring

-- end internal

theorem ric_variation (hg : MetricAt 2 g x) (hh : CAt 2 h x) :
    HasDerivAt (fun t : ℝ => ric (g + t • h) x) (dRic g h x) 0 := /-impl-/ by
  have r := curv_var hg hh
  simp only [hasDerivAt_pi] at r ⊢
  intro i j
  unfold ric dRic
  exact HasDerivAt.fun_sum fun k _ => r k i k j

theorem scal_variation (hg : MetricAt 2 g x) (hh : CAt 2 h x) :
    HasDerivAt (fun t : ℝ => scal (g + t • h) x) (dScal g h x) 0 := /-impl-/ by
  have m := inv_variation hg.det h
  have r := ric_variation hg hh
  simp only [hasDerivAt_pi] at m r
  unfold scal dScal Mat.trace
  simp only [← Finset.sum_add_distrib]
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sum
  intro j _
  simpa only [zero_smul, add_zero] using (m i j).fun_mul (r i j)

theorem ein_variation (hg : MetricAt 2 g x) (hh : CAt 2 h x) :
    HasDerivAt (fun t : ℝ => ein (g + t • h) x) (dEin g h x) 0 := /-impl-/ by
  have t := ((scal_variation hg hh).div_const 2).fun_smul (hasDerivAt_affine (g x) (h x) 0)
  unfold ein dEin
  simp only [zero_smul, add_zero] at t
  rw [sub_sub, add_comm]
  exact (ric_variation hg hh).fun_sub t

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
