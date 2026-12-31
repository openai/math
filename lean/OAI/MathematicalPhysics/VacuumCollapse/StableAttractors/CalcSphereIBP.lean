module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereAngular
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HasIntegral
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntJet
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobMassDiff

-- internal

/-!
# Angular integration by parts

We first give some further consequences of the `IntJet` differentiation
package for Bochner integrals. This uses `HasIntegral` to save repeating
linearity and integrability arguments. Also the specialization to sphere
integrals with jointly regular integrand: `intJet_area`.

`integral_rot_smul`, `integral_angLap_smul`: rotations are skew,
angular Laplacian is symmetric. We start with `integral_rot`: a single
rotation derivative integrates to zero. Indeed the area measure is
orthogonally invariant; differentiate along `axisTurn` at 0.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open scoped Accelerate FastAdditive

open MeasureTheory Filter Topology

variable {d : ℕ} {k : ℕ∞}
  {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace IntJet

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

section
variable [Axes F ι] {f : F → α → E} {x : F}

lemma has_pds (h : IntJet k μ f x) (w) (hw : w.length ≤ k) :
    HasIntegral μ (fun y => StableAttractors.pds w (fun z => f z y) x)
      (StableAttractors.pds w (fun z => ∫ y, f z y ∂μ) x) :=
  ⟨h.int w hw, (h.pds w hw).symm⟩

lemma has_pd (h : IntJet k μ f x) (hk : 1 ≤ k) (i : ι) :
    HasIntegral μ (fun y => StableAttractors.pd i (fun z => f z y) x)
      (StableAttractors.pd i (fun z => ∫ y, f z y ∂μ) x) :=
  h.has_pds [i] hk

lemma has_fderiv_apply [Finite ι] (h : IntJet k μ f x) (hk : 1 ≤ k) (v : F) :
    HasIntegral μ (fun y => fderiv ℝ (fun z => f z y) x v)
      (fderiv ℝ (fun z => ∫ y, f z y ∂μ) x v) := by
  let := Fintype.ofFinite ι
  simp only [fderiv_eq_sum]
  exact .sum fun i _ => (h.has_pd hk i).smul _

lemma fderiv_apply [Finite ι] (h : IntJet k μ f x) (hk : 1 ≤ k) (v : F) :
    fderiv ℝ (fun z => ∫ y, f z y ∂μ) x v = ∫ y, fderiv ℝ (fun z => f z y) x v ∂μ :=
  (h.has_fderiv_apply hk v).eq.symm

end

variable {f : X d → α → E} {x : X d}

lemma has_rot (h : IntJet k μ f x) (hk : 1 ≤ k) (i j : Fin d) :
    HasIntegral μ (fun y => StableAttractors.rot i j (fun z => f z y) x)
      (StableAttractors.rot i j (fun z => ∫ y, f z y ∂μ) x) := by
  simp only [rot_eq]
  exact h.has_fderiv_apply hk _

lemma rot (h : IntJet k μ f x) (hk : 1 ≤ k) (i j : Fin d) :
    StableAttractors.rot i j (fun z => ∫ y, f z y ∂μ) x = ∫ y, StableAttractors.rot i j (fun z => f z y) x ∂μ :=
  (h.has_rot hk i j).eq.symm

lemma has_pd_rot (h : IntJet k μ f x) (hk : 2 ≤ k)
    (hf : ∀ᵐ y ∂μ, CAt 2 (fun z => f z y) x) (i j m : Fin d) :
    HasIntegral μ (fun y => pd m (StableAttractors.rot i j (fun z => f z y)) x)
      (pd m (StableAttractors.rot i j (fun z => ∫ y, f z y ∂μ)) x) := by
  let v := axis (X d) m
  have g : HasIntegral μ (fun y => StableAttractors.rot i j (pd m (fun z => f z y)) x)
      (StableAttractors.rot i j (pd m (fun z => ∫ y, f z y ∂μ)) x) :=
    .sub ((h.has_pds [j, m] hk).smul _) ((h.has_pds [i, m] hk).smul _)
  rw [pd, fderiv_rot_comm _ _ (h.reg.lower hk)]
  exact (g.add (h.has_fderiv_apply (le_trans (by decide) hk)
    (rotVec i j v))).congr (hf.mono fun _ h => (fderiv_rot_comm i j h v).symm)

lemma has_angLap (h : IntJet k μ f x) (hk : 2 ≤ k)
    (hf : ∀ᵐ y ∂μ, CAt 2 (fun z => f z y) x) :
    HasIntegral μ (fun y => angLap (fun z => f z y) x)
      (angLap (fun z => ∫ y, f z y ∂μ) x) := by
  simp only [angLap_pd_rot]
  exact .sum fun j _ => .sum fun i _ => (h.has_pd_rot hk hf i j j).smul _

lemma angLap (h : IntJet k μ f x) (hk : 2 ≤ k)
    (hf : ∀ᵐ y ∂μ, CAt 2 (fun z => f z y) x) :
    angLap (fun z => ∫ y, f z y ∂μ) x = ∫ y, angLap (fun z => f z y) x ∂μ :=
  (h.has_angLap hk hf).eq.symm

end IntJet

lemma intJet_area [Axes F ι] [Finite ι] [CompleteSpace E] {f : F → X d → E} {x : F}
    (hf : ∀ y ∈ shell d, CAt k (fun p => f p.1 p.2) (x, y)) :
    IntJet k (area d) f x := /-impl-/
  intJet_compact_measure (isCompact_shell d) (ae_area d) hf

lemma cAt_integral_area [Axes F ι] [Finite ι] [CompleteSpace E] {f : F → X d → E} {x : F}
    (hf : ∀ y ∈ shell d, CAt k (fun p => f p.1 p.2) (x, y)) :
    CAt k (fun x => ∫ y, f x y ∂(area d)) x :=
  (intJet_area hf).reg

lemma angLap_integral_area [CompleteSpace E] {e : ℕ} {f : X e → X d → E} {x : X e}
    (hf : ∀ y ∈ shell d, CAt 2 (fun p => f p.1 p.2) (x, y)) :
    angLap (fun x => ∫ y, f x y ∂(area d)) x =
      ∫ y, angLap (fun z => f z y) x ∂(area d) :=
  (intJet_area hf).angLap le_rfl ((ae_area d).mono fun y hy => (hf y hy).left)

/-! ## Integration by parts -/

variable (i j : Fin d) {f : X d → E}

lemma integral_axisTurn (t : ℝ) (f : X d → E) :
    ∫ x, f (axisTurn i j t x) ∂(area d) = ∫ x, f x ∂(area d) :=
  integral_area_comp (axisTurnL i j t) (len_axisTurn i j t) f

lemma integral_rot (hf : COn 1 f (shell d)) : ∫ x, rot i j f x ∂(area d) = 0 := by
  by_cases h : CompleteSpace E
  · have g : IntJet 1 (area d) (fun t x => f (axisTurn i j t x)) 0 := by
      refine intJet_area fun x hx => CAt.chain ?_ (contDiff_axisTurn i j).contDiffAt
      exact hf _ (axisTurn_mem i j 0 hx)
    have e := g.fderiv_apply le_rfl 1
    simp only [integral_axisTurn, fderiv_apply_one_eq_deriv, deriv_const] at e
    exact (integral_congr_ae ((ae_area d).mono fun x hx =>
      (deriv_axisTurn_zero i j (hf x hx).diff1).symm)).trans e.symm
  · exact integral_of_not_completeSpace h

lemma integral_rot_smul {a : X d → ℝ} (ha : COn 1 a (shell d)) (hf : COn 1 f (shell d)) :
    ∫ x, rot i j a x • f x ∂(area d) = -∫ x, a x • rot i j f x ∂(area d) := by
  rw [eq_neg_iff_add_eq_zero, ← integral_add]
  · have g : COn 1 (fun x => a x • f x) (shell d) :=
      fun x hx => (ha x hx).smul (hf x hx)
    exact (integral_congr_ae ((ae_area d).mono fun x hx =>
      (rot_smul i j (ha x hx).diff1 (hf x hx).diff1).symm)).trans (integral_rot i j g)
  · exact integrable_area ((ha.rot i j (l := 0) le_rfl).continuousOn.smul hf.continuousOn)
  · exact integrable_area (ha.continuousOn.smul (hf.rot i j (l := 0) le_rfl).continuousOn)

lemma integral_angLap_smul_grad {a : X d → ℝ} (ha : COn 2 a (shell d)) (hf : COn 1 f (shell d)) :
    ∫ x, angLap a x • f x ∂(area d) =
      -(1/2 : ℝ) • ∑ i, ∑ j, ∫ x, rot i j a x • rot i j f x ∂(area d) := by
  have h (i j) : HasIntegral (area d) (fun x => rot i j (rot i j a) x • f x)
      (-∫ x, rot i j a x • rot i j f x ∂(area d)) :=
    ⟨integrable_area (((ha.rot i j le_rfl).rot i j (l := 0) le_rfl).continuousOn.smul
      hf.continuousOn), integral_rot_smul i j (ha.rot i j le_rfl) hf⟩
  simp only [angLap, smul_assoc, Finset.sum_smul, neg_smul, ← smul_neg,
    ← Finset.sum_neg_distrib]
  exact HasIntegral.eq (.smul _ (.sum fun i _ => .sum fun j _ => h i j))

lemma integral_smul_angLap_grad {a : X d → ℝ} (ha : COn 1 a (shell d)) (hf : COn 2 f (shell d)) :
    ∫ x, a x • angLap f x ∂(area d) =
      -(1/2 : ℝ) • ∑ i, ∑ j, ∫ x, rot i j a x • rot i j f x ∂(area d) := by
  have h (i j) : HasIntegral (area d) (fun x => a x • rot i j (rot i j f) x)
      (-∫ x, rot i j a x • rot i j f x ∂(area d)) :=
    ⟨integrable_area (ha.continuousOn.smul
      ((hf.rot i j le_rfl).rot i j (l := 0) le_rfl).continuousOn),
      by rw [integral_rot_smul i j ha (hf.rot i j le_rfl), neg_neg]⟩
  simp only [angLap, smul_comm (a _) (1/2 : ℝ), Finset.smul_sum, neg_smul, ← smul_neg]
  exact HasIntegral.eq (.sum fun i _ => .sum fun j _ => (h i j).smul _)

lemma integral_angLap_smul {a : X d → ℝ} (ha : COn 2 a (shell d)) (hf : COn 2 f (shell d)) :
    ∫ x, angLap a x • f x ∂(area d) = ∫ x, a x • angLap f x ∂(area d) := by
  rw [integral_angLap_smul_grad ha (hf.lower (by decide)),
    integral_smul_angLap_grad (ha.lower (by decide)) hf]

lemma integral_angLap (hf : COn 2 f (shell d)) : ∫ x, angLap f x ∂(area d) = 0 := by
  have h : COn 2 (fun _ => (1 : ℝ)) (shell d) := fun _ _ => CAt.const _
  simpa using (integral_angLap_smul h hf).symm

lemma integral_rot_mul {a b : X d → ℝ} (ha : COn 1 a (shell d)) (hb : COn 1 b (shell d)) :
    ∫ x, rot i j a x * b x ∂(area d) = -∫ x, a x * rot i j b x ∂(area d) :=
  integral_rot_smul i j ha hb

lemma integral_angLap_mul {a b : X d → ℝ} (ha : COn 2 a (shell d)) (hb : COn 2 b (shell d)) :
    ∫ x, angLap a x * b x ∂(area d) = ∫ x, a x * angLap b x ∂(area d) :=
  integral_angLap_smul ha hb

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
