module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Spot.Man
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Lower regularity for the real bridge

Agreement of curvature with the manifold conventions under finite
differentiability hypotheses. This is useful, for example, when we have
estimates for individual finite jet orders on a nonstandard field.
The discussion also gives a method (`DirRep.rel`) for differentiating
curvature computations over $\mathbb R$ or $\mathbb C$ with respect to
parameters with very little regularity assumed.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE

set_option autoImplicit false

noncomputable section
open scoped Extensions.Matrix

open Filter
open scoped Topology ContDiff DualNumber
open scoped FastInstances Matrix.Norms.Elementwise FastInstances.Elementwise
sb_fix_matrix

section DirRep
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

variable {E : Type} [NormedField E] [NormedAlgebra ℝ E]

/-- Value and derivative in one direction. -/
structure DirRep (x v : X) (z : E[ε]) (f : X → E) : Prop where
  value : f x = z.fst
  deriv : fderiv ℝ f x v = z.snd
  diff : DifferentiableAt ℝ f x

theorem dirRep {f : X → E} {x : X} (hf : DifferentiableAt ℝ f x) (v : X) :
    DirRep x v (duo (f x) (fderiv ℝ f x v)) f :=
  ⟨rfl, rfl, hf⟩

namespace DirRep

variable {x v : X} {z w : E[ε]} {f g : X → E}

theorem const (c : E) : DirRep x v (duo c 0) (fun _ => c) :=
  ⟨rfl, by simp [duo], differentiableAt_const _⟩

theorem add (hf : DirRep x v z f) (hg : DirRep x v w g) : DirRep x v (z + w) (f + g) :=
  ⟨by simp [hf.value, hg.value], by rw [fderiv_add hf.diff hg.diff,
    add_apply, hf.deriv, hg.deriv]; rfl, hf.diff.add hg.diff⟩

theorem neg (hf : DirRep x v z f) : DirRep x v (-z) (-f) :=
  ⟨by simp [hf.value], by simp [fderiv_neg, hf.deriv], hf.diff.neg⟩

theorem mul (hf : DirRep x v z f) (hg : DirRep x v w g) : DirRep x v (z * w) (f * g) := by
  refine ⟨by simp [hf.value, hg.value], ?_, hf.diff.mul hg.diff⟩
  rw [fderiv_mul hf.diff hg.diff]
  simp [hf.deriv, hg.deriv, hf.value, hg.value, mul_comm]

theorem eq (hf : DirRep x v z f) (hg : DirRep x v w g) (e : f =ᶠ[𝓝 x] g) : z = w :=
  TrivSqZeroExt.ext
    (by rw [← hf.value, e.self_of_nhds, hg.value])
    (by rw [← hf.deriv, e.fderiv_eq, hg.deriv])

theorem inv (hf : DirRep x v z f) (hn : f x ≠ 0) :
    DirRep x v (Ring.inverse z) f⁻¹ := by
  let w := duo ((f x)⁻¹) (fderiv ℝ f⁻¹ x v)
  have hw : DirRep x v w f⁻¹ := dirRep (hf.diff.inv hn) v
  have e : z * w = 1 := (hf.mul hw).eq (const 1) <|
    (hf.diff.continuousAt.eventually_ne hn).mono fun _ hy => mul_inv_cancel₀ hy
  have hz : IsUnit z := isUnit_iff_exists_inv.mpr ⟨w, e⟩
  have h : Ring.inverse z = w := by
    apply hz.mul_right_inj.mp
    rw [Ring.mul_inverse_cancel z hz, e]
  rw [h]
  exact hw

variable [Algebra ℚ E]

def rel (x v : X) : Rel E[ε] (X → E) where
  r _ := DirRep x v
  mono h _ := h
  add h k := DirRep.add h k
  mul h k := DirRep.mul h k
  neg h := DirRep.neg h
  zero := const 0
  one := const 1
  half := const half

theorem twelfths : (rel (E := E) x v).Twelfths :=
  const _

theorem invM {ι : Type} [Fintype ι] [DecidableEq ι]
    {g : Matrix ι ι E[ε]} {m : X → Matrix ι ι E}
    (hm : (rel x v).mat_pi 0 g m) (hn : (m x).det ≠ 0) :
    (rel x v).mat_pi 0 g⁻¹ (fun y => (m y)⁻¹) := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  intro i j
  exact DirRep.mul (DirRep.inv ((rel x v).det_pi hm) hn) ((rel x v).adjugate_pi hm i j)

end DirRep
end DirRep

section
variable {ι κ X : Type} [Fintype κ] [NormedAddCommGroup X] [NormedSpace ℝ X]
  {x : X}

variable {E : Type}

section
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem fderiv_pi_of_diff {f : X → ι → E} (hf : DifferentiableAt ℝ f x) (v : X) (i : ι) :
    fderiv ℝ f x v i = fderiv ℝ (fun y => f y i) x v := by
  rw [fderiv_apply hf]; rfl

theorem fderiv_matrix_of_diff {f : X → Matrix ι κ E} (hf : DifferentiableAt ℝ f x)
    (v : X) (i : ι) (j : κ) :
    fderiv ℝ f x v i j = fderiv ℝ (fun y => f y i j) x v := by
  have h : DifferentiableAt ℝ (fun y i j => f y i j) x := hf
  exact (congrFun (fderiv_pi_of_diff h v i) j).trans
    (fderiv_pi_of_diff (differentiableAt_pi.mp h i) v j)
end

theorem DirRep.relM [NormedField E] [NormedAlgebra ℝ E] [Algebra ℚ E]
    {m : X → Matrix ι κ E} (hm : DifferentiableAt ℝ m x) (v : X) :
    (rel x v).mat_pi 0 (duoM (m x) (fderiv ℝ m x v)) m :=
  fun i j => ⟨rfl, (fderiv_matrix_of_diff hm v i j).symm,
    differentiableAt_pi.mp (differentiableAt_pi.mp hm i) j⟩

end

namespace Spot

section
variable {ι κ α : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype α]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : ι → ℝ}

theorem dm_real' {g : (ι → ℝ) → Matrix κ α E} (hg : ContDiffAt ℝ 1 g x) (i) :
    dm g x i = pd i g x :=
  Matrix.ext fun j k => (fderiv_matrix_of_diff (hg.differentiableAt (by decide)) _ j k).symm

theorem dv_real' {Y : (ι → ℝ) → κ → E} (hY : ContDiffAt ℝ 1 Y x) (i) :
    dv Y x i = pd i Y x :=
  funext fun j => (fderiv_pi_of_diff (hY.differentiableAt (by decide)) _ j).symm

theorem Jac_real' {f : (ι → ℝ) → κ → ℝ} (hf : ContDiffAt ℝ 1 f x) :
    Cal.Jac f x = jacmat f x :=
  Matrix.ext fun i _ => (fderiv_pi_of_diff (hf.differentiableAt (by decide)) _ i).symm

private theorem pd_diff {f : (ι → ℝ) → E} (hf : ContDiffAt ℝ 2 f x) (j : ι) :
    ContDiffAt ℝ 1 (pd j f) x :=
  (hf.fderiv_right (by decide)).clm_apply contDiffAt_const

theorem ddm_real' {g : (ι → ℝ) → Matrix κ α E} (hg : ContDiffAt ℝ 2 g x) (i j) :
    ddm g x i j = pd i (pd j g) x := by
  have h1 : ContDiffAt ℝ 1 g x := hg.of_le (by decide)
  have he : pd j g =ᶠ[𝓝 x] fun y => dm g y j :=
    (h1.eventually (by decide)).mono fun _ hy => (dm_real' hy j).symm
  rw [ddm, dm_real' ((pd_diff hg j).congr_of_eventuallyEq he.symm)]
  exact DFunLike.congr_fun he.fderiv_eq.symm _

end

variable {n : ℕ} {g h : V n → Mat n n} {f : V n → V n} {x : V n}

theorem pull_real' (hf : ContDiffAt ℝ 1 f x) (g : V n → Mat n n) :
    pull f g x = Coord.pullback f g x := by
  rw [pull, jac, Jac_real' hf]
  rfl

theorem christ_real' (hg : ContDiffAt ℝ 1 g x) :
    christ g x = Coord.christ g x := by
  funext i j k
  simp only [christ, EE.christ, Coord.christ, half_real, dm_real' hg]

theorem nabla_real' (hg : ContDiffAt ℝ 1 g x) (hh : ContDiffAt ℝ 1 h x) (i j k) :
    nabla g h x i j k = Coord.nabla g h x i j k := by
  rw [nabla, EE.nabla, christ_real' hg, dm_real' hh i]
  rfl

theorem divCov_real' (hg : ContDiffAt ℝ 1 g x) (hh : ContDiffAt ℝ 1 h x) :
    divCov g h x = Coord.div g h x := by
  funext i
  simp only [Coord.div, ← nabla_real' hg hh]
  rfl

private theorem pd3 {f : V n → T3 n} {p : Fin n} {z : Fin n → Fin n → Fin n → DualNumber ℝ}
    (h : ∀ i j k, DirRep x (Pi.single p 1) (z i j k) (fun y => f y i j k)) (i j k) :
    pd p f x i j k = (z i j k).snd := by
  have hd : DifferentiableAt ℝ f x :=
    differentiableAt_pi.mpr fun i => differentiableAt_pi.mpr fun j =>
      differentiableAt_pi.mpr fun k => (h i j k).diff
  have hi := differentiableAt_pi.mp hd i
  rw [pd, fderiv_pi_of_diff hd, fderiv_pi_of_diff hi,
    fderiv_pi_of_diff (differentiableAt_pi.mp hi j)]
  exact (h i j k).deriv

variable (hg : ContDiffAt ℝ 2 g x) (hn : (g x).det ≠ 0)
include hg hn

theorem dChrist_real' (p : Fin n) :
    dChrist g x p = pd p (Coord.christ g) x := by
  have h1 : ContDiffAt ℝ 1 g x := hg.of_le (by decide)
  let v : V n := Pi.single p (1 : ℝ)
  have hu := DirRep.invM (DirRep.relM (h1.differentiableAt (by decide)) v) hn
  rw [inv_duoM hn.isUnit] at hu
  have hd (i : Fin n) := DirRep.relM ((pd_diff hg i).differentiableAt (by decide)) v
  have hc := (DirRep.rel x v).christ_pi (dg' := fun y i => pd i g y) hu hd
  rw [EE.christ_duo] at hc
  have e : Coord.christ g = fun y => EE.christ (g y)⁻¹ (fun i => pd i g y) := by
    funext y i j k; rw [EE.christ, half_real]; rfl
  rw [e]
  funext i j k
  rw [pd3 hc, dChrist]
  simp only [show dm g x = fun i => pd i g x from funext <| dm_real' h1,
    show ddm g x = fun i j => pd i (pd j g) x from funext fun _ => funext <| ddm_real' hg _]
  rfl

theorem riemannUp_real' : riemannUp g x = Coord.riemannUp g x := by
  funext i j k l
  simp only [Coord.riemannUp, ← dChrist_real' hg hn, ← christ_real' (hg.of_le (by decide))]
  rfl

theorem riemann_real' : riemann g x = Coord.riemann g x := by
  funext i j k l
  simp only [Coord.riemann, ← riemannUp_real' hg hn]
  rfl

theorem ricci_real' : ricci g x = Coord.ricci g x := by
  simp only [Coord.ricci, ← riemannUp_real' hg hn]
  rfl

theorem scalar_real' : scalar g x = Coord.scalar g x := by
  simp only [Coord.scalar, ← ricci_real' hg hn]
  rfl

theorem einstein_real' (Λ : ℝ) :
    einstein Λ g x = Coord.einstein g x + Λ • g x := by
  rw [Coord.einstein, ← ricci_real' hg hn, ← scalar_real' hg hn, einstein, EE.einstein,
    half_real, sub_smul, ← add_sub_assoc, add_sub_right_comm]
  rfl

end Spot

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE
