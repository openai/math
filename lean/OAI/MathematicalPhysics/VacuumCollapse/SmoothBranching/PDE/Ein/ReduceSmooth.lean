module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein.Reduction
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import Mathlib.Tactic.ScopedNS
import Mathlib.Tactic.Abel
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Einstein wave reduction: regularity and proofs

Here we check regularity and prove the `Reduction` identities (see final portion
for proofs, `makeReduction`).

## Regularity of coefficients

Regularity facts for the finite-dimensional expressions in Ha2.1. In particular the
wave sources for metric and gauge propagation have smooth coefficients as functions of
settings, setting derivatives, metric, and metric derivatives (`P_cd`, `Q_cd`).
The lemmas are phrased to directly give regularity along any family of inputs.
No assumptions (symmetries or Lorentzian signature) other than invertible metric value.

Also the reduced equation preserves symmetry (`F_symm`), even as an algebraic identity
without regularity assumptions.

Includes a corollary of `Reduction.ricci_eq` where the gauge vanishes (`ricci_zero_iff`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein

open scoped Extensions.Matrix

set_option autoImplicit false

sb_fix_matrix

-- Avoid costly unfolding during instance unification

attribute [local irreducible] Matrix.det

open Matrix
open scoped Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Elementwise

open SmoothBranching.Extensions

local notation "Ix" => Fin 4
local notation "Vec" => V 4
local notation "M" => Mat 4 4

section Regularity

section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {x : X} {k : ℕ∞ω}

/-! Auxiliary rules to work with directional derivatives rather than the
spaces of continuous linear maps. -/

section
variable {A B D : Type}
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup D] [NormedSpace ℝ D]

public theorem cd_dir (f : B → D) {b v : X → B}
    (hb : ContDiffAt ℝ k b x) (hv : ContDiffAt ℝ k v x)
    (hf : ContDiffAt ℝ (k + 1) f (b x)) :
    ContDiffAt ℝ k (fun y => fderiv ℝ f (b y) (v y)) x :=
  (hf.fderiv_right_succ.fun_comp x hb).clm_apply hv

public theorem cd_dir₂ (f : A → B → D) {a : X → A} {b v : X → B}
    (ha : ContDiffAt ℝ k a x) (hb : ContDiffAt ℝ k b x) (hv : ContDiffAt ℝ k v x)
    (hf : ContDiffAt ℝ (k + 1) (Function.uncurry f) (a x, b x)) :
    ContDiffAt ℝ k (fun y => fderiv ℝ (f (a y)) (b y) (v y)) x := by
  have h : ContDiffAt ℝ k (fun z : A × B => fderiv ℝ (f z.1) z.2) (a x, b x) :=
    ContDiffAt.fderiv_succ (f := fun z : A × B => f z.1)
      (hf.comp (f := fun z : (A × B) × B => (z.1.1, z.2)) ((a x, b x), b x)
        (contDiffAt_fst.fst.prodMk contDiffAt_snd)) contDiffAt_snd
  exact (h.fun_comp x (ha.prodMk hb)).clm_apply hv

public theorem cd_of_eval [FiniteDimensional ℝ A] {f : X → (A →L[ℝ] B)}
    (h : ∀ v, ContDiffAt ℝ k (fun y => f y v) x) : ContDiffAt ℝ k f x := by
  -- As for Mathlib's contDiffOn_clm_apply, use coordinates on A.
  let n := Module.finrank ℝ A
  let coord : A ≃L[ℝ] V n := .ofFinrankEq (Module.finrank_fin_fun ℝ).symm
  let T : (A →L[ℝ] B) ≃L[ℝ] (Fin n → B) := (coord.arrowCongr 1).trans (.piRing _)
  have hs : ContDiffAt ℝ k (fun y => T (f y)) x := contDiffAt_pi.mpr fun _ => h _
  simpa only [T.symm_apply_apply] using T.symm.contDiff.contDiffAt.fun_comp x hs

end

/-! ### Expressions for the gauge and feed terms -/

variable {s : X → Settings} {ds : X → Ix → Settings} {g : X → M} {dg : X → Ix → M}
  {c : X → Vec} {dc : X → Ix → Vec}

theorem symmMat_cd (hg : ContDiffAt ℝ k g x) :
    ContDiffAt ℝ k (fun y => symmMat (g y)) x := by
  exact symmMat.contDiff.contDiffAt.fun_comp x hg

public theorem background_cd (hs : ContDiffAt ℝ k s x) :
    ContDiffAt ℝ k (fun y => background (s y)) x := by
  exact contDiffAt_pi.mpr fun i => symmMat_cd (contDiffAt_pi.mp hs.snd.snd i)

public theorem damping_cd (hs : ContDiffAt ℝ k s x) (hg : ContDiffAt ℝ k g x)
    (hdet : (g x).det ≠ 0) :
    ContDiffAt ℝ k (fun y => damping (s y) (g y)) x := by
  have h₁ := abs_pos.mpr hdet
  have h₂ := Real.sqrt_pos.mpr h₁
  have h : ContDiffAt ℝ k (fun y => |(g y).det|) x := by
    simp only [← Real.sqrt_sq_eq_abs]
    exact (hg.matrix_det.pow 2).sqrt (pow_ne_zero _ hdet)
  exact (((h.sqrt h₁.ne').sqrt h₂.ne').inv
    (Real.sqrt_pos.mpr h₂).ne').smul hs.snd.fst

public theorem contractGamma_cd (hg : ContDiffAt ℝ k g x) (hdg : ContDiffAt ℝ k dg x)
    (hdet : (g x).det ≠ 0) :
    ContDiffAt ℝ k (fun y => contractGamma (g y) (dg y)) x := by
  unfold contractGamma
  refine contDiffAt_pi.mpr fun a =>
    ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => ?_
  exact ((hg.matrix_inv hdet).matrix_elem i j).mul ((contDiffAt_pi.mp hdg a).matrix_elem i j)

public theorem gaugeBase_cd (hs : ContDiffAt ℝ k s x) (hg : ContDiffAt ℝ k g x)
    (hdet : (g x).det ≠ 0) :
    ContDiffAt ℝ k (fun y => gaugeBase (s y) (g y)) x := by
  exact hs.fst.sub (hg.matrix_mulVec
    ((contractGamma_cd hg (background_cd hs) hdet).add (damping_cd hs hg hdet)))

public theorem gaugePrincipal_cd (hg : ContDiffAt ℝ k g x) (hdg : ContDiffAt ℝ k dg x)
    (hdet : (g x).det ≠ 0) :
    ContDiffAt ℝ k (fun y => gaugePrincipal (g y) (dg y)) x := by
  have h a := contDiffAt_matrix.mp (contDiffAt_pi.mp hdg a)
  unfold gaugePrincipal
  refine contDiffAt_pi.mpr fun i =>
    ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ => ?_
  exact ((hg.matrix_inv hdet).matrix_elem a b).mul ((h a b i).sub ((h i a b).div_const 2))

public theorem gauge_cd (hs : ContDiffAt ℝ k s x) (hg : ContDiffAt ℝ k g x)
    (hdg : ContDiffAt ℝ k dg x) (hdet : (g x).det ≠ 0) :
    ContDiffAt ℝ k (fun y => gauge (s y) (g y) (dg y)) x := by
  exact (gaugePrincipal_cd hg hdg hdet).add (gaugeBase_cd hs hg hdet)

public theorem gamma_cd (hg : ContDiffAt ℝ k g x) (hdg : ContDiffAt ℝ k dg x)
    (hdet : (g x).det ≠ 0) :
    ContDiffAt ℝ k (fun y => gamma (g y) (dg y)) x := by
  have h a := contDiffAt_matrix.mp (contDiffAt_pi.mp hdg a)
  unfold gamma
  refine contDiffAt_pi.mpr fun a => contDiffAt_matrix.mpr fun i j => ?_
  simp only [of_apply]
  refine ContDiffAt.sum fun b _ => ?_
  exact (((hg.matrix_inv hdet).matrix_elem a b).mul
    (((h i j b).add (h j i b)).sub (h b i j))).div_const 2

public theorem symGrad_cd (hdc : ContDiffAt ℝ k dc x) :
    ContDiffAt ℝ k (fun y => symGrad (dc y)) x := by
  refine symmMat_cd (contDiffAt_matrix.mpr fun i j => ?_)
  exact contDiffAt_pi.mp (contDiffAt_pi.mp hdc i) j

public theorem feedCol_cd (hs : ContDiffAt ℝ k s x) (hg : ContDiffAt ℝ k g x)
    (hdet : (g x).det ≠ 0) (m : Ix) :
    ContDiffAt ℝ k (fun y => feedCol (s y) (g y) m) x := by
  have hT := damping_cd hs hg hdet
  have ht := hg.matrix_mulVec hT
  unfold feedCol
  refine (contDiffAt_pi.mp (background_cd hs) m).add
    (symmMat_cd (contDiffAt_matrix.mpr fun i j => ?_))
  exact ((contDiffAt_pi.mp ht i).mul contDiffAt_const).sub
    (((hg.matrix_elem i j).mul (contDiffAt_pi.mp hT m)).div_const 2)

public theorem feed_cd (hs : ContDiffAt ℝ k s x) (hg : ContDiffAt ℝ k g x)
    (hc : ContDiffAt ℝ k c x) (hdet : (g x).det ≠ 0) :
    ContDiffAt ℝ k (fun y => feed (s y) (g y) (c y)) x := by
  unfold feed
  exact ContDiffAt.sum fun m _ => (contDiffAt_pi.mp hc m).smul (feedCol_cd hs hg hdet m)

/-! ### The sources -/

theorem connectionRic_cd {γ : X → Ix → M} {dγ : X → Ix → Ix → M} (hγ : ContDiffAt ℝ k γ x)
    (hdγ : ContDiffAt ℝ k dγ x) :
    ContDiffAt ℝ k (fun y => connectionRic (γ y) (dγ y)) x := by
  have h a := contDiffAt_matrix.mp (contDiffAt_pi.mp hγ a)
  have h' i a := contDiffAt_matrix.mp (contDiffAt_pi.mp (contDiffAt_pi.mp hdγ i) a)
  unfold connectionRic
  refine contDiffAt_matrix.mpr fun i j => ?_
  simp only [of_apply]
  exact ContDiffAt.sum fun a _ => ((h' a a j i).sub (h' j a a i)).add
    (ContDiffAt.sum fun b _ => ((h a a b).mul (h b j i)).sub ((h a j b).mul (h b a i)))

theorem ricLow_cd (hg : ContDiffAt ℝ k g x) (hdg : ContDiffAt ℝ k dg x) (hdet : (g x).det ≠ 0) :
    ContDiffAt ℝ k (fun y => ricLow (g y) (dg y)) x := by
  unfold ricLow
  exact connectionRic_cd (gamma_cd hg hdg hdet)
    (contDiffAt_pi.mpr fun i =>
      cd_dir₂ (fun v z => gamma z v) hdg hg (contDiffAt_pi.mp hdg i)
        (gamma_cd contDiffAt_snd contDiffAt_fst hdet))

theorem dGaugeLow_cd (hs : ContDiffAt ℝ k s x) (hds : ContDiffAt ℝ k ds x)
    (hg : ContDiffAt ℝ k g x) (hdg : ContDiffAt ℝ k dg x) (hdet : (g x).det ≠ 0) :
    ContDiffAt ℝ k (fun y => dGaugeLow (s y) (ds y) (g y) (dg y)) x := by
  unfold dGaugeLow
  exact contDiffAt_pi.mpr fun i =>
    cd_dir₂ (fun v (z : Settings × M) => gauge z.1 z.2 v) hdg (hs.prodMk hg)
      ((contDiffAt_pi.mp hds i).prodMk (contDiffAt_pi.mp hdg i))
      (gauge_cd contDiffAt_snd.fst contDiffAt_snd.snd contDiffAt_fst hdet)

public theorem P_cd (hs : ContDiffAt ℝ k s x) (hds : ContDiffAt ℝ k ds x)
    (hg : ContDiffAt ℝ k g x) (hdg : ContDiffAt ℝ k dg x) (hdet : (g x).det ≠ 0) :
    ContDiffAt ℝ k (fun y => P (s y) (ds y) (g y) (dg y)) x := by
  unfold P
  exact (contDiffAt_const (c := (2 : ℝ))).smul (symmMat_cd (((ricLow_cd hg hdg hdet).sub
    (symGrad_cd (dGaugeLow_cd hs hds hg hdg hdet))).add
    (feed_cd hs hg (gauge_cd hs hg hdg hdet) hdet)))

theorem dFeed_cd (hs : ContDiffAt ℝ k s x) (hds : ContDiffAt ℝ k ds x) (hg : ContDiffAt ℝ k g x)
    (hdg : ContDiffAt ℝ k dg x) (hdet : (g x).det ≠ 0) (v : Vec) (dv : Ix → Vec) :
    ContDiffAt ℝ k (fun y => dFeed (s y) (ds y) (g y) (dg y) v dv) x := by
  unfold dFeed
  exact contDiffAt_pi.mpr fun i =>
    (feed_cd hs hg contDiffAt_const hdet).add (ContDiffAt.sum fun m _ =>
      (contDiffAt_const (c := v m)).smul
        (cd_dir (fun z : Settings × M => feedCol z.1 z.2 m) (hs.prodMk hg)
          ((contDiffAt_pi.mp hds i).prodMk (contDiffAt_pi.mp hdg i))
          (feedCol_cd contDiffAt_fst contDiffAt_snd hdet m)))

public theorem Q_cd (hs : ContDiffAt ℝ k s x) (hds : ContDiffAt ℝ k ds x)
    (hg : ContDiffAt ℝ k g x) (hdg : ContDiffAt ℝ k dg x) (hdet : (g x).det ≠ 0) :
    ContDiffAt ℝ k (fun y => Q (s y) (ds y) (g y) (dg y)) x := by
  refine cd_of_eval fun z => ?_
  simp only [Q_apply, Qfun, ricExpr]
  exact (contDiffAt_const (c := (2 : ℝ))).smul
    ((ContDiffAt.matrix_mulVec
      ((contDiffAt_const.sub (feed_cd hs hg contDiffAt_const hdet)).sub contDiffAt_const)
      (contractGamma_cd hg (gamma_cd hg hdg hdet) hdet)).add
      (gaugePrincipal_cd hg
        ((dFeed_cd hs hds hg hdg hdet z.1.1 z.1.2).add contDiffAt_const) hdet))

end

/-! ### Regularity of the constraint and residual fields -/

variable {k : ℕ∞ω} {S : Vec → Settings} {g : Vec → M} {x : Vec}

public theorem C_regular (hS : ContDiffAt ℝ k S x) (hg : ContDiffAt ℝ (k + 1) g x)
    (hdet : (g x).det ≠ 0) : ContDiffAt ℝ k (C S g) x :=
  gauge_cd hS (hg.of_le le_self_add) (hg.grad le_rfl) hdet

public theorem F_regular (hS : ContDiffAt ℝ (k + 1) S x)
    (hg : ContDiffAt ℝ (k + 2) g x)
    (hdet : (g x).det ≠ 0) : ContDiffAt ℝ k (F S g) x := by
  have hg' : ContDiffAt ℝ k g x := hg.of_le le_self_add
  exact ((hg'.matrix_inv hdet).wavePrincipal hg le_rfl).sub
    (P_cd (hS.of_le le_self_add) (hS.grad le_rfl) hg'
      (hg.grad (add_le_add_right one_le_two k)) hdet)

/-! ### Symmetry -/

open scoped Topology

public theorem pd_pd_symm (hs : ∀ᶠ y in 𝓝 x, (g y).IsSymm) (i j : Ix) :
    (pd i (pd j g) x).IsSymm :=
  pd_symm (hs.eventually_nhds.mono fun _ h => pd_symm h j) i

public theorem wave_symm (a : M) (hs : ∀ᶠ y in 𝓝 x, (g y).IsSymm) :
    (wavePrincipal a g x).IsSymm := by
  unfold wavePrincipal Matrix.IsSymm
  simp only [transpose_sum, transpose_smul, (pd_pd_symm hs _ _).eq]

public theorem F_symm (S : Vec → Settings) (hs : ∀ᶠ y in 𝓝 x, (g y).IsSymm) :
    (F S g x).IsSymm :=
  (wave_symm _ hs).sub (P_symm _ _ _ _)

/-! ### Application of reduction where the gauge vanishes -/

public theorem ricci_zero_iff [Reduction] (hS : ContDiffAt ℝ 1 S x)
    (hg : Coord.IsMetricAt 2 g x) (hc : ∀ᶠ y in 𝓝 x, C S g y = 0) :
    Coord.ricci g x = 0 ↔ F S g x = 0 := by
  have hgc : grad (C S g) x = 0 := (grad_congr (v := fun _ => 0) hc).trans (by
    funext i
    simp only [grad, pd, fderiv_fun_const, _root_.zero_apply, Pi.zero_apply])
  rw [Reduction.ricci_eq hS hg, ricExpr, hgc, hc.self_of_nhds,
    symGrad_linear.map_zero, feed_zero, sub_zero, zero_sub, neg_eq_zero]
  exact smul_eq_zero_iff_right (by norm_num : (1 / 2 : ℝ) ≠ 0)

end Regularity

/-!
## Einstein wave reduction: proofs

We compute the two identities without needing explicit component expansions of the
lower-order terms.

* First take the derivatives of the gauge and Christoffels. At fixed setting values and
  metric values, either of these is affine in the list of metric derivatives. Thus the
  part involving metric second derivatives is just the linear part of that affine function
  applied to the second derivatives, and the remaining terms are inferred by the chain
  rule without expanding. This lets us identify all terms of the Ricci identity using
  the principal calculation in `ric_symbol`.
* Then apply contracted Bianchi to obtain the propagation identity, using again a
  principal calculation (`box_symbol`).
-/

open _root_.Filter
open scoped Topology

section Calculus

variable {A B D : Type}
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup D] [NormedSpace ℝ D]

theorem chain₂ (f : A → B → D) {x : Vec} {a : Vec → A} {b : Vec → B}
    (ha : ContDiffAt ℝ 1 a x) (hb : ContDiffAt ℝ 1 b x)
    (hf : ContDiffAt ℝ 1 (Function.uncurry f) (a x, b x)) (i : Ix) :
    pd i (fun y => f (a y) (b y)) x =
    fderiv ℝ (fun z => f z (b x)) (a x) (pd i a x) +
    fderiv ℝ (f (a x)) (b x) (pd i b x) := by
  let F' := fderiv ℝ (Function.uncurry f) (a x, b x)
  have h := (hf.differentiableAt one_ne_zero).hasFDerivAt
  have h1 := (ha.differentiableAt one_ne_zero).hasFDerivAt
  have h2 := (hb.differentiableAt one_ne_zero).hasFDerivAt
  have hl := h.comp (f := fun z => (z, b x)) (a x)
    ((hasFDerivAt_id (a x)).prodMk (hasFDerivAt_const (b x) _))
  have hr := h.comp (f := fun z => (a x, z)) (b x)
    ((hasFDerivAt_const (a x) _).prodMk (hasFDerivAt_id (b x)))
  have htot := h.comp (f := fun y => (a y, b y)) x (h1.prodMk h2)
  unfold Function.comp Function.uncurry at hl hr htot
  unfold pd
  rw [hl.fderiv, hr.fderiv, htot.fderiv]
  change F' (pd i a x, pd i b x) = F' (pd i a x, 0) + F' (0, pd i b x)
  rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]

variable {u : Vec → A} {x : Vec}

public theorem grad2_apply (hu : ContDiffAt ℝ 2 u x) (i j : Ix) :
    grad (grad u) x i j = pd i (pd j u) x :=
  (pd_apply ((hu.grad (k := 1) le_rfl).differentiableAt one_ne_zero) j).symm

public theorem grad2_swap (hu : ContDiffAt ℝ 2 u x) (i j : Ix) :
    grad (grad u) x i j = grad (grad u) x j i := by
  rw [grad2_apply hu, grad2_apply hu, pd_comm hu]

public theorem wave_eq (hu : ContDiffAt ℝ 2 u x) (a : M) :
    wavePrincipal a u x = ∑ i, ∑ j, a i j • grad (grad u) x i j := by
  simp only [wavePrincipal, grad2_apply hu]

end Calculus

/-! ### Ricci identity -/

variable {S : Vec → Settings} {g : Vec → M} {x : Vec}

theorem fderiv_gauge (s : Settings) (G : M) (z v : Ix → M) :
    fderiv ℝ (gauge s G) z v = gaugePrincipal G v := by
  unfold gauge
  rw [fderiv_add_const]
  exact fderiv_linear (gaugePrincipal_linear G) z v

public theorem grad_C (hS : ContDiffAt ℝ 1 S x) (hg : ContDiffAt ℝ 2 g x)
    (hd : (g x).det ≠ 0) :
    grad (C S g) x =
    dGaugeLow (S x) (grad S x) (g x) (grad g x) +
    (fun i => gaugePrincipal (g x) (grad (grad g) x i)) := by
  have hg1 : ContDiffAt ℝ 1 g x := hg.of_le one_le_two
  funext i
  refine (chain₂ (fun z : Settings × M => gauge z.1 z.2) (hS.prodMk hg1) (hg.grad le_rfl)
    (gauge_cd contDiffAt_fst.fst contDiffAt_fst.snd contDiffAt_snd hd) i).trans ?_
  rw [pd_prodMk (hS.differentiableAt one_ne_zero) (hg1.differentiableAt one_ne_zero),
    fderiv_gauge]
  rfl

theorem grad_gamma (hg : ContDiffAt ℝ 2 g x) (hd : (g x).det ≠ 0) :
    grad (fun y => gamma (g y) (grad g y)) x =
    (fun i => fderiv ℝ (fun z => gamma z (grad g x)) (g x) (grad g x i)) +
    (fun i => gamma (g x) (grad (grad g) x i)) := by
  funext i
  refine (chain₂ gamma (hg.of_le one_le_two) (hg.grad le_rfl)
    (gamma_cd contDiffAt_fst contDiffAt_snd hd) i).trans ?_
  rw [fderiv_linear (gamma_linear (g x))]
  rfl

theorem ric_step' (hg : Coord.IsMetricAt 2 g x) :
    Coord.ricci g x - ricLow (g x) (grad g x) =
      symGrad (fun i => gaugePrincipal (g x) (grad (grad g) x i)) -
      (1 / 2 : ℝ) • wavePrincipal (g x)⁻¹ g x := by
  rw [ricci_conn, grad_gamma hg.contDiffAt hg.det_ne, wave_eq hg.contDiffAt]
  refine ric_symbol hg.isSymm _ _ _ (grad2_swap hg.contDiffAt) ?_
  intro i j
  rw [grad2_apply hg.contDiffAt]
  exact pd_pd_symm hg.eventually_isSymm i j

theorem ric_rearrange (R L H V W B : M)
    (h : R - L = H - (1 / 2 : ℝ) • W) :
    R = V + H - B - (1 / 2 : ℝ) • (W - (2 : ℝ) • (L - V + B)) := by
  rw [smul_sub, smul_smul, one_div, inv_mul_cancel₀ two_ne_zero, one_smul, ← one_div]
  rw [sub_eq_iff_eq_add.mp h]
  abel

theorem symGrad_symm (dc) : (symGrad dc).IsSymm := isSymm_symmMat _

theorem ricci_eq [CurvatureAPI] (hS : ContDiffAt ℝ 1 S x)
    (hg : Coord.IsMetricAt 2 g x) :
    Coord.ricci g x = ricExpr (S x) (g x) (C S g x) (grad (C S g) x) (F S g x) := by
  -- Since Ricci and its principal part are symmetric, so is the lower-order term.
  have h := ric_step' hg
  have hlow : (ricLow (g x) (grad g x)).IsSymm := by
    rw [← sub_sub_cancel (Coord.ricci g x) (ricLow _ _), h]
    exact hg.isSymm_ricci.sub ((symGrad_symm _).sub
      ((wave_symm _ hg.eventually_isSymm).smul _))
  rw [ricExpr, F, P, symmMat_of_isSymm ((hlow.sub (symGrad_symm _)).add (feed_symm _ _ _)),
    grad_C hS hg.contDiffAt hg.det_ne, symGrad_linear.map_add]
  exact ric_rearrange _ _ _ _ _ _ h

/-! ### Propagation identity -/

theorem pd_feed {c : Vec → Vec} (hS : ContDiffAt ℝ 1 S x) (hg : ContDiffAt ℝ 1 g x)
    (hc : ContDiffAt ℝ 1 c x) (hdet : (g x).det ≠ 0) (i : Ix) :
    pd i (fun y => feed (S y) (g y) (c y)) x =
      dFeed (S x) (grad S x) (g x) (grad g x) (c x) (grad c x) i := by
  have hc' k := (contDiffAt_pi.mp hc k).differentiableAt one_ne_zero
  have hcol k := (feedCol_cd hS hg hdet k).differentiableAt one_ne_zero
  have pdcol (k : Ix) :
      pd i (fun y => feedCol (S y) (g y) k) x =
        fderiv ℝ (fun z : Settings × M => feedCol z.1 z.2 k)
          (S x, g x) (grad S x i, grad g x i) := by
    have h : ContDiffAt ℝ 1 (fun z : Settings × M => feedCol z.1 z.2 k) (S x, g x) :=
      feedCol_cd contDiffAt_fst contDiffAt_snd hdet k
    refine (pd_fun_comp (f := fun y => (S y, g y)) (h.differentiableAt one_ne_zero)
      ((hS.prodMk hg).differentiableAt one_ne_zero)).trans ?_
    rw [pd_prodMk (hS.differentiableAt one_ne_zero) (hg.differentiableAt one_ne_zero)]
    rfl
  unfold dFeed feed
  have hprod (k : Ix) : DifferentiableAt ℝ (fun y => c y k • feedCol (S y) (g y) k) x :=
    ((contDiffAt_pi.mp hc k).smul (feedCol_cd hS hg hdet k)).differentiableAt one_ne_zero
  rw [pd_fun_sum (fun k _ => hprod k), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pd_fun_smul (hc' k) (hcol k), pd_apply (hc.differentiableAt one_ne_zero), pdcol]
  rfl

theorem d_ricExpr {c : Vec → Vec} {f : Vec → M} (hS : ContDiffAt ℝ 1 S x)
    (hg : ContDiffAt ℝ 1 g x) (hc : ContDiffAt ℝ 2 c x) (hf : ContDiffAt ℝ 1 f x)
    (hdet : (g x).det ≠ 0) :
    grad (fun y => ricExpr (S y) (g y) (c y) (grad c y) (f y)) x =
      (fun i => symGrad (grad (grad c) x i)) -
      (dFeed (S x) (grad S x) (g x) (grad g x) (c x) (grad c x) +
        (1 / 2 : ℝ) • grad f x) := by
  have hc1 := hc.of_le one_le_two
  have hdc := hc.grad (k := 1) le_rfl
  have hsym : ContDiffAt ℝ 1 symGrad (grad c x) := symGrad_cd contDiffAt_id
  have h1 := (symGrad_cd hdc).differentiableAt one_ne_zero
  have h2 := (feed_cd hS hg hc1 hdet).differentiableAt one_ne_zero
  have h3 : DifferentiableAt ℝ (fun y => (1 / 2 : ℝ) • f y) x :=
    (hf.differentiableAt one_ne_zero).const_smul (1 / 2 : ℝ)
  funext i
  rw [grad]
  unfold ricExpr
  rw [pd_fun_sub (DifferentiableAt.fun_sub h1 h2) h3, pd_fun_sub h1 h2,
    pd_feed hS hg hc1 hdet,
    pd_fun_comp (hsym.differentiableAt one_ne_zero) (hdc.differentiableAt one_ne_zero),
    fderiv_linear symGrad_linear, pd_fun_const_smul, sub_sub]
  rfl

public theorem bianchi [CurvatureAPI] (hg : Coord.IsMetricAt 3 g x) :
    gaugePrincipal (g x) (grad (Coord.ricci g) x) =
      Coord.ricci g x *ᵥ contractGamma (g x) (gamma (g x) (grad g x)) := by
  rw [gamma_eq]
  funext j
  unfold gaugePrincipal grad
  simp only [div_eq_inv_mul]
  rw [hg.bianchi_ricci]
  simp only [mulVec, dotProduct, contractGamma, of_apply, Finset.mul_sum]
  conv_lhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun a _ => ?_
  have hg2 : Coord.IsMetricAt 2 g x := hg.of_le (by decide)
  rw [hg2.isSymm_ricci.apply j b, mul_comm]

theorem box_finish {G : M} (hg : G.IsSymm)
    {d : Ix → Ix → Vec} (hswap : ∀ i j, d i j = d j i) {J : Ix → M} {b : Vec}
    (h : gaugePrincipal G ((fun i => symGrad (d i)) - J) = b) :
    (∑ i, ∑ j, G⁻¹ i j • d i j) =
      (2 : ℝ) • (b + gaugePrincipal G J) := by
  rw [(gaugePrincipal_linear G).map_sub, box_symbol hg d hswap] at h
  rw [← sub_eq_iff_eq_add.mp h, smul_smul, one_div, mul_inv_cancel₀ two_ne_zero, one_smul]

public theorem makeReduction [CurvatureAPI] : Reduction where
  ricci_eq := ricci_eq
  box_C {S g x} hS hg := by
    have hc : ContDiffAt ℝ 2 (C S g) x := C_regular hS hg.contDiffAt hg.det_ne
    have hf : ContDiffAt ℝ 1 (F S g) x := F_regular hS hg.contDiffAt hg.det_ne
    have hS1 := hS.of_le one_le_two
    have hg2 : Coord.IsMetricAt 2 g x := hg.of_le (by decide)

    -- Differentiate the Ricci identity in its neighborhood of validity.
    have hr : Coord.ricci g =ᶠ[𝓝 x]
        fun y => ricExpr (S y) (g y) (C S g y) (grad (C S g) y) (F S g y) := by
      filter_upwards [hS1.eventually (by simp), hg2.eventually (by simp)] with y hy hy'
      exact ricci_eq hy hy'
    have hd := (grad_congr hr).trans (d_ricExpr hS1 (hg2.contDiffAt.of_le one_le_two)
      hc hf hg.det_ne)

    -- Bianchi solves for the divergence of the gauge term.
    have hb := bianchi hg
    rw [hd, ricci_eq hS1 hg2] at hb
    rw [Q_apply, wave_eq hc]
    exact box_finish hg.isSymm (grad2_swap hc) hb

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.PDE.Ein.makeReduction

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein
