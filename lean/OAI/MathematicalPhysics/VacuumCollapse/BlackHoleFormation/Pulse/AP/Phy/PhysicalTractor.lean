module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan.GeometryAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Coord.ManConformalBridge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Coord.CurvatureFn

/-!
# Coordinate tractor calculus

Besides the fixed tractor space and Cartan connections of SmoothBranching,
we use the splitting of the tractor bundle determined by a spacetime metric,
represented in coordinate components. This is convenient for taking radial
parallel transport when extracting AP fields from a conformal spacetime.

* In coordinate slots: tractor metric `block`, connection `nominal`, and
  the tractor of a given scale (`scaleCoord`). Formulas work across scri.
* Conversion to/from normal connections on the fixed tractor space via
  isometries `TrivX`.
* Convergence of `nominal` from metric jet convergence in the sense of
  `TendsCAt`, also after reparametrization.

Independent of AP-specific details.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Phy

set_option autoImplicit false
@[expose] public section
noncomputable section
open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix
open scoped _root_.Matrix Matrix.Norms.Elementwise _root_.ContDiff ComplexConjugate
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
open scoped SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

/-!
## Coordinate tractor slots

Maps from the split bundle for a metric g to the fixed tractor space.
At this level we only use the pointwise metric, not any derivatives.
-/

section Slot

open _root_.Matrix SmoothBranching.Cartan

/-- Column matrix for a map out of coordinate slots. -/
def trCols (y x : V 6) (e : Frame) : Mat 6 6 :=
  (Matrix.of (Fin.cons y (Fin.cons x e)))ᵀ

lemma trCols_Y (y x : V 6) (e : Frame) : trCols y x e *ᵥ Y₀ = y :=
  (mulVec_single_one _ _).trans (by rfl)

lemma trCols_X (y x : V 6) (e : Frame) : trCols y x e *ᵥ X = x := by
  rw [X, mulVec_single_one]
  rfl

lemma trCols_mulVec (y x : V 6) (e : Frame) (v : V 6) :
    trCols y x e *ᵥ v = assemble x e y v := by
  funext i
  rw [mulVec, dotProduct_comm, dot_slots, assemble, evalOne,
    Pi.add_apply, Pi.add_apply, Finset.sum_apply, add_assoc]
  simp [trCols, dotProduct, middle_apply]

lemma trCols_mid (y x : V 6) (e : Frame) (v : V 4) :
    trCols y x e *ᵥ ofMiddle v = evalOne e v := by
  rw [trCols_mulVec, assemble, ofMiddle_zero, ofMiddle_one,
    zero_smul, zero_smul, add_zero, zero_add, middle_ofMiddle]

lemma linMid : IsLinearMap ℝ ofMiddle := ⟨ofMiddle_add, ofMiddle_smul⟩

lemma evalOne_linear {E : Type*} [AddCommGroup E] [Module ℝ E] (f : Fin 4 → E) :
    IsLinearMap ℝ (evalOne f) := ⟨evalOne_add _, evalOne_smul _⟩

lemma slot_ext {A B : Mat 6 6} (hx : A *ᵥ X = B *ᵥ X) (hy : A *ᵥ Y₀ = B *ᵥ Y₀)
    (hm : ∀ i, A *ᵥ ofMiddle (Pi.single i 1) = B *ᵥ ofMiddle (Pi.single i 1)) :
    A = B := by
  refine (basis_frameMid (m := 1) (by simp)).ext_mat hx hy fun i => ?_
  rw [frameMid, ← mulVec_single_one, one_mulVec]
  exact hm i

lemma eval_frameMid (m : Mat 4 4) (v : V 4) :
    evalOne (frameMid m) v = ofMiddle (m *ᵥ v) :=
  IsLinearMap.ext_single (evalOne_linear _) (linMid.comp IsLinearMap.mulVec)
    (fun i => by rw [evalOne_single, mulVec_single_one]; rfl) v

lemma cd_trCols {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ∞ω} {z : E}
    {y x : E → V 6} {e : E → Frame}
    (hy : ContDiffAt ℝ k y z) (hx : ContDiffAt ℝ k x z) (he : ContDiffAt ℝ k e z) :
    ContDiffAt ℝ k (fun z => trCols (y z) (x z) (e z)) z := by
  apply contDiffAt_matrix.mpr
  intro i j
  cases j using Fin.cases with
  | zero => exact contDiffAt_pi.mp hy _
  | succ j =>
    cases j using Fin.cases with
    | zero => exact contDiffAt_pi.mp hx _
    | succ j =>
      simp only [trCols, transpose_apply, of_apply, Fin.cons_succ]
      exact contDiffAt_pi.mp (contDiffAt_pi.mp he j) i

/-- Tractor metric in coordinate slots. -/
def block (g : Mat 4 4) : Mat 6 6 :=
  trCols X Y₀ (frameMid g)

lemma block_mulVec (g : Mat 4 4) (v : V 6) :
    block g *ᵥ v = tx (v 1) (tx (v 0) (g *ᵥ middle v)) := by
  rw [block, trCols_mulVec, assemble, eval_frameMid]
  apply slots_ext
  · simp
  · simp; rfl
  · rw [middle_add, middle_add, middle_smul, middle_smul, middle_ofMiddle, middle_X,
      middle_Y₀, smul_zero, smul_zero, add_zero, zero_add, middle_tx]

lemma bil_block (g : Mat 4 4) (u v : V 6) :
    bil (block g) u v = u 0 * v 1 + u 1 * v 0 + bil g (middle u) (middle v) := by
  rw [bil, block_mulVec, dot_slots, middle_tx, add_assoc]
  rfl

lemma cd_block {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ∞ω} {z : E}
    {g : E → Mat 4 4} (hg : ContDiffAt ℝ k g z) :
    ContDiffAt ℝ k (fun z => block (g z)) z :=
  cd_trCols contDiffAt_const contDiffAt_const (cd_frameMid hg)

variable {g : Mat 4 4} {T S : Mat 6 6}

lemma det_block (hg : g.det ≠ 0) : (block g).det ≠ 0 := by
  apply mulVec_surjective_iff_det_ne.mp
  intro v
  obtain ⟨ξ, hξ⟩ := mulVec_surjective_iff_det_ne.mpr hg (middle v)
  use tx (v 1) (tx (v 0) ξ)
  rw [block_mulVec, middle_tx, hξ]
  exact tx_middle v

/-- Weighted adjoint. For a trivializing fiber isometry this equals
its inverse, but we'll also want smooth dependence without assuming T
invertible. -/
def back (g : Mat 4 4) (T : Mat 6 6) : Mat 6 6 :=
  (block g)⁻¹ * Tᵀ * tau

/-- Fiber isometry trivializing into the fixed tractor space. -/
structure Triv (g : Mat 4 4) (T : Mat 6 6) : Prop where
  pull : SmoothBranching.pull tau T = block g
  nd : g.det ≠ 0

/-- Fiber isometry that respects X. -/
structure TrivX (g : Mat 4 4) (T : Mat 6 6) : Prop extends Triv g T where
  fix : T *ᵥ X = X

lemma Triv.bil_eq (h : Triv g T) (u v : V 6) :
    pair (T *ᵥ u) (T *ᵥ v) = bil (block g) u v := by
  rw [pair, ← bil_pull, h.pull]

lemma Triv.mid_eq (h : Triv g T) (ξ η : V 4) :
    pair (T *ᵥ ofMiddle ξ) (T *ᵥ ofMiddle η) = bil g ξ η := by
  simp only [h.bil_eq, bil_block, middle_ofMiddle, ofMiddle_zero, ofMiddle_one,
    zero_mul, zero_add]

lemma Triv.det (h : Triv g T) : T.det ≠ 0 :=
  (pull_det_ne_iff.mp (h.pull.symm ▸ det_block h.nd)).2

lemma Triv.eq_inv (h : Triv g T) : back g T = T⁻¹ := by
  apply left_inv_eq_left_inv _ (mat_inv_mul h.det)
  rw [back, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Tᵀ]
  rw [show Tᵀ * tau * T = _ from h.pull, mat_inv_mul (det_block h.nd)]

lemma Triv.post (h : Triv g T) (hs : IsOrtho S) : Triv g (S * T) := by
  refine ⟨?_, h.nd⟩
  apply bil_ext
  intro u v
  rw [bil_pull, ← mulVec_mulVec, ← mulVec_mulVec]
  exact (hs.pair_map ..).trans (h.bil_eq ..)

lemma TrivX.top (h : TrivX g T) (u : V 6) : (T *ᵥ u) 0 = u 0 := by
  rw [← pair_X_right (T *ᵥ u), ← h.fix, h.bil_eq]
  simp [bil_block, bil_zero_right]

lemma TrivX.pull_mid (h : TrivX g T) :
    pull (eta 4) (quotientMap T) = g := by
  apply bil_ext
  intro ξ η
  rw [bil_pull, quotientMap_mulVec, quotientMap_mulVec, ← h.mid_eq, pair_slots,
    h.top, h.top, ofMiddle_zero, ofMiddle_zero, zero_mul, mul_zero, zero_add, zero_add]

lemma TrivX.det_mid (h : TrivX g T) : (quotientMap T).det ≠ 0 :=
  (pull_det_ne_iff.mp (h.pull_mid.symm ▸ h.nd)).2

lemma TrivX.inv_X (h : TrivX g T) : T⁻¹ *ᵥ X = X := by
  calc
    _ = T⁻¹ *ᵥ T *ᵥ X := by rw [h.fix]
    _ = X := inv_mulVec_mulVec₀ h.det X

lemma TrivX.rel (h : TrivX g T) (hs : TrivX g S) :
    IsGauge (T * S⁻¹) := by
  constructor
  · apply isOrtho_iff_pair.mpr
    intro u v
    rw [← mulVec_mulVec, ← mulVec_mulVec, h.bil_eq, ← hs.bil_eq,
      mulVec_inv_mulVec₀ hs.det, mulVec_inv_mulVec₀ hs.det]
  · use 1
    rw [← mulVec_mulVec, hs.inv_X, h.fix, one_smul]

lemma TrivX.back_mid (h : TrivX g T) :
    quotientMap (back g T) = (quotientMap T)⁻¹ := by
  have hm (v : V 6) (hv : v 0 = 0) :
      quotientMap T⁻¹ *ᵥ middle v = middle (T⁻¹ *ᵥ v) := by
    conv_rhs => rw [← slots_decomp v]
    rw [hv, zero_smul, zero_add, mulVec_add, mulVec_smul, h.inv_X, middle_add,
      middle_smul, middle_X, smul_zero, zero_add, quotientMap_mulVec]
  rw [h.eq_inv]
  apply left_inv_eq_left_inv _ (mat_inv_mul h.det_mid)
  apply ext_of_mulVec_single
  intro i
  rw [← mulVec_mulVec, quotientMap_mulVec T, hm _ ((h.top _).trans (ofMiddle_zero _)),
    inv_mulVec_mulVec₀ h.det, middle_ofMiddle, one_mulVec]

/-- Block-diagonal frame. -/
def split (m : Mat 4 4) : Mat 6 6 :=
  trCols Y₀ X (frameMid m)

lemma split_Y (m) : split m *ᵥ Y₀ = Y₀ := trCols_Y ..
lemma split_X (m) : split m *ᵥ X = X := trCols_X ..

lemma split_mid (m : Mat 4 4) (ξ : V 4) : split m *ᵥ ofMiddle ξ = ofMiddle (m *ᵥ ξ) :=
  (trCols_mid ..).trans (eval_frameMid ..)

lemma trivX_trCols {y : V 6} {f : Frame} (h : IsBasis X f y) :
    TrivX (gram f) (trCols y X f) := by
  refine ⟨⟨?_, h.det⟩, trCols_X ..⟩
  apply bil_ext
  intro u v
  rw [bil_pull, trCols_mulVec, trCols_mulVec, bil_block]
  exact h.pair_assemble ..

lemma trivX_split {m : Mat 4 4} (he : pull (eta 4) m = g) (hd : g.det ≠ 0) :
    TrivX g (split m) := by
  subst g
  rw [← gram_frameMid]
  exact trivX_trCols (basis_frameMid (pull_det_ne_iff.mp hd).2)

lemma cd_split {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ∞ω} {z : E}
    {m : E → Mat 4 4} (hm : ContDiffAt ℝ k m z) :
    ContDiffAt ℝ k (fun z => split (m z)) z :=
  cd_trCols contDiffAt_const contDiffAt_const (cd_frameMid hm)

end Slot

/-!
## Coordinate tractor connection

We form the tractor connection in a metric splitting, allowing a
varying tractor metric `block g`. This `nominal` connection involves
up to second derivatives of g (Schouten). It is a metric connection
(`nominal_metric`), even if not skew in these slots.
-/

section Nominal
open scoped SmoothBranching.RealArith

open _root_.Matrix SmoothBranching.Cartan

def nominalSlot (g : Mat 4 4) (Γ : T3 4) (P : Mat 4 4) : Fiber :=
  fun i => trCols
    (ofMiddle (g⁻¹ *ᵥ P i))
    (ofMiddle (Pi.single i 1))
    (fun j => ofMiddle (fun k => Γ k i j) - g i j • Y₀ - P i j • X)

def nominal (g : V 4 → Mat 4 4) : Cartan.Conn :=
  fun z => nominalSlot (g z) (Coord.christ g z) (Coord.schouten g z)

variable (g : V 4 → Mat 4 4) (z : V 4)

lemma nominal_Y (i) : nominal g z i *ᵥ Y₀ =
    ofMiddle ((g z)⁻¹ *ᵥ (Coord.schouten g z) i) := trCols_Y ..

lemma nominal_X (i) : nominal g z i *ᵥ X = ofMiddle (Pi.single i 1) := trCols_X ..

lemma nominal_mid (i j) : nominal g z i *ᵥ ofMiddle (Pi.single j 1) =
    ofMiddle (fun k => Coord.christ g z k i j) - g z i j • Y₀ - Coord.schouten g z i j • X :=
  (trCols_mid ..).trans (evalOne_single ..)

lemma linSubSmul {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {a : E → F} {b : E → ℝ} (ha : IsLinearMap ℝ a) (hb : IsLinearMap ℝ b)
    (v : F) : IsLinearMap ℝ (fun ξ => a ξ - b ξ • v) :=
  ((ha.mk' a) - (hb.mk' b).smulRight v).isLinear

lemma eval_nominal_Y (ξ : V 4) :
    evalOne (nominal g z) ξ *ᵥ Y₀ =
      ofMiddle ((g z)⁻¹ *ᵥ ((Coord.schouten g z)ᵀ *ᵥ ξ)) := by
  rw [evalOne_mulVec]
  refine IsLinearMap.ext_single (evalOne_linear _)
    (linMid.comp (IsLinearMap.mulVec.comp IsLinearMap.mulVec)) ?_ ξ
  intro i
  rw [evalOne_single, nominal_Y, mulVec_single_one]
  rfl

lemma eval_nominal_X (ξ : V 4) :
    evalOne (nominal g z) ξ *ᵥ X = ofMiddle ξ := by
  rw [evalOne_mulVec]
  exact IsLinearMap.ext_single (evalOne_linear _) linMid
    (fun _ => (evalOne_single ..).trans (nominal_X ..)) ξ

lemma eval_nominal_mid (ξ η : V 4) :
    evalOne (nominal g z) ξ *ᵥ ofMiddle η =
      ofMiddle (Coord.christApply g z ξ η) - bil (g z) ξ η • Y₀ -
        bil (Coord.schouten g z) ξ η • X := by
  refine IsLinearMap.ext_single (IsLinearMap.mulVec.comp linMid)
    (linSubSmul (linSubSmul (linMid.comp Coord.christApply_linear2)
      bil_linear2 Y₀) bil_linear2 X) ?_ η
  intro j
  rw [evalOne_mulVec]
  refine IsLinearMap.ext_single (evalOne_linear _)
    (linSubSmul (linSubSmul (linMid.comp Coord.christApply_linear1)
      bil_linear1 Y₀) bil_linear1 X) ?_ ξ
  intro i
  rw [evalOne_single, nominal_mid, bil_single, bil_single,
    show Coord.christApply g z (Pi.single i 1) (Pi.single j 1) =
      fun k => Coord.christ g z k i j from funext fun _ => Coord.christApply_single ..]

variable {g z}

lemma bil_block_Y (g : Mat 4 4) (v) : bil (block g) Y₀ v = v 1 := by
  simp [bil_block, bil_zero_left]

lemma bil_block_X (g : Mat 4 4) (v) : bil (block g) X v = v 0 := by
  simp [bil_block, bil_zero_left]

lemma bil_block_mid (g : Mat 4 4) (ξ v) :
    bil (block g) (ofMiddle ξ) v = bil g ξ (middle v) := by
  simp [bil_block]

lemma isSymm_block {g : Mat 4 4} (hg : g.IsSymm) : (block g).IsSymm :=
  isSymm_iff_bil.mpr fun _ _ => by
    rw [bil_block, bil_block, bil_comm hg]; rarith

lemma bil_nominal (hg : Coord.IsMetricAt 1 g z) (ξ : V 4) (u v : V 6) :
    bil (block (g z)) (evalOne (nominal g z) ξ *ᵥ u) v =
      u 0 * bil (Coord.schouten g z) ξ (middle v) + u 1 * bil (g z) ξ (middle v) +
      (bil (g z) (Coord.christApply g z ξ (middle u)) (middle v)
       - bil (g z) ξ (middle u) * v 1 - bil (Coord.schouten g z) ξ (middle u) * v 0) := by
  conv_lhs => rw [← slots_decomp u]
  simp only [mulVec_add, mulVec_smul, eval_nominal_Y, eval_nominal_X, eval_nominal_mid,
    bil_add_left, bil_sub_left, bil_smul_left, bil_block_mid, bil_block_X, bil_block_Y]
  rw [bil_eq_dot hg.isSymm, mulVec_inv_mulVec₀ hg.det_ne, dotProduct_comm,
    ← bil, bil_transpose]

private lemma fd_bil {m : ℕ} {G : V 4 → Mat m m} (h : DifferentiableAt ℝ G z)
    (u v : V m) (ξ : V 4) :
    fderiv ℝ (fun z => bil (G z) u v) z ξ = bil (fderiv ℝ G z ξ) u v := by
  rw [fderiv_bil h (differentiableAt_const u) (differentiableAt_const v)]
  simp [bil_zero_left, bil_zero_right]

lemma nominal_metric [CurvatureAPI] (hg : Coord.IsMetricAt 1 g z) (ξ : V 4) :
    fderiv ℝ (fun z => block (g z)) z ξ =
      (evalOne (nominal g z) ξ)ᵀ * block (g z) + block (g z) * evalOne (nominal g z) ξ := by
  have dg := hg.contDiffAt.differentiableAt one_ne_zero
  have db := (cd_block hg.contDiffAt).differentiableAt one_ne_zero
  apply bil_ext
  intro u v
  rw [← fd_bil db]
  simp only [bil_block]
  rw [fderiv_const_add, fd_bil dg, hg.bil_fderiv,
    add_bil, ← bil_mulVec_left, ← bil_mulVec_right, bil_nominal hg,
    bil_comm (isSymm_block hg.isSymm) u, bil_nominal hg,
    bil_comm hg.isSymm (middle u)]
  rarith

lemma cd_nominalSlot {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g P : E → Mat 4 4} {Γ : E → T3 4} {k : ℕ∞ω} {z : E}
    (hg : ContDiffAt ℝ k g z) (hd : (g z).det ≠ 0)
    (hΓ : ContDiffAt ℝ k Γ z) (hp : ContDiffAt ℝ k P z) :
    ContDiffAt ℝ k (fun z => nominalSlot (g z) (Γ z) (P z)) z := by
  apply contDiffAt_pi.mpr
  intro i
  refine cd_trCols (cd_ofMiddle ((hg.matrix_inv hd).matrix_mulVec
    (contDiffAt_pi.mpr fun _ => hp.matrix_elem _ _))) contDiffAt_const
    (contDiffAt_pi.mpr fun j => ?_)
  have hc : ContDiffAt ℝ k (fun z a => Γ z a i j) z := contDiffAt_pi.mpr fun a =>
    contDiffAt_pi.mp (contDiffAt_pi.mp (contDiffAt_pi.mp hΓ a) i) j
  exact ((cd_ofMiddle hc).sub ((hg.matrix_elem _ _).smul contDiffAt_const)).sub
    ((hp.matrix_elem _ _).smul contDiffAt_const)

end Nominal

/-!
## Coordinate tractor connection convergence

We need convergence as seen through reparametrizations which need not
be diffeomorphisms, and even for input fields not solving the metric
equations. We therefore realize `nominal` explicitly as a smooth
function of the two-jet, using nonsingularity but not symmetry.
-/

section NominalJet

open _root_.Matrix SmoothBranching.Cartan _root_.Filter
open scoped Topology

open SmoothBranching.Coord.CurvatureFn

variable {ι : Type*} {l : Filter ι} {k : ℕ∞ω}

lemma tends_nominal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z : E} {π : E → V 4} (hπ : ContinuousAt π z)
    {gs : ι → V 4 → Mat 4 4} {g : V 4 → Mat 4 4}
    (h : TendsCAt k l (fun i => gs i ∘ π) (g ∘ π) z)
    (h1 : ∀ a, TendsCAt k l (fun i => pd a (gs i) ∘ π) (pd a g ∘ π) z)
    (h2 : ∀ a b, TendsCAt k l (fun i => pd a (pd b (gs i)) ∘ π) (pd a (pd b g) ∘ π) z)
    (hd : (g (π z)).det ≠ 0)
    (hc : ContDiffAt ℝ 2 g (π z))
    (he : ∀ᶠ u in l ×ˢ 𝓝 z, ContDiffAt ℝ 2 (gs u.1) (π u.2)) :
    TendsCAt k l (fun i => nominal (gs i) ∘ π) (nominal g ∘ π) z := by
  let Q (j : J2 4) := nominalSlot j.1 (christ (lower j)) (schouten j)
  have eq {g : V 4 → Mat 4 4} {x} (hc : ContDiffAt ℝ 2 g x) (hd : (g x).det ≠ 0) :
      Q (j2 g x) = nominal g x := by
    dsimp only [Q]
    rw [schouten_j2 hc hd]
    rfl
  have hQ : ContDiffAt ℝ k Q (j2 g (π z)) :=
    cd_nominalSlot contDiffAt_fst hd ((cd_christ hd).comp _ cd_lower.contDiffAt)
      (cd_schouten hd)
  have hj : TendsCAt k l (fun i => j2 (gs i) ∘ π) (j2 g ∘ π) z :=
    h.prodMk ((TendsCAt.pi h1).prodMk (TendsCAt.pi fun _ => TendsCAt.pi (h2 _)))
  apply (hj.post hQ).congr
  · exact (he.and (h.tendsto.matrix_det.eventually_ne hd)).mono fun _ hu => eq hu.1 hu.2
  · exact hπ.eventually (((hc.eventually (by decide)).and
      (hc.continuousAt.matrix_det.eventually_ne hd)).mono fun _ hy => eq hy.1 hy.2)

lemma cd_nominal {g : V 4 → Mat 4 4} {z : V 4}
    (hg : ContDiffAt ℝ (k + 2) g z) (hd : (g z).det ≠ 0) :
    ContDiffAt ℝ k (nominal g) z := by
  have h1 (i) : ContDiffAt ℝ (k + 1) (pd i g) z := hg.pd i (by rw [add_assoc, one_add_one_eq_two])
  have hc : ContDiffAt ℝ 2 g z := hg.of_le le_add_self
  exact (tends_nominal (gs := fun _ => g) (l := pure ()) continuousAt_id
    (hg.of_le le_self_add).tendsCAt (fun i => ((h1 i).of_le le_self_add).tendsCAt)
    (fun i j => ((h1 j).pd i le_rfl).tendsCAt) hd hc
    (tendsto_snd.eventually (hc.eventually (by decide)))).contDiffAt

end NominalJet

/-!
## Canonical presentation of normal connections via bases

Given a normal connection (trivialized as usual), it intertwines with the
coordinate-slot connection for the corresponding spacetime metric. The
trivialization is by the connection frame (`based`); see
`eq_gauge_based`.

Here and below we extend the usage of the coordinate operation `changeGauge`
to maps such as these trivializations, even though `IsGauge` does not apply
between different tractor spaces.
-/

section Based

open _root_.Filter _root_.Matrix SmoothBranching.Cartan
open scoped Topology

/-- Based matrix of the connection fibre. -/
def based (a : Fiber) : Mat 6 6 := trCols (Y a) X (e a)

lemma trivX_based {a : Fiber} (ha : Good a) : TrivX (metric a) (based a) :=
  trivX_trCols ha.basis

lemma based_X (a) : based a *ᵥ X = X := trCols_X ..
lemma based_Y (a) : based a *ᵥ Y₀ = Y a := trCols_Y ..
lemma based_mid (a) (ξ) : based a *ᵥ ofMiddle ξ = evalOne (e a) ξ := trCols_mid ..
lemma based_mid_single (a i) : based a *ᵥ ofMiddle (Pi.single i 1) = e a i :=
  (based_mid ..).trans (evalOne_single ..)

variable {A : Cartan.Conn} {z : V 4} {k : ℕ∞ω}

lemma cd_based (ha : Regular A k z) : ContDiffAt ℝ k (fun t => based (A t)) z :=
  cd_trCols (cd_Y ha.cd ha.good.det) contDiffAt_const (cd_e ha.cd)

lemma D_based (ha : Regular A 1 z) (i : Fin 4) (v : V 6) :
    D A (fun t => based (A t) *ᵥ v) z i =
      (pd i (fun t => based (A t)) z + A z i * based (A z)) *ᵥ v := by
  rw [D, add_mulVec, mulVec_mulVec,
    pd_matrix_mulVec ((cd_based ha).differentiableAt one_ne_zero) (differentiableAt_const v),
    pd_const, mulVec_zero, add_zero]

variable {g g' : V 4 → Mat 4 4}

lemma nominal_congr (hg : g =ᶠ[𝓝 z] g') : nominal g z = nominal g' z := by
  rw [nominal, hg.self_of_nhds, Coord.christ_congr hg, Coord.schouten_congr hg]
  rfl

variable [GeometryAPI]

lemma intertwine (ha : Regular A 2 z) (hn : ∀ᶠ t in 𝓝 z, Normal A t)
    (hm : toMetric A =ᶠ[𝓝 z] g) (i : Fin 4) :
    pd i (fun t => based (A t)) z + A z i * based (A z) =
      based (A z) * nominal g z i := by
  have ha' := ha.of_le (show (1 : ℕ∞ω) ≤ 2 by decide)
  have hp := (normal_to_curvature ha (hn.mono fun _ h => h.k) hn.self_of_nhds.l).1
  rw [← nominal_congr hm]
  apply slot_ext
  · rw [← mulVec_mulVec, nominal_X, based_mid_single, ← D_based ha']
    simp only [based_X, D_X]
  · rw [← mulVec_mulVec, nominal_Y, based_mid, ← D_based ha']
    simp only [based_Y, D_Y ha', hp]
    rfl
  · intro j
    rw [← mulVec_mulVec, nominal_mid, mulVec_sub, mulVec_sub, mulVec_smul, mulVec_smul,
      based_mid, based_X, based_Y, ← D_based ha']
    simp only [based_mid_single, D_e_of_K ha' hn.self_of_nhds.k, hp]
    rfl

lemma eq_gauge_based (ha : Regular A 2 z) (hn : ∀ᶠ t in 𝓝 z, Normal A t)
    (hm : toMetric A =ᶠ[𝓝 z] g) :
    A z = changeGauge (nominal g) (fun t => based (A t)) z :=
  (eq_changeGauge_iff (H := fun t => based (A t)) (trivX_based ha.good).det).mpr fun i => by
    rw [← intertwine ha hn hm, add_sub_cancel_left]

omit [GeometryAPI] in
lemma eval_changeGauge {B : Cartan.Conn} {T : V 4 → Mat 6 6}
    (hd : (T z).det ≠ 0) (ξ : V 4) :
    evalOne (changeGauge B T z) ξ * T z =
      T z * evalOne (B z) ξ - fderiv ℝ T z ξ := by
  rewrite [fderiv_apply_eq_sum_pd]
  simp only [evalOne, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
    smul_mul_assoc, mul_smul_comm, changeGauge_mul hd, smul_sub]

lemma intertwine_fd (ha : Regular A 2 z) (hn : ∀ᶠ t in 𝓝 z, Normal A t)
    (hm : toMetric A =ᶠ[𝓝 z] g) (ξ : V 4) :
    fderiv ℝ (fun t => based (A t)) z ξ =
      based (A z) * evalOne (nominal g z) ξ - evalOne (A z) ξ * based (A z) := by
  conv_rhs => arg 2; arg 1; rw [eq_gauge_based ha hn hm]
  have hd : ((fun t => based (A t)) z).det ≠ 0 := (trivX_based ha.good).det
  rw [eval_changeGauge (T := fun t => based (A t)) hd, sub_sub_cancel]

end Based

/-!
## Normality and the scale tractor in coordinate slots

Conversely, pushed by a trivializing fiber isometry fixing X,
the coordinate connection gives a normal connection (`normal_trivX`).
And, for a metric scale solving the physical Einstein equation, there is
a parallel tractor in coordinate slots too (`parallel_scaleCoord`).
Both by comparison with Cartan's canonical construction in a split
trivialization, using that this construction gives a normal connection
so the preceding presentation result applies to identify it with the
coordinate connection.
-/

section CoordinateGauge

open _root_.Filter _root_.Matrix SmoothBranching.Cartan
open scoped Topology

/-- The parallel-scale candidate in coordinate slots. -/
def scaleCoord (g : V 4 → Mat 4 4) (u : V 4 → ℝ) (z : V 4) : V 6 :=
  let s := -metricTrace (g z) (Coord.hessian g u z + u z • Coord.schouten g z) / 4
  u z • Y₀ + s • X + ofMiddle (Coord.gradUp g u z)

lemma canonI_eq (g m : V 4 → Mat 4 4) (u : V 4 → ℝ) (z : V 4) :
    canonI g m u z = split (m z) *ᵥ scaleCoord g u z := by
  unfold scaleCoord
  dsimp only
  rw [mulVec_add, mulVec_add, mulVec_smul, mulVec_smul, split_Y, split_X, split_mid,
    ← eval_frameMid]
  rfl

variable {g m : V 4 → Mat 4 4} {u : V 4 → ℝ} {z : V 4}

lemma diff_scaleCoord (hg : Coord.IsMetricAt 4 g z) (hu : ContDiffAt ℝ 4 u z) :
    DifferentiableAt ℝ (scaleCoord g u) z := by
  have hu1 := hu.of_le (show (1 : ℕ∞ω) ≤ 4 by decide)
  have h := cd_metricTrace (hg.contDiffAt.of_le (by decide)) hg.det_ne
    (((hg.of_le (by decide)).hessian_contDiffAt (hu.of_le (by decide))).add
      (hu1.smul (hg.schouten_contDiffAt (by decide))))
  apply ContDiffAt.differentiableAt _ one_ne_zero
  exact ((hu1.smul contDiffAt_const).add ((h.neg.div_const _).smul contDiffAt_const)).add
    (cd_ofMiddle ((hg.of_le (by decide)).gradUp_contDiffAt (hu.of_le (by decide))))

lemma trivX_of_framed (hf : Framed g m 4 z) : TrivX (g z) (split (m z)) :=
  trivX_split hf.pull.self_of_nhds hf.isMetricAt.det_ne

variable [GeometryAPI]

lemma canon_eq_gauge (hf : Framed g m 4 z) :
    canon g m z = changeGauge (nominal g) (fun z => split (m z)) z := by
  have hr : Regular (canon g m) 2 z := regular_canon hf
  have he := hf.eventually (by decide)
  exact (eq_gauge_based hr (he.mono fun _ ht => normal_canon ht)
    (he.mono fun _ ht => ht.canon_metric)).trans
      (changeGauge_congr rfl (he.mono fun t ht => by
        change based (canon g m t) = split (m t)
        rw [based, ht.canon_Y, ht.canon_e]; rfl))

lemma parallel_scaleCoord {κ : ℝ} (hf : Framed g m 4 z) (hu : ContDiffAt ℝ 4 u z)
    (hv : z ∈ einClosure g u κ) :
    D (nominal g) (scaleCoord g u) z = 0 := by
  have h := (vac_canon hf hu hv).parallel
  rw [D_congr (canon_eq_gauge hf) (Eventually.of_forall (canonI_eq g m u))] at h
  have hd := (trivX_of_framed hf).det
  funext i
  apply mulVec_injective_iff_det_ne.mpr hd
  rw [Pi.zero_apply, mulVec_zero,
    ← D_changeGauge (H := fun t => split (m t)) hd
      ((cd_split hf.cd).differentiableAt (by decide)) (diff_scaleCoord hf.isMetricAt hu), h]
  rfl

variable {T : V 4 → Mat 6 6}

omit [GeometryAPI] in
lemma framed_trivX (hc : ContDiffAt ℝ 4 T z)
    (hs : ∀ᶠ t in 𝓝 z, TrivX (g t) (T t)) :
    Framed g (fun t => quotientMap (T t)) 4 z :=
  ⟨cd_quotientMap hc, hs.self_of_nhds.det_mid, hs.mono fun _ ht => ht.pull_mid⟩

lemma normal_trivX [GaugeAPI] (hc : ContDiffAt ℝ 4 T z)
    (hs : ∀ᶠ t in 𝓝 z, TrivX (g t) (T t)) :
    Normal (changeGauge (nominal g) T) z := by
  let m t := quotientMap (T t)
  have hf : Framed g m 4 z := framed_trivX hc hs
  have he := hf.eventually (by decide)
  have hr : Regular (canon g m) 2 z := regular_canon hf
  let S t := split (m t)
  let H t := T t * (S t)⁻¹
  have cS : ContDiffAt ℝ 4 S z := cd_split hf.cd
  have cH : ContDiffAt ℝ 4 H z :=
    hc.matrix_mul (cS.matrix_inv (trivX_of_framed hf).det)
  have hg : ∀ᶠ t in 𝓝 z, IsGauge (H t) :=
    (hs.and he).mono fun _ ht => ht.1.rel (trivX_of_framed ht.2)
  have hn := normal_changeGauge (hr.of_le (by decide)) (cH.of_le (by decide)) hg (normal_canon hf)
  have eq : (fun t => H t * S t) =ᶠ[𝓝 z] T :=
    he.mono fun t ht => by
      have hd : (S t).det ≠ 0 := (trivX_of_framed ht).det
      change T t * (S t)⁻¹ * S t = T t
      rw [Matrix.mul_assoc, mat_inv_mul hd, Matrix.mul_one]
  apply hn.congr
  filter_upwards [he, hg, cS.eventually (by decide), cH.eventually (by decide),
    eq.eventuallyEq_nhds] with t hf' hg' cS' cH' eq'
  symm
  calc
    _ = changeGauge (changeGauge (nominal g) S) H t :=
      changeGauge_congr (canon_eq_gauge hf') (EventuallyEq.refl _ _)
    _ = changeGauge (nominal g) (fun t => H t * S t) t :=
      changeGauge_comp (cS'.differentiableAt (by decide)) (cH'.differentiableAt (by decide))
        (trivX_of_framed hf').det hg'.det_ne
    _ = _ := changeGauge_congr rfl eq'

omit [GeometryAPI] in
lemma e_trivX (hc : DifferentiableAt ℝ T z) (hs : ∀ᶠ t in 𝓝 z, TrivX (g t) (T t))
    (i : Fin 4) :
    e (changeGauge (nominal g) T z) i = T z *ᵥ ofMiddle (Pi.single i 1) := by
  have h : (fun t => X) =ᶠ[𝓝 z] fun t => T t *ᵥ X :=
    hs.mono fun _ ht => ht.fix.symm
  rw [← D_X, D_congr rfl h, D_changeGauge hs.self_of_nhds.det hc (differentiableAt_const X),
    D_const, nominal_X]

end CoordinateGauge

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Phy
