module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sky.Photon.Whirls
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeSpeed

/-!
# Real phase dynamics in the compact iteration

For ADS `roptic`. The phase space has coordinates point `x` (including
time) and spatial covector `p`. Future root `H`; spacetime covector
`(-H,p)`.

* `root_cd`, `root_pull`
* `pair_flow`: Hamiltonian identity for coordinate-time dynamics
* `axle`: conservation under axial symmetry
* `flow_stable`: first order estimate for the flow field as a function
  of the metric jet
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Rain

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open Sky.Photon OpticK _root_.Set _root_.Filter
open scoped FastInstances FastInstances.Normed
open scoped _root_.Matrix _root_.ContDiff Topology Matrix.Norms.Elementwise FastInstances.Elementwise

/-! ## Future root -/

/-- Relation to the speed functions. (The transpose is so the formula
works off the symmetric locus as well.) -/
theorem root_speed (g : Mat 4 4) (p : V 3) :
    rootR g p = maxSpeed gᵀ (Pi.single 0 1) (tx 0 p) := by
  rw [maxSpeed, minSpeed, ← Matrix.transpose_nonsing_inv]
  rw [bil_neg_left, neg_sq, bil_neg_neg, bil_transpose, bil_transpose,
    bil_transpose, bil_single_left, bil_single]
  rw [← neg_div, neg_add, neg_neg]
  rfl

theorem root_speed_symm {g : Mat 4 4} (h : g.IsSymm) (p : V 3) :
    rootR g p = maxSpeed g (Pi.single 0 1) (tx 0 p) := by
  rw [root_speed, h.eq]

theorem root_cd {g : Mat 4 4} {p : V 3} (hg : Sliced g) (hp : p ≠ 0) :
    ContDiffAt ℝ ∞ (fun z => rootR z.1 z.2) (g,p) := by
  simp only [root_speed, maxSpeed]
  refine (contDiffAt_fst.matrix_transpose.minSpeed contDiffAt_const
    (contDiffAt_const.tx contDiffAt_snd).neg ?_).neg
  rw [hg.isSymm.eq]
  exact hg.speedData (by simpa [sp_neg] using hp)

/-- Assuming sliced, the spacetime covector with spatial part `p`
is future null iff its time part is minus the root. -/
theorem root_iff {g : Mat 4 4} (hg : Sliced g) (p : V 3) (r : ℝ) :
    rootR g p = r ↔ bil g⁻¹ (tx (-r) p) (tx (-r) p) = 0 ∧
      0 ≤ (g⁻¹ *ᵥ tx (-r) p) 0 := by
  have h := hg.minSpeed_zero_iff (p := -tx (-r) p)
  rw [bil_neg_neg, Matrix.mulVec_neg, Pi.neg_apply, neg_nonpos,
    ← tx_neg, neg_neg, hg.minSpeed_tx] at h
  rw [← h, root_speed_symm hg.isSymm, maxSpeed, ← tx_neg,
    neg_zero, neg_eq_iff_add_eq_zero, add_comm]

/-- Pulling the root across a linear map whose time row is a positive
multiple of the time row of the identity. Here a null covector at
the target pulls back to a covector with given time and space entries. -/
theorem root_pull {g : Mat 4 4} {A : Mat 4 4} {a : ℝ} {p q : V 3} {r : ℝ}
    (hg : Sliced g) (hA : A.det ≠ 0)
    (ha : 0 < a) (ht : ∀ v, (A *ᵥ v) 0 = a * v 0)
    (hm : Aᵀ *ᵥ tx (-rootR g p) p = tx (-r) q) :
    rootR (pull g A) q = r := by
  have hs := hg.pull_of_zero hA (fun v h => by rw [ht, h, mul_zero])
  rw [root_iff hs, ← hm, bil_inv_pull _ hA, ← mul_nonneg_iff_of_pos_left ha,
    ← ht, raise_pull _ hA]
  exact (root_iff hg p _).mp rfl

/-! ## Flow depends smoothly on first metric jet -/

abbrev MatrixJet := Mat 4 4 × (V 4 →L[ℝ] Mat 4 4)

def jet (g : Field4) (x : V 4) : MatrixJet :=
  (g x, fderiv ℝ g x)

def advanceLin (w : Pt →L[ℝ] ℝ) : Pt :=
  (tx 1 (fun i => w (0, Pi.single i 1)),
   fun i => -w (Pi.single i.succ 1, 0))

def slope (F : Mat 4 4 → V 3 → ℝ) (j : MatrixJet) (p : V 3) : Pt →L[ℝ] ℝ :=
  (fderiv ℝ (fun z => F z.1 z.2) (j.1,p)).comp (j.2.prodMap (.id ..))

private theorem hasSlope {F : Mat 4 4 → V 3 → ℝ}
    {g : Field4} {z : Pt} (hg : DifferentiableAt ℝ g z.1)
    (hf : DifferentiableAt ℝ (fun z => F z.1 z.2) (g z.1,z.2)) :
    HasFDerivAt (fun z : Pt => F (g z.1) z.2) (slope F (jet g z.1) z.2) z := by
  have d := hg.hasFDerivAt.prodMap z (hasFDerivAt_id _)
  exact HasFDerivAt.comp (f := Prod.map g id) z hf.hasFDerivAt d

theorem H_deriv {g : Field4} {z : Pt} (hg : DifferentiableAt ℝ g z.1)
    (hs : Sliced (g z.1)) (hp : z.2 ≠ 0) :
    HasFDerivAt (H g) (slope rootR (jet g z.1) z.2) z :=
  hasSlope hg ((root_cd hs hp).differentiableAt (by simp))

private theorem slope_eval_cd {F : Mat 4 4 → V 3 → ℝ}
    {z : MatrixJet × V 3}
    (hf : ContDiffAt ℝ ∞ (fun z => F z.1 z.2) (z.1.1,z.2)) (v : Pt) :
    ContDiffAt ℝ ∞ (fun z => slope F z.1 z.2 v) z := by
  change ContDiffAt ℝ ∞ (fun z : MatrixJet × V 3 =>
    fderiv ℝ (fun z => F z.1 z.2) (z.1.1, z.2) (z.1.2 v.1, v.2)) z
  exact ((hf.fderiv_right (by simp)).comp z (contDiffAt_fst.fst.prodMk contDiffAt_snd)).clm_apply
    ((contDiffAt_fst.snd.clm_apply contDiffAt_const).prodMk contDiffAt_const)

def jump (z : MatrixJet × V 3) : Pt := advanceLin (slope rootR z.1 z.2)

private theorem flow_jump_aux {g : Field4} {z : Pt} (hg : DifferentiableAt ℝ g z.1)
    (hd : DifferentiableAt ℝ (fun z => rootR z.1 z.2) (g z.1,z.2)) :
    flow g z = jump (jet g z.1, z.2) := by
  have hd' : HasFDerivAt (H g) (slope rootR (jet g z.1) z.2) z := hasSlope hg hd
  rw [flow, hd'.fderiv]
  rfl

theorem flow_jump {g : Field4} {z : Pt} (hg : DifferentiableAt ℝ g z.1)
    (hs : Sliced (g z.1)) (hp : z.2 ≠ 0) :
    flow g z = jump (jet g z.1, z.2) :=
  flow_jump_aux hg ((root_cd hs hp).differentiableAt (by simp))

theorem jump_cd {z : MatrixJet × V 3} (hs : Sliced z.1.1) (hp : z.2 ≠ 0) :
    ContDiffAt ℝ ∞ jump z := by
  have he := slope_eval_cd (z := z) (root_cd hs hp)
  unfold jump advanceLin
  exact (contDiffAt_const.tx (contDiffAt_pi.mpr fun _ => he _)).prodMk
    (contDiffAt_pi.mpr fun _ => (he _).neg)

/-! ## Symplectic formula -/

def pair (v w : Pt) : ℝ :=
  sp v.1 ⬝ᵥ w.2 - v.2 ⬝ᵥ sp w.1

theorem pair_skew (v w : Pt) : pair v w = -pair w v := by
  rw [pair, pair, neg_sub, dotProduct_comm (sp _), dotProduct_comm v.2 (sp _)]

theorem pair_advance (a : Pt →L[ℝ] ℝ) {w : Pt} (hw : w.1 0 = 0) :
    pair (advanceLin a) w = a w := by
  have he :
      w = (∑ i, w.2 i • ((0, Pi.single i 1) : Pt)) +
        (∑ i : Fin 3, w.1 i.succ • ((Pi.single i.succ 1, 0) : Pt)) := by
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, smul_zero, Finset.sum_const_zero,
        zero_add]
      funext j
      cases j using Fin.cases with
      | zero => simp [hw]
      | succ j => simp [Pi.single_apply]
    · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, smul_zero, Finset.sum_const_zero,
        add_zero]
      funext j
      simp [Pi.single_apply]
  conv_rhs => rw [he, map_add, map_sum, map_sum]; simp only [map_smul]
  simp [pair, advanceLin, dotProduct, mul_comm, sp]

theorem pair_flow (g : Field4) (z : Pt) {w : Pt} (hw : w.1 0 = 0) :
    pair (flow g z) w = fderiv ℝ (H g) z w := pair_advance _ hw

/-! ## Phase rotation, axial momentum -/

def rot (θ : ℝ) (z : Pt) : Pt :=
  (Ax.rot θ z.1, sp (Ax.rot θ (tx 0 z.2)))

def spin (z : Pt) : Pt :=
  (Ax.axis z.1, sp (Ax.axis (tx 0 z.2)))

theorem rot_zero (z : Pt) : rot 0 z = z := by simp [rot]

theorem rot_deriv_zero (z : Pt) :
    HasDerivAt (fun θ => rot θ z) (spin z) 0 := by
  refine HasDerivAt.prodMk ?_ ?_
  · simpa only [Ax.rot_zero] using Ax.rot_deriv 0 z.1
  · simpa only [Function.comp_def, spCLM_apply, Ax.rot_zero] using
      (spCLM 3).hasFDerivAt.comp_hasDerivAt 0 (Ax.rot_deriv 0 (tx 0 z.2))

theorem pPhi_cd : ContDiff ℝ ∞ pPhi :=
  (((contDiff_pi.mp contDiff_fst) _).mul (contDiff_pi.mp contDiff_snd _)).sub
    (((contDiff_pi.mp contDiff_fst) _).mul (contDiff_pi.mp contDiff_snd _))

theorem pPhi_diff (z : Pt) : DifferentiableAt ℝ pPhi z :=
  pPhi_cd.differentiable (by simp) z

theorem dpPhi (z w : Pt) : fderiv ℝ pPhi z w = pair (spin z) w := by
  let f (t : ℝ) := z + t • w
  have hd : HasDerivAt f w (0 : ℝ) := by
    simpa [f] using ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add z
  have hx := hasDerivAt_pi.mp hd.fst
  have hp := hasDerivAt_pi.mp hd.snd
  have he := ((pPhi_diff (f 0)).hasFDerivAt.comp_hasDerivAt 0 hd).unique
    (((hx 1).mul (hp 1)).sub ((hx 2).mul (hp 0)))
  rw [show f 0 = z by simp [f]] at he
  rw [he]
  simp [pair, dotProduct, Fin.sum_univ_three, spin, Ax.axis, sp]
  ring!

theorem pPhi_euler (z : Pt) :
    fderiv ℝ pPhi z (0,z.2) = pPhi z := by
  simp [dpPhi, pPhi, pair, spin, sp, Ax.axis, dotProduct, Fin.sum_univ_three]
  ring

theorem pPhi_flow (g : Field4) (z : Pt) :
    fderiv ℝ pPhi z (flow g z) = -fderiv ℝ (H g) z (spin z) := by
  rw [dpPhi, pair_skew, pair_flow _ _ (show (spin z).1 0 = 0 from rfl)]

theorem H_rot {g : Field4} {z : Pt}
    (hs : Sliced (g z.1)) (ht : Ax.ToricAt g z.1) (θ : ℝ) :
    H g (rot θ z) = H g z := by
  let A := (Ax.rotM θ)ᵀ
  have eq : g (Ax.rot θ z.1) = pull (g z.1) A := by
    rw [ht.axial, pull, show Aᵀ = Ax.rotM θ from Matrix.transpose_transpose _]
  have hd : A.det ≠ 0 := by
    simp only [A, Matrix.det_transpose, Ax.det_rotM]
    exact one_ne_zero
  unfold H rot
  rw [eq]
  refine root_pull (p := z.2) hs hd zero_lt_one ?_ ?_
  · intro v
    rw [show A = _ from Ax.transpose_rotM θ, Ax.rotM_mulVec, one_mul]; rfl
  · rw [show Aᵀ = _ from Matrix.transpose_transpose _, Ax.rotM_mulVec]
    exact ext4 rfl rfl rfl rfl

/-- In an axisymmetric metric, the axial momentum is conserved. -/
theorem axle {g : Field4} {z : Pt}
    (hs : Sliced (g z.1)) (hd : DifferentiableAt ℝ g z.1)
    (ht : Ax.ToricAt g z.1) (hp : z.2 ≠ 0) :
    fderiv ℝ pPhi z (flow g z) = 0 := by
  have hh : HasFDerivAt (H g) (fderiv ℝ (H g) z) (rot 0 z) := by
    rw [rot_zero]
    exact (H_deriv hd hs hp).differentiableAt.hasFDerivAt
  have he : H g ∘ (fun t => rot t z) = fun _ => H g z := funext (H_rot hs ht)
  have hv := hh.comp_hasDerivAt (f := fun t => rot t z) 0 (rot_deriv_zero z)
  rw [he] at hv
  rw [pPhi_flow, hv.unique (hasDerivAt_const _ _), neg_zero]

/-! ## Stability on compact jet sets -/

theorem dist_jet {x : V 4} {g h : Field4}
    (hg : DifferentiableAt ℝ g x) (hh : DifferentiableAt ℝ h x) :
    dist (jet g x) (jet h x) ≤ jnorm 1 (g-h) x := by
  rw [jet, jet, Prod.dist_eq, dist_eq_norm, dist_eq_norm, ← fderiv_sub hg hh]
  apply max_le (norm_le_jnorm 1 (g-h) x)
  rw [← norm_iteratedFDeriv_one]
  exact jnorm_le_iff.mp le_rfl 1 le_rfl

/-- Uniform variation estimate on unit momenta around a compact set
of admissible metric jets. -/
theorem flow_stable {s : Set MatrixJet} (hc : IsCompact s)
    (hs : ∀ j ∈ s, Sliced j.1) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ (g h : Field4) (z : Pt), rad z.2 = 1 →
        DifferentiableAt ℝ g z.1 → DifferentiableAt ℝ h z.1 →
        jet g z.1 ∈ s → dist (jet g z.1) (jet h z.1) ≤ δ →
          ‖flow g z - flow h z‖ ≤ C * dist (jet g z.1) (jet h z.1) := by
  let k := s ×ˢ {p : V 3 | rad p = 1}
  have hk : IsCompact k := hc.prod (isCompact_rad_eq _)
  let u := {z | ContDiffAt ℝ 1 jump z ∧
    DifferentiableAt ℝ (fun y => rootR y.1 y.2) (z.1.1,z.2)}
  have hin : k ⊆ interior u := by
    rintro z ⟨hj,hp⟩
    have hne := rad_pos_iff.mp (lt_of_lt_of_eq zero_lt_one hp.symm)
    have hr := (root_cd (hs _ hj) hne).of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)
    have hb := (jump_cd (z := z) (hs _ hj) hne).of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hb.eventually (by simp),
      (continuous_fst.fst.prodMk continuous_snd).continuousAt.eventually
        (hr.eventually (by simp))]
      with _ hj hr using ⟨hj, hr.differentiableAt one_ne_zero⟩
  obtain ⟨δ,hδ,hδ'⟩ := hk.exists_cthickening_subset_open isOpen_interior hin
  have hl : LocallyLipschitzOn (Metric.cthickening δ k) jump := by
    intro x hx
    obtain ⟨C,v,hv,h⟩ := (interior_subset (hδ' hx)).1.exists_lipschitzOnWith
    exact ⟨C,v,mem_nhdsWithin_of_mem_nhds hv,h⟩
  obtain ⟨C,hC⟩ := hl.exists_lipschitzOnWith_of_compact hk.cthickening
  refine ⟨δ,hδ,C,C.coe_nonneg,?_⟩
  intro g h z hp hg hh hs hd
  have hx : (jet g z.1,z.2) ∈ k := ⟨hs,hp⟩
  have he : dist (jet g z.1,z.2) (jet h z.1,z.2) =
      dist (jet g z.1) (jet h z.1) := by simp [Prod.dist_eq]
  have hy := Metric.mem_cthickening_of_dist_le (jet h z.1,z.2) _ δ _ hx
    (by rw [dist_comm, he]; exact hd)
  have hx' := Metric.mem_cthickening_of_dist_le (jet g z.1,z.2) _ δ _ hx
    (by rw [dist_self]; exact hδ.le)
  rw [flow_jump_aux hg (interior_subset (hδ' hx')).2,
    flow_jump_aux hh (interior_subset (hδ' hy)).2, ← dist_eq_norm, ← he]
  exact hC.dist_le_mul _ hx' _ hy

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Rain
