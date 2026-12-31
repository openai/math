module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Cut.Box.Box
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Geometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TacticTangent
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# Hamiltonian and transverse momenta

Here we work anywhere in the open domain of the double-null metric.

Our Hamiltonian is C¹; furthermore the tangential part of its force
(the last three components of minus its position gradient) is C¹.
This is enough to solve the transverse null equations in reduced
phase space, eliminating the zeroth component by the null condition.

This module prepares the Hamiltonian, including that reduction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Cut.Box.Light

set_option autoImplicit false

noncomputable section

open scoped Extensions.Matrix
open Set Filter Topology
open scoped Matrix Matrix.Norms.Elementwise unitInterval
sb_fix_matrix
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

@[expose] public section
open SmoothBranching SmoothBranching.Extensions

variable (B : Box)

/-- Velocity corresponding to a covector. -/
def sharp (x π : V 4) : V 4 := (B.g.mat x)⁻¹ *ᵥ π

/-- Geodesic Hamiltonian. -/
def H (x π : V 4) : ℝ := π ⬝ᵥ sharp B x π / 2

def force (x v : V 4) : V 4 := fun i => bil (pd i B.g.mat x) v v / 2

lemma force_smul (x v : V 4) (k : ℝ) :
    force B x (k • v) = k^2 • force B x v := by
  funext i
  simp only [force, bil_smul_smul, Pi.smul_apply, smul_eq_mul, mul_div_assoc]

lemma dot_force (x v δ : V 4) :
    δ ⬝ᵥ force B x v = bil (fderiv ℝ B.g.mat x δ) v v / 2 := by
  rw [fderiv_apply_eq_sum_pd, sum_bil, Finset.sum_div]
  simp only [dotProduct, force, smul_bil, mul_div_assoc]

variable {B} {x : V 4}

lemma reg (h : x ∈ B.domain) : B.RegularAt x := interior_subset h

lemma near (h : x ∈ B.domain) : ∀ᶠ z in 𝓝 x, z ∈ B.domain :=
  isOpen_interior.mem_nhds h

lemma sharp_lower (h : x ∈ B.domain) (v : V 4) :
    sharp B x (B.g.mat x *ᵥ v) = v :=
  inv_mulVec_mulVec₀ (reg h).dn.det_ne v

lemma lower_sharp (h : x ∈ B.domain) (π : V 4) :
    B.g.mat x *ᵥ sharp B x π = π :=
  mulVec_inv_mulVec₀ (reg h).dn.det_ne π

lemma bil_sharp (h : x ∈ B.domain) (π w : V 4) :
    bil (B.g.mat x) (sharp B x π) w = π ⬝ᵥ w :=
  (reg h).dn.bil_raise_left ..

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {z d : E} {q p : E → V 4} {a b : V 4}

lemma tangent_eq {f g : E → F} {u v : F} (hf : HasTan z d f u) (hg : HasTan z d g v)
    (h : f =ᶠ[𝓝 z] g) : u = v := by
  rw [← hf.eq, ← hg.eq, h.fderiv_eq]

lemma cd_sharp (hq : ContDiffAt ℝ 1 q z) (hp : ContDiffAt ℝ 1 p z) (h : q z ∈ B.domain) :
    ContDiffAt ℝ 1 (fun y => sharp B (q y) (p y)) z :=
  (((reg h).c1.matrix_inv (reg h).dn.det_ne).comp z hq).matrix_mulVec hp

lemma cd_H (hq : ContDiffAt ℝ 1 q z) (hp : ContDiffAt ℝ 1 p z) (h : q z ∈ B.domain) :
    ContDiffAt ℝ 1 (fun y => H B (q y) (p y)) z :=
  (hp.dotProduct (cd_sharp hq hp h)).div_const _

lemma cd_force (hq : ContDiffAt ℝ 1 q z) (hp : ContDiffAt ℝ 1 p z) (h : q z ∈ B.domain) :
    ContDiffAt ℝ 1 (fun y => sp (force B (q y) (p y))) z :=
  contDiffAt_pi.mpr fun i =>
    (hp.dotProduct ((((reg h).mixed i).comp z hq).matrix_mulVec hp)).div_const _

/-- Differential of the Hamiltonian. We differentiate the defining
relations `H = p·v/2` and `p = m v`. -/
lemma tangent_H (hq : HasTan z d q a) (hp : HasTan z d p b) (h : q z ∈ B.domain) :
    HasTan z d (fun y => H B (q y) (p y))
      (b ⬝ᵥ sharp B (q z) (p z) - a ⬝ᵥ force B (q z) (sharp B (q z) (p z))) := by
  let v y := sharp B (q y) (p y)
  let w := fderiv ℝ v z d
  have hd := (cd_sharp (z := (q z, p z)) contDiffAt_fst contDiffAt_snd h).differentiableAt one_ne_zero
  have hv : HasTan z d v w := HasTan.of_diff (hd.comp (f := fun y => (q y, p y)) z
    (hq.diff.prodMk hp.diff))
  have hm := hq.comp (HasTan.of_diff ((reg h).c1.differentiableAt one_ne_zero))
  have hb := tangent_eq (hm.mulVec hv) hp
    ((hq.diff.continuousAt.eventually (near h)).mono (fun _ hh => lower_sharp hh _))
  rw [dot_force, show (b ⬝ᵥ v z) - _ = (b ⬝ᵥ v z + p z ⬝ᵥ w) / 2 from ?_]
  · exact (hp.dot hv).div_const _
  · rw [dotProduct_comm b, ← hb, dotProduct_add, ← bil_sharp h (p z)]
    exact (show ∀ X Y : ℝ, X + Y - X / 2 = (X + Y + Y) / 2 by intros; ring) _ _

end

/-! ## IFT helper -/

section
variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

lemma invertible {L : F →L[ℝ] G} (hd : Module.finrank ℝ F = Module.finrank ℝ G)
    (h : ∀ y, L y = 0 → y = 0) :
    L.IsInvertible := by
  have hi := (injective_iff_map_eq_zero L.toLinearMap).mpr h
  exact ⟨(LinearEquiv.ofBijective L.toLinearMap ⟨hi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi⟩).toContinuousLinearEquiv, rfl⟩

lemma solve {f : E × F → G} {u : E × F} (hf : ContDiffAt ℝ 1 f u)
    (hd : Module.finrank ℝ F = Module.finrank ℝ G)
    (h : ∀ y, fderiv ℝ f u (0, y) = 0 → y = 0) :
    ∃ g, ContDiffAt ℝ 1 g u.1 ∧ g u.1 = u.2 ∧
      (∀ᶠ x in 𝓝 u.1, f (x, g x) = f u) ∧
      ∀ᶠ x in 𝓝 u, f x = f u ↔ g x.1 = x.2 := by
  have hi : (fderiv ℝ f u ∘L .inr ..).IsInvertible := invertible hd h
  exact ⟨_, hf.contDiffAt_implicitFunction one_ne_zero hi, hf.implicitFunction_apply_self _ _,
    hf.eventually_apply_implicitFunction _ _, hf.eventually_apply_eq_iff_implicitFunction _ _⟩

end

/-! ## Reduction -/

/-- Root at fixed position `x` and tangential momentum `p`. We use
the branch for which the depth `x 0` increases. -/
structure Root (B : Box) (x : V 4) (p : V 3) (r : ℝ) : Prop where
  half : H B x (tx r p) = 0
  positive : 0 < sharp B x (tx r p) 0

lemma dot_tx (t : ℝ) (p : V 3) (v : V 4) :
    tx t p ⬝ᵥ v = t * v 0 + p ⬝ᵥ sp v := by
  rw [dotProduct, Fin.sum_univ_succ]
  simp only [tx_zero, tx_succ]; rfl

private lemma sub (h : x ∈ B.domain) (p : V 3) (r s : ℝ) :
    H B x (tx r p) - H B x (tx s p) =
      (r-s) * ((sharp B x (tx r p) 0 + sharp B x (tx s p) 0)/2) := by
  unfold H
  let a := tx r p
  let b := tx s p
  let v := sharp B x a
  let w := sharp B x b
  have hj : b ⬝ᵥ v = a ⬝ᵥ w := (reg h).dn.inv.bil_comm b a
  rw [← mul_div_assoc, ← sub_div]
  apply congrArg (· / 2)
  calc
    a ⬝ᵥ v - b ⬝ᵥ w = (a-b) ⬝ᵥ (v+w) := by
      rw [sub_dotProduct, dotProduct_add, dotProduct_add, hj]
      abel
    _ = _ := by
      rw [show a-b = tx (r-s) 0 by rw [← tx_sub, sub_self], dot_tx, zero_dotProduct, add_zero]
      rfl

structure Allowed (B : Box) (x : V 4) (p : V 3) : Prop where
  dom : x ∈ B.domain
  root : ∃ r, Root B x p r

/-- Restoring the full momentum. -/
def lift (B : Box) (x : V 4) (p : V 3) : V 4 :=
  tx (Classical.epsilon (Root B x p)) p

variable {p : V 3} {r s : ℝ}

lemma Root.unique (hr : Root B x p r) (h : x ∈ B.domain) (hs : Root B x p s) : r = s := by
  have e := sub h p r s
  rw [hr.half, hs.half, sub_self] at e
  exact sub_eq_zero.mp (eq_zero_of_ne_zero_of_mul_right_eq_zero
    (half_pos (add_pos hr.positive hs.positive)).ne' e.symm)

lemma allowed_of_const (h : x ∈ B.domain) {c : ℝ} (hc : 0 < c)
    (hd : ∀ r, sharp B x (tx r p) 0 = c) :
    Allowed B x p := by
  let r := -(H B x (tx 0 p)) / c
  refine ⟨h, r, ?_, (hd r).symm ▸ hc⟩
  have e := sub h p r 0
  rw [hd, hd, add_self_div_two, sub_zero, div_mul_cancel₀ _ hc.ne', sub_eq_iff_eq_add,
    neg_add_cancel] at e
  exact e

lemma lift_sp (B : Box) (x : V 4) (p : V 3) : sp (lift B x p) = p := sp_tx ..

namespace Allowed

lemma half (a : Allowed B x p) : H B x (lift B x p) = 0 :=
  (Classical.epsilon_spec a.root).half

lemma positive (a : Allowed B x p) : 0 < sharp B x (lift B x p) 0 :=
  (Classical.epsilon_spec a.root).positive

lemma lift_eq (a : Allowed B x p) (hr : Root B x p r) : lift B x p = tx r p :=
  congrArg (tx · p) ((Classical.epsilon_spec a.root).unique a.dom hr)

private lemma localRoot (a : Allowed B x p) :
    (∀ᶠ z in 𝓝 (x, p), Allowed B z.1 z.2) ∧
      ContDiffAt ℝ 1 (Function.uncurry (lift B)) (x, p) := by
  obtain ⟨r, hr⟩ := a.root
  let u := ((x, p), r)
  let f : ((V 4 × V 3) × ℝ) → ℝ := fun z => H B z.1.1 (tx z.2 z.1.2)
  have hf : ContDiffAt ℝ 1 f u :=
    cd_H contDiffAt_fst.fst (contDiffAt_snd.tx contDiffAt_fst.snd) a.dom
  have hd (y) (hy : fderiv ℝ f u (0, y) = 0) : y = 0 := by
    have i := HasTan.id u (0, y)
    unfold f at hy
    rw [(tangent_H i.fst.fst (i.snd.tx i.fst.snd) a.dom).eq] at hy
    simp only [Prod.fst_zero, Prod.snd_zero, dot_tx, zero_dotProduct, add_zero, sub_zero] at hy
    exact (mul_eq_zero.mp hy).resolve_right hr.positive.ne'
  obtain ⟨g, cd, hg, eq, -⟩ := solve hf rfl hd
  have cs : ContinuousAt (fun z => sharp B z.1 (tx (g z) z.2) 0) (x, p) :=
    (continuous_apply _).continuousAt.comp
      (cd_sharp contDiffAt_fst (cd.tx contDiffAt_snd) a.dom).continuousAt
  have pos : 0 < sharp B x (tx (g (x, p)) p) 0 := by rw [hg]; exact hr.positive
  have both : ∀ᶠ z in 𝓝 (x, p), Allowed B z.1 z.2 ∧ Root B z.1 z.2 (g z) := by
    filter_upwards [continuousAt_fst.eventually (near a.dom), eq,
      cs.eventually (eventually_gt_nhds pos)] with z hz he hp
    have hr' : Root B z.1 z.2 (g z) := ⟨he.trans hr.half, hp⟩
    exact ⟨⟨hz, _, hr'⟩, hr'⟩
  exact ⟨both.mono fun _ h => h.1,
    (cd.tx contDiffAt_snd).congr_of_eventuallyEq (both.mono fun _ h => h.1.lift_eq h.2)⟩

lemma eventually (a : Allowed B x p) :
    ∀ᶠ z in 𝓝 (x, p), Allowed B z.1 z.2 :=
  a.localRoot.1

lemma cd_lift (a : Allowed B x p) :
    ContDiffAt ℝ 1 (Function.uncurry (lift B)) (x, p) :=
  a.localRoot.2

end Allowed

lemma reduce (h : x ∈ B.domain) {π : V 4} (hn : H B x π = 0)
    (hv : 0 < sharp B x π 0) :
    Allowed B x (sp π) ∧ lift B x (sp π) = π := by
  have hr : Root B x (sp π) (π 0) := ⟨by rwa [tx_sp], by rwa [tx_sp]⟩
  have a : Allowed B x (sp π) := ⟨h, _, hr⟩
  exact ⟨a, (a.lift_eq hr).trans (tx_sp π)⟩

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Cut.Box.Light
