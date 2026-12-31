module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Waves.Focus.API
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabPlayTailPolar
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves.Focus

/-!
# Polarization law at exit

`Follows.polar` applies the pointwise reduced-system polarization law
to our descriptions of the through-focus map by regular phase pieces.
The resulting real operator preserves the Lorenz condition, and there
scales the TT pairing by a positive factor. In particular we don't lose
a polarization by destructive interference at the vertex.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Generic SmoothBranching.Generic.Waves
  SmoothBranching.Generic.Waves.Focus

open Set Filter SmoothBranching.WJ SmoothBranching.Ultra
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

open Branching.EAlg SmoothBranching.EAlg EAlg.Reduced Matrix

local notation "G" => Ten ℝ

variable {D : Set (V 4)} {p : V 4 → Param} {u : V 4 → G}
  {l : V 4 → LC SymIx ℝ} {φ : V 4 → ℝ}

variable [PolarAPI]

/-- Along any path following a regular WKB phase, even short pieces. -/
lemma polarODE {I : Set ℝ} {x : ℝ → V 4} (ho : IsOpen D) (hp : ContinuousOn p D)
    (hu : ContDiffOn ℝ 2 u D) (hg : ∀ x ∈ D, Good (u x))
    (hl : ∀ x ∈ D, l x = form.lin (p x, j2 u x))
    (wa : ∀ r ∈ I, x r ∈ D ∧ ContDiffAt ℝ 2 φ (x r) ∧
      (∀ᶠ y in 𝓝 (x r), symb (l y).a (grad φ y) = 0) ∧ (l (x r)).tc (grad φ (x r)) ≠ 0)
    (path : ∀ r ∈ I, HasDerivWithinAt x ((l (x r)).vel (grad φ (x r))) I r)
    (hI : IsPreconnected I) :
    let Q y := proj2 (u y) (grad φ y)
    let S y := tt (u y)
    let v y := (l y).vel (grad φ y)
    PolarODE I (Q ∘ x) (S ∘ x) (fun r => fderiv ℝ Q (x r) (v (x r)))
      (fun r => fderiv ℝ S (x r) (v (x r)))
      (fun r => (l (x r)).phaseRate (jCov φ (x r)))
      (fun r => ttRate (p (x r), j2 u (x r)) (jCov φ (x r))) := by
  intro Q S v
  have cd {r} (hr : r ∈ I) := hu.contDiffAt (ho.mem_nhds (wa _ hr).1)
  have ne {r} (hr : r ∈ I) : grad φ (x r) ≠ 0 := fun h =>
    (wa _ hr).2.2.2 (by simp [h, LC.tc, LC.vec])
  have g {r} (hr : r ∈ I) := hg _ (wa _ hr).1
  have cg {r} (hr : r ∈ I) : ContDiffAt ℝ 1 (grad φ) (x r) :=
    (j1_cd (wa _ hr).2.1 (by decide)).snd
  have q {r} (hr : r ∈ I) : ContDiffAt ℝ 1 Q (x r) :=
    proj2_cd ((cd hr).of_le (by decide)) (cg hr) (g hr) (ne hr)
  have eik {r} (hr : r ∈ I) : ∀ᶠ y in 𝓝 (x r), bil (psym (u y)) (grad φ y) (grad φ y) = 0 := by
    filter_upwards [(wa _ hr).2.2.1, ho.mem_nhds (wa _ hr).1] with y h hy
    have eq (m : Mat 4 4) (k : V 4) : symb m k = bil m k k := by
      simp only [symb, boxJet, bil, mulVec, dotProduct, Finset.mul_sum, smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_left_comm ..
    rw [hl _ hy, eq] at h
    exact h
  let z y := (p y, j2 u y)
  have cz {r} (hr : r ∈ I) : ContinuousAt z (x r) :=
    (hp.continuousAt (ho.mem_nhds (wa _ hr).1)).prodMk
      (j2_cd (cd hr) (m := 0) (by decide)).continuousAt
  have cl {r} (hr : r ∈ I) : ContinuousAt l (x r) :=
    ((Form.smoothAt.lin (z := z (x r)) (form_smoothAt (g hr))).continuousAt.comp (cz hr)).congr
      (by filter_upwards [ho.mem_nhds (wa _ hr).1] with y hy using (hl y hy).symm)
  have cj {r} (hr : r ∈ I) : ContinuousAt (jCov φ) (x r) :=
    (cg hr).continuousAt.prodMk (j2_cd (wa _ hr).2.1 (m := 0) (by decide)).snd.continuousAt
  have cx {r} (hr : r ∈ I) := (path r hr).continuousWithinAt
  refine ⟨hI, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩
  · exact (LC.phaseRate_cd (n := 0) (z := (l (x r), jCov φ (x r)))
       (wa _ hr).2.2.2).continuousAt.comp_continuousWithinAt
      (f := fun r => (l (x r), jCov φ (x r))) (x := r)
      (((cl hr).prodMk (cj hr)).comp_continuousWithinAt (cx hr))
  · exact (ttRate_cd (z := z (x r)) (ξ := jCov φ (x r))
      (g hr) (ne hr) (eik hr).self_of_nhds).continuousAt.comp_continuousWithinAt
      (f := fun r => (z (x r), jCov φ (x r))) (x := r)
      (((cz hr).prodMk (cj hr)).comp_continuousWithinAt (cx hr))
  · exact ((q hr).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivWithinAt r (path _ hr)
  · exact ((tt_cd (cd hr) (g hr)).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivWithinAt r (path _ hr)
  · have cv : ContinuousAt v (x r) :=
      (LC.vel_cd (n := 0) (z := (l (x r), grad φ (x r)))
        (wa _ hr).2.2.2).continuousAt.comp (f := fun y => (l y, grad φ y))
        ((cl hr).prodMk (cg hr).continuousAt)
    exact (((q hr).continuousAt_fderiv (by decide)).clm_apply cv).comp_continuousWithinAt (cx hr)
  · dsimp only [v]
    rw [hl _ (wa _ hr).1]
    exact polar (p (x r)) (cd hr) (wa _ hr).2.1 (g hr) (ne hr) (eik hr)

theorem Follows.polar {x k y i M} (h : Follows D l x k y i M)
    (ho : IsOpen D) (hp : ContinuousOn p D) (hu : ContDiffOn ℝ 2 u D)
    (hg : ∀ x ∈ D, Good (u x)) (hl : ∀ x ∈ D, l x = form.lin (p x, j2 u x)) :
    (∀ a, proj2 (u x) k *ᵥ a = 0 → proj2 (u y) i *ᵥ (M *ᵥ a) = 0) ∧
      ∃ d > (0 : ℝ), ∀ a b, proj2 (u x) k *ᵥ a = 0 → proj2 (u x) k *ᵥ b = 0 →
        bil (tt (u y)) (M *ᵥ a) (M *ᵥ b) = d * bil (tt (u x)) a b := by
  induction h with
  | trans _ _ ih jh =>
    obtain ⟨ha, d, hd, hh⟩ := ih
    obtain ⟨hb, e, he, hj⟩ := jh
    simp only [← mulVec_mulVec]
    refine ⟨fun a h => hb _ (ha _ h), e*d, mul_pos he hd, fun a b h j => ?_⟩
    rw [hj _ _ (ha _ h) (ha _ j), hh _ _ h j, mul_assoc]
  | along s t x φ M wa path start transport =>
    have H := polarODE ho hp hu hg hl wa (fun _ hr => (path _ hr).hasDerivWithinAt)
      isPreconnected_uIcc
    have deriv (a : G) (r : ℝ) (hr : r ∈ uIcc s t) :
        HasDerivWithinAt (fun r => M r *ᵥ a)
          ((l (x r)).phaseRate (jCov φ (x r)) *ᵥ (M r *ᵥ a)) (uIcc s t) r := by
      rw [mulVec_mulVec]
      let L : Mat 10 10 →L[ℝ] G := LinearMap.toContinuousLinearMap
        { toFun := fun A => A *ᵥ a
          map_add' := fun _ _ => add_mulVec ..
          map_smul' := fun _ _ => smul_mulVec .. }
      exact L.hasFDerivAt.comp_hasDerivWithinAt r (transport _ hr)
    constructor
    · intro a ha
      exact H.lor (deriv a) left_mem_uIcc right_mem_uIcc (by rw [start, one_mulVec]; exact ha)
    refine ⟨_, Real.exp_pos (∫ r in s..t, ttRate (p (x r), j2 u (x r)) (jCov φ (x r))),
      fun a b ha hb => ?_⟩
    have e := H.intensity (deriv a) (deriv b) left_mem_uIcc right_mem_uIcc
    rw [start, one_mulVec, one_mulVec] at e
    exact e ha hb

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves.Focus
