module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManProd

/-!
# Velocity

Curve derivatives, chain rules, testing in charts, existence.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped ContDiff

open scoped Matrix
attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

variable {m n : ℕ} {M : Mfd m} {N : Mfd n} {k : ℕ∞ω}
  {f f' : ℝ → M} {g : ℝ → N} {s t : Set ℝ} {x : ℝ} {v w : V m}

lemma uniqueJacWithinAt_line_iff :
    UniqueJacWithinAt line s x ↔ UniqueDiffWithinAt ℝ s x := uniqueJacWithinAt_iff _

lemma HasVelWithinAt.hasJacWithinAt (h : HasVelWithinAt M f v s x) :
    HasJacWithinAt line M f (Matrix.replicateCol _ v) s x := h

lemma HasVelAt.hasJacAt (h : HasVelAt M f v x) :
    HasJacAt line M f (Matrix.replicateCol _ v) x := h

lemma HasVelWithinAt.continuousWithinAt (h : HasVelWithinAt M f v s x) :
    ContinuousWithinAt f s x := h.hasJacWithinAt.continuousWithinAt

lemma HasVelAt.continuousAt (h : HasVelAt M f v x) :
    ContinuousAt f x := h.hasJacAt.continuousAt

lemma HasVelWithinAt.mono_of_mem_nhdsWithin (h : HasVelWithinAt M f v s x)
    (hs : s ∈ 𝓝[t] x) : HasVelWithinAt M f v t x :=
  h.hasJacWithinAt.mono_of_mem_nhdsWithin hs

lemma HasVelWithinAt.mono (h : HasVelWithinAt M f v s x)
    (ht : t ⊆ s) : HasVelWithinAt M f v t x :=
  h.hasJacWithinAt.mono ht

lemma HasVelWithinAt.hasVelAt (h : HasVelWithinAt M f v s x)
    (hs : s ∈ 𝓝 x) : HasVelAt M f v x :=
  h.hasJacWithinAt.hasJacAt hs

lemma HasVelAt.hasVelWithinAt (h : HasVelAt M f v x) :
    HasVelWithinAt M f v s x := h.hasJacAt.hasJacWithinAt

lemma HasVelWithinAt.congr_of_eventuallyEq (h : HasVelWithinAt M f v s x)
    (he : f' =ᶠ[𝓝[s] x] f) (hx : f' x = f x) : HasVelWithinAt M f' v s x :=
  h.hasJacWithinAt.congr_of_eventuallyEq he hx

lemma HasVelWithinAt.congr_of_eventuallyEq_of_mem (h : HasVelWithinAt M f v s x)
    (he : f' =ᶠ[𝓝[s] x] f) (hx : x ∈ s) : HasVelWithinAt M f' v s x :=
  h.hasJacWithinAt.congr_of_eventuallyEq_of_mem he hx

lemma HasVelAt.congr_of_eventuallyEq (h : HasVelAt M f v x)
    (he : f' =ᶠ[𝓝 x] f) : HasVelAt M f' v x :=
  h.hasJacAt.congr_of_eventuallyEq he

lemma velWithin_of_mem_nhds (hs : s ∈ 𝓝 x) : velWithin M f s x = vel M f x := by
  rw [velWithin, jacWithin_of_mem_nhds hs]; rfl

lemma velWithin_univ : velWithin M f univ x = vel M f x :=
  velWithin_of_mem_nhds univ_mem

lemma velWithin_congr (he : f =ᶠ[𝓝[s] x] f') (hx : f x = f' x) :
    velWithin M f s x = velWithin M f' s x := by
  rw [velWithin, jacWithin_congr he hx]; rfl

lemma vel_congr (he : f =ᶠ[𝓝 x] f') : vel M f x = vel M f' x := by
  rw [vel, jac_congr he]; rfl

lemma HasVelWithinAt.velWithin (h : HasVelWithinAt M f v s x) (hs : UniqueDiffWithinAt ℝ s x) :
    velWithin M f s x = v := by
  rw [SmoothBranching.velWithin, h.hasJacWithinAt.jacWithin (uniqueJacWithinAt_line_iff.mpr hs)]; rfl

lemma HasVelWithinAt.unique (h : HasVelWithinAt M f v s x) (hs : UniqueDiffWithinAt ℝ s x)
    (h' : HasVelWithinAt M f w s x) : v = w :=
  (h.velWithin hs).symm.trans (h'.velWithin hs)

lemma HasVelAt.vel (h : HasVelAt M f v x) : vel M f x = v := by
  rw [SmoothBranching.vel, h.hasJacAt.jac]; rfl

lemma HasVelAt.unique (h : HasVelAt M f v x) (h' : HasVelAt M f w x) : v = w :=
  h.vel.symm.trans h'.vel

lemma replicateCol_zero_col (A : Mat m 1) : Matrix.replicateCol _ (A.col 0) = A := by
  ext i j
  rw [Subsingleton.elim j 0]
  rfl

lemma HasJacWithinAt.hasVelWithinAt {A : Mat m 1} (h : HasJacWithinAt line M f A s x) :
    HasVelWithinAt M f (A.col 0) s x := by rwa [HasVelWithinAt, replicateCol_zero_col]

lemma HasJacAt.hasVelAt {A : Mat m 1} (h : HasJacAt line M f A x) :
    HasVelAt M f (A.col 0) x := HasJacWithinAt.hasVelWithinAt h

lemma CdWithinAt.hasVelWithinAt (h : CdWithinAt line M k f s x) (hk : 1 ≤ k) :
    HasVelWithinAt M f (velWithin M f s x) s x := (h.hasJacWithinAt hk).hasVelWithinAt

lemma CdAt.hasVelAt (h : CdAt line M k f x) (hk : 1 ≤ k) :
    HasVelAt M f (vel M f x) x := (h.hasJacAt hk).hasVelAt

lemma hasVelAt_const {y : M} : HasVelAt M (fun _ => y) 0 x := hasJacAt_const

lemma mulVec_one_col (A : Mat m 1) (u : V 1) : A *ᵥ u = u 0 • A.col 0 := by
  ext i
  simp [Matrix.mulVec, dotProduct, mul_comm]

lemma mulVec_ones_col (A : Mat m 1) : A *ᵥ 1 = A.col 0 := by
  rw [mulVec_one_col, Pi.one_apply, one_smul]

/-! ### Linear charts -/

section
attribute [-instance] Mfd.top
variable (M) [NormedAddCommGroup M] [NormedSpace ℝ M] [LinearCharts (M := M)]

lemma hasVelWithinAt_iff_hasDerivWithinAt :
    HasVelWithinAt M f v s x ↔ HasDerivWithinAt f ((linChart M).symm v) s x := by
  rw [HasVelWithinAt, hasJacWithinAt_iff_hasFDerivWithinAt, hasDerivWithinAt_iff_hasFDerivWithinAt]
  refine iff_of_eq (congrArg (fun L => HasFDerivWithinAt f L s x) ?_)
  refine ContinuousLinearMap.ext fun t => ?_
  rw [linCL_apply, mulVec_one_col, map_smul]; rfl

lemma hasVelAt_iff_hasDerivAt : HasVelAt M f v x ↔ HasDerivAt f ((linChart M).symm v) x :=
  (hasVelWithinAt_iff_hasDerivWithinAt M).trans hasDerivWithinAt_univ

lemma vel_eq_deriv : vel M f x = linChart M (deriv f x) := by
  rw [vel, ← mulVec_ones_col, jac_mulVec]
  rfl

lemma velWithin_eq_derivWithin (hs : UniqueDiffWithinAt ℝ s x) :
    velWithin M f s x = linChart M (derivWithin f s x) := by
  rw [velWithin, ← mulVec_ones_col, jacWithin_eq_fderivWithin line M hs, linCL_symm_mulVec]
  rfl

end

lemma hasVelWithinAt_flat_iff {f : ℝ → V m} :
    HasVelWithinAt (flat m) f v s x ↔ HasDerivWithinAt f v s x :=
  hasVelWithinAt_iff_hasDerivWithinAt _

lemma hasVelAt_flat_iff {f : ℝ → V m} : HasVelAt (flat m) f v x ↔ HasDerivAt f v x :=
  hasVelAt_iff_hasDerivAt _

lemma hasVelWithinAt_line_iff {f : ℝ → ℝ} {v : V 1} :
    HasVelWithinAt line f v s x ↔ HasDerivWithinAt f (v 0) s x :=
  hasVelWithinAt_iff_hasDerivWithinAt _

lemma hasVelAt_line_iff {f : ℝ → ℝ} {v : V 1} :
    HasVelAt line f v x ↔ HasDerivAt f (v 0) x :=
  hasVelAt_iff_hasDerivAt _

/-! ### Composition -/

variable {h : M → N} {A : Mat n m} {u : Set M}

lemma HasJacWithinAt.comp_hasVelWithinAt (x : ℝ) (hh : HasJacWithinAt M N h A u (f x))
    (hf : HasVelWithinAt M f v s x) (hu : MapsTo f s u) :
    HasVelWithinAt N (h ∘ f) (A *ᵥ v) s x := by
  rw [HasVelWithinAt, Matrix.replicateCol_mulVec]
  exact hh.comp (M := line) x hf.hasJacWithinAt hu

lemma HasJacAt.comp_hasVelWithinAt (x : ℝ) (hh : HasJacAt M N h A (f x))
    (hf : HasVelWithinAt M f v s x) : HasVelWithinAt N (h ∘ f) (A *ᵥ v) s x :=
  HasJacWithinAt.comp_hasVelWithinAt x hh hf (mapsTo_univ _ _)

lemma HasJacAt.comp_hasVelAt (x : ℝ) (hh : HasJacAt M N h A (f x))
    (hf : HasVelAt M f v x) : HasVelAt N (h ∘ f) (A *ᵥ v) x :=
  hh.comp_hasVelWithinAt x hf

lemma vel_comp (x : ℝ) (hh : CdAt M N 1 h (f x)) (hf : CdAt line M 1 f x) :
    vel N (h ∘ f) x = jac M N h (f x) *ᵥ vel M f x :=
  ((hh.hasJacAt le_rfl).comp_hasVelAt x (hf.hasVelAt le_rfl)).vel

variable {r : ℝ → ℝ} {d : ℝ}

lemma HasVelWithinAt.scomp (x : ℝ) (hf : HasVelWithinAt M f v t (r x))
    (hr : HasDerivWithinAt r d s x) (hm : MapsTo r s t) :
    HasVelWithinAt M (f ∘ r) (d • v) s x := by
  have hr' : HasVelWithinAt line r (fun _ => d) s x := hasVelWithinAt_line_iff.mpr hr
  have H := hf.hasJacWithinAt.comp_hasVelWithinAt x hr' hm
  rw [mulVec_one_col] at H
  exact H

lemma HasVelAt.scomp_hasDerivWithinAt (x : ℝ) (hf : HasVelAt M f v (r x))
    (hr : HasDerivWithinAt r d s x) : HasVelWithinAt M (f ∘ r) (d • v) s x :=
  HasVelWithinAt.scomp x hf hr (mapsTo_univ _ _)

lemma HasVelAt.scomp (x : ℝ) (hf : HasVelAt M f v (r x))
    (hr : HasDerivAt r d x) : HasVelAt M (f ∘ r) (d • v) x :=
  hf.scomp_hasDerivWithinAt x hr.hasDerivWithinAt

/-! ### Products -/

variable {q : ℝ → M × N} {z : V (m + n)} {v' : V n}

lemma HasVelWithinAt.prodMk (hf : HasVelWithinAt M f v s x) (hg : HasVelWithinAt N g v' s x) :
    HasVelWithinAt (M ×ᵐ N) (fun x => (f x, g x)) (vprod m n (v, v')) s x := by
  have H := (hf.hasJacWithinAt.prodMk hg.hasJacWithinAt).hasVelWithinAt
  rw [← mulVec_ones_col, vstack_mulVec, mulVec_ones_col, mulVec_ones_col] at H
  exact H

lemma HasVelAt.prodMk (hf : HasVelAt M f v x) (hg : HasVelAt N g v' x) :
    HasVelAt (M ×ᵐ N) (fun x => (f x, g x)) (vprod m n (v, v')) x :=
  HasVelWithinAt.prodMk hf hg

lemma HasVelWithinAt.fst (hq : HasVelWithinAt (M ×ᵐ N) q z s x) :
    HasVelWithinAt M (fun x => (q x).1) ((vprod m n).symm z).1 s x := by
  rw [← fstMat_mulVec]
  exact hasJacAt_fst.comp_hasVelWithinAt x hq

lemma HasVelAt.fst (hq : HasVelAt (M ×ᵐ N) q z x) :
    HasVelAt M (fun x => (q x).1) ((vprod m n).symm z).1 x :=
  HasVelWithinAt.fst hq

lemma HasVelWithinAt.snd (hq : HasVelWithinAt (M ×ᵐ N) q z s x) :
    HasVelWithinAt N (fun x => (q x).2) ((vprod m n).symm z).2 s x := by
  rw [← sndMat_mulVec]
  exact hasJacAt_snd.comp_hasVelWithinAt x hq

lemma HasVelAt.snd (hq : HasVelAt (M ×ᵐ N) q z x) :
    HasVelAt N (fun x => (q x).2) ((vprod m n).symm z).2 x :=
  HasVelWithinAt.snd hq

/-! ### Charts -/

variable {e : OpenPartialHomeomorph M (V m)}

lemma hasVelWithinAt_iff (he : IsChart M 1 e) (hx : f x ∈ e.source) :
    HasVelWithinAt M f v s x ↔ ContinuousWithinAt f s x ∧
      HasDerivWithinAt (e ∘ f) (jac M (flat m) e (f x) *ᵥ v) s x := by
  rw [HasVelWithinAt, hasJacWithinAt_iff_target he hx, ← Matrix.replicateCol_mulVec,
    ← hasVelWithinAt_flat_iff]
  rfl

lemma HasVelWithinAt.chart (h : HasVelWithinAt M f v s x)
    (he : IsChart M 1 e) (hx : f x ∈ e.source) :
    HasDerivWithinAt (e ∘ f) (jac M (flat m) e (f x) *ᵥ v) s x :=
  ((hasVelWithinAt_iff he hx).mp h).2

lemma hasVelAt_iff (he : IsChart M 1 e) (hx : f x ∈ e.source) :
    HasVelAt M f v x ↔ ContinuousAt f x ∧
      HasDerivAt (e ∘ f) (jac M (flat m) e (f x) *ᵥ v) x :=
  (hasVelWithinAt_iff he hx).trans (and_congr (continuousWithinAt_univ ..) hasDerivWithinAt_univ)

lemma HasVelAt.chart (h : HasVelAt M f v x) (he : IsChart M 1 e) (hx : f x ∈ e.source) :
    HasDerivAt (e ∘ f) (jac M (flat m) e (f x) *ᵥ v) x :=
  ((hasVelAt_iff he hx).mp h).2

lemma hasVelWithinAt_iff_chart :
    HasVelWithinAt M f v s x ↔ ContinuousWithinAt f s x ∧
      HasDerivWithinAt (M.chart (f x) ∘ f) v s x := by
  rw [hasVelWithinAt_iff (M.isChart _) (M.mem _), jac_chart, Matrix.one_mulVec]

lemma hasVelAt_iff_chart :
    HasVelAt M f v x ↔ ContinuousAt f x ∧ HasDerivAt (M.chart (f x) ∘ f) v x := by
  rw [hasVelAt_iff (M.isChart _) (M.mem _), jac_chart, Matrix.one_mulVec]

lemma vel_eq_deriv_chart : vel M f x = deriv (M.chart (f x) ∘ f) x :=
  vel_eq_deriv (flat m) (f := M.chart (f x) ∘ f)

lemma velWithin_eq_derivWithin_chart (hs : UniqueDiffWithinAt ℝ s x) :
    velWithin M f s x = derivWithin (M.chart (f x) ∘ f) s x :=
  velWithin_eq_derivWithin (flat m) (f := M.chart (f x) ∘ f) hs

/-- A curve germ with given velocity, as regular as the atlas at the point. -/
lemma exists_curve_hasVelAt (x : ℝ) (p : M) (v : V m) (hp : CdAt M M k id p) :
    ∃ f : ℝ → M, f x = p ∧ HasVelAt M f v x ∧ CdAt line M k f x := by
  let F := fun t : ℝ => (t - x) • v + M.chart p p
  have Fx : F x = M.chart p p := by simp [F]
  have Fc : CdAt line (flat m) k F x := by
    rw [cdAt_iff_contDiffAt]
    exact ((contDiffAt_id.sub contDiffAt_const).smul contDiffAt_const).add contDiffAt_const
  have Fv : HasVelAt (flat m) F v x := by
    rw [hasVelAt_flat_iff]
    simpa only [one_smul] using!
      (((hasDerivAt_id x).sub_const x).smul_const v).add_const (M.chart p p)
  refine ⟨(M.chart p).symm ∘ F, ?_, ?_, CdAt.comp (M := line) x ?_ Fc⟩
  · rw [Function.comp_apply, Fx, (M.chart p).left_inv (M.mem p)]
  · have hj : HasJacAt (flat m) M (M.chart p).symm 1 (F x) := by
      rw [Fx]
      exact hasJacAt_chart_symm
    simpa only [Matrix.one_mulVec] using hj.comp_hasVelAt x Fv
  · rw [Fx]
    exact cdAt_chart_symm hp (M.mem p)

lemma exists_hasVelAt (x : ℝ) (p : M) (v : V m) :
    ∃ f : ℝ → M, f x = p ∧ HasVelAt M f v x := by
  obtain ⟨f, hp, hv, -⟩ := exists_curve_hasVelAt x p v (M.reg_one p)
  exact ⟨f, hp, hv⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
