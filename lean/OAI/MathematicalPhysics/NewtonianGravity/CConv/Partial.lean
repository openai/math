module

public import OAI.MathematicalPhysics.NewtonianGravity.Convergence
public import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic

/-!
# Convergence and partial derivatives

Either partial derivative preserves neighborhood convergence, at the cost of
one order. Also `deriv` variants.

Here `CConv.fderiv_right` refers to differentiating in the **second input variable**,
unlike `ContDiffAt.fderiv_right` (full derivative; compare `CConv.fderiv`).
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity

open ContinuousLinearMap Filter
open scoped ContDiff FastNormed

variable {E F G ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {k k' : ℕ∞ω} {l : Filter ι}

section
variable {f : ι → E × F → G} {p : E × F → G} {z : E × F}

theorem CConv.fderiv_right (h : CConv k l z f p) (hk : k' + 1 ≤ k) :
    CConv k' l z
      (fun i x => fderiv ℝ (fun y => f i (x.1, y)) x.2)
      (fun x => fderiv ℝ (fun y => p (x.1, y)) x.2) := by
  have pos : k ≠ 0 := (one_pos.trans_le (le_add_self.trans hk)).ne'
  let L := (compL ℝ F (E × F) G).flip (inr ℝ E F)
  have eq {g : E × F → G} {x} (hg : ContDiffAt ℝ k g x) :
      fderiv ℝ (fun y => g (x.1, y)) x.2 = L (fderiv ℝ g x) :=
    (((hg.differentiableAt pos).hasFDerivAt.comp (f := fun y => (x.1, y)) x.2
      (hasFDerivAt_prodMk_right ..)).fderiv :)
  exact ((h.fderiv hk).clm L).congr
    (h.eventually_contDiffAt.mono fun _ hw => eq hw)
    (h.eventually.mono fun _ hw => eq hw.contDiffAt)

theorem CConv.fderiv_left (h : CConv k l z f p) (hk : k' + 1 ≤ k) :
    CConv k' l z
      (fun i x => fderiv ℝ (fun y => f i (y, x.2)) x.1)
      (fun x => fderiv ℝ (fun y => p (y, x.2)) x.1) :=
  let L := ContinuousLinearEquiv.prodComm ℝ E F
  have g := h.comp_clm (z := L z) L.symm.toContinuousLinearMap
  ((g.fderiv_right hk).comp_clm (z := z) L.toContinuousLinearMap :)

end

protected theorem CConv.deriv {f : ι → ℝ → G} {p : ℝ → G} {x : ℝ}
    (h : CConv k l x f p) (hk : k' + 1 ≤ k) :
    CConv k' l x (fun i => deriv (f i)) (deriv p) :=
  ((h.fderiv hk).clm (ContinuousLinearMap.apply ℝ G (1 : ℝ)) :)

theorem CConv.deriv_right {f : ι → E × ℝ → G} {p : E × ℝ → G} {z : E × ℝ}
    (h : CConv k l z f p) (hk : k' + 1 ≤ k) :
    CConv k' l z
      (fun i x => deriv (fun y => f i (x.1, y)) x.2)
      (fun x => deriv (fun y => p (x.1, y)) x.2) :=
  ((h.fderiv_right hk).clm (ContinuousLinearMap.apply ℝ G (1 : ℝ)) :)

theorem CConv.deriv_left {f : ι → ℝ × F → G} {p : ℝ × F → G} {z : ℝ × F}
    (h : CConv k l z f p) (hk : k' + 1 ≤ k) :
    CConv k' l z
      (fun i x => deriv (fun y => f i (y, x.2)) x.1)
      (fun x => deriv (fun y => p (y, x.2)) x.1) :=
  ((h.fderiv_left hk).clm (ContinuousLinearMap.apply ℝ G (1 : ℝ)) :)

variable [FiniteDimensional ℝ E] {x : E}

open Function (uncurry)

/-- Like `ContDiffAt.fderiv`. -/
theorem CConv.fderiv_param {f : ι → E → F → G} {p : E → F → G}
    {a : ι → E → F} {b : E → F}
    (h : CConv k l (x, b x) (fun i => uncurry (f i)) (uncurry p))
    (ha : CConv k' l x a b) (hk : k' + 1 ≤ k) :
    CConv k' l x (fun i y => fderiv ℝ (f i y) (a i y))
      (fun y => fderiv ℝ (p y) (b y)) :=
  ((cConv_id.prodMk ha).post (h.fderiv_right hk) :)

theorem CConv.deriv_param {f : ι → E → ℝ → G} {p : E → ℝ → G}
    {a : ι → E → ℝ} {b : E → ℝ}
    (h : CConv k l (x, b x) (fun i => uncurry (f i)) (uncurry p))
    (ha : CConv k' l x a b) (hk : k' + 1 ≤ k) :
    CConv k' l x (fun i y => deriv (f i y) (a i y))
      (fun y => deriv (p y) (b y)) :=
  ((cConv_id.prodMk ha).post (h.deriv_right hk) :)

end OAI.MathematicalPhysics.NewtonianGravity
