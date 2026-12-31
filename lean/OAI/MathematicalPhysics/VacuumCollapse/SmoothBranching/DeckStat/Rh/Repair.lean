module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Column.Column
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Rh.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Rh.Comm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Halo

/-!
# Solving the final constraint correction (Rh3)

Deterministic low-norm contraction argument. Input:
the field after preliminary correction, with `Paid` constraint residual `f`,
and modulation colors `G` with known mean responses.

Here we are using cofactor variables, with *constant* principal part `L`;
all nonlinearities are lower-order, modeled here just as a pointwise term
`F` depending on the jet. We need:

* a right inverse for the mean linearized operator `L + T`, up to columns
  in a patch (see `Column`);
* mean responses `J` to oscillatory perturbations `G` that span all four
  constraints on this patch.

The output is a supported correction paying the constraints exactly. It's
of paid size up to small smooth amplitudes modulating the colors.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Rh.Repair

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section

noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix

open Ultra Stat Constraint Constraint.Change Function
open scoped Matrix.Norms.Elementwise _root_.ContDiff
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

abbrev S := ℝ × V 3

/-- Inputs to the correction. -/
structure Problem (ι : Type) where
  D : Set (V 3)
  U : Set (V 3)
  F : Jet → S
  u : V 3 → Jet
  f : Source
  T : Column.Lower
  G : ι → Pair
  J : ι → Source
  R : ι → V 3 → S →L[ℝ] ℝ

variable {ι : Type}

/-- Actual linearization (lower order part). -/
def Problem.A (p : Problem ι) : Column.Lower :=
  fun x => fderiv ℝ p.F (p.u x)

/-- Regularity and bounds on nonlinear terms up to small perturbations
of the argument. -/
def Regular [Freq] (F : Hy (Jet → S)) (u : Stage Jet) : Prop :=
  ∀ (x : Hy (V 3)) (d : Hy Jet), ‖d‖ ≺ₛ 1 → AllJetAt subpow 1 F (u x + d)

/-- Weak error at the constraint regularity (negative). -/
abbrev Weak [Freq] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : ℝ) (v : Stage E) : Prop :=
  Sob subpow.Little (s - 1) v 1

variable [Fintype ι]

structure Good [Freq] (s : ℝ) (p : Hy (Problem ι)) : Prop where
  lo : 1 / 2 < s
  hi : s < 1
  shell : Ev (Column.Shell p.D)
  patch : Ev (Column.Patch p.D p.U)
  stdD : Std 2 p.D
  stdU : Std 2 p.U
  regular : Regular p.F p.u
  wide : Wide p.u 1
  error : Paid (s - 1) p.f
  supp : Ev (support p.f ⊆ p.D)
  macroT : Macro p.T 1
  mean : Weak s (p.A - p.T)
  color (i : ι) : Wide (jet (p.G i)) 1
  oscillates (i : ι) : Weak s (jet (p.G i))
  small (i : ι) (x : Hy (V 3)) : ‖fst (p.G i) x‖ ≺ₛ 1
  flat (i : ι) : Active (L (p.G i)) 1
  flatWeak (i : ι) : Weak s (L (p.G i))
  macroJ (i : ι) : Macro (p.J i) 1
  response (i : ι) : Weak s (Column.lower p.A (p.G i) - p.J i)
  macroR (i : ι) : Macro (p.R i) 1
  rank : Ev (∀ x ∈ p.D ∩ p.U, ∀ b : S, ∑ i, p.R i x b • p.J i x = b)

/-- The target condition on the correction, i.e. exact cancellation of
the constraint residual. -/
def Problem.Target (p : Problem ι) (z : Pair) : Prop :=
  ∀ x, p.f x + L z x + (p.F (p.u x + jet z x) - p.F (p.u x)) = 0

/-- Extra hypotheses for genuinely smooth correction. No extra
regularity needed on the mean fields `T` and `J`. -/
structure Soft [Freq] (p : Hy (Problem ι)) : Prop where
  u : Ev (ContDiff ℝ ∞ p.u)
  f : Ev (ContDiff ℝ ∞ p.f)
  G : Ev (∀ i, ContDiff ℝ ∞ (p.G i))
  R : Ev (∀ i, ContDiff ℝ ∞ (p.R i))
  F (x : Hy (V 3)) (d : Hy Jet) : ‖d‖ ≺ₛ 1 → Ev (ContDiffAt ℝ ∞ p.F (p.u x + d))

def Repaired [Freq] (s : ℝ) (p : Hy (Problem ι)) : Prop :=
  ∃ (r : Hy Pair) (e : Hy (ι → V 3 → ℝ)),
    Paid s (jet r) ∧ Ev (IsSymm r ∧ support r ⊆ p.D) ∧
    (∀ i : ι, Macro (e i) Freq.N⁻¹) ∧
    Ev (∀ i : ι, support (e i) ⊆ p.D ∩ p.U) ∧
    Ev (p.Target (r + ∑ i, e i • p.G i)) ∧
    (Soft p → Ev (ContDiff ℝ ∞ r ∧ ∀ i, ContDiff ℝ ∞ (e i)))

class SolveAPI : Prop where
  solve {ι : Type} [Fintype ι] [Freq] [Later] {s : ℝ} {p : Hy (Problem ι)}
      (h : Good s p) : Repaired s p

theorem cd_jet {u : Pair} (h : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (jet u) :=
  h.prodMk (contDiff_pi.mpr fun i => h.fst.pd i (by decide))

theorem cd_L {u : Pair} (h : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (L u) := by
  have reg : Rh.Reg u := (cd_jet h).differentiable (by decide)
  rw [funext (reg.L_flux)]
  exact ContDiff.sum fun i _ => (flux i).contDiff.comp ((cd_jet h).pd i (by decide))

/-- Usual case: a quadratic term with smooth coefficients depending
on a lower field whose values stay in a compact subset of their domain
(in halo language). -/
theorem Regular.quad [Freq] [Later]
    {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (H : Jet →L[ℝ] E) (B : Jet →L[ℝ] Y)
    {W : Set E} {C : E → Y →L[ℝ] Y →L[ℝ] S}
    (hc : ∀ a ∈ W, ContDiffAt ℝ ∞ C a)
    {u : Stage Jet} (hu : Wide u 1) (hw : ∀ x : Hy (V 3), Halo 2 W (H (u x))) :
    Regular (fun j => C (H j) (B j) (B j)) u := by
  intro x d hd
  have hn : ‖u x + d‖ ≲ₛ 1 :=
    (Budget.Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_add_le _ _))).trans
      ((hu.bound x).add hd.bound)
  have hz : Halo 2 W (H (u x + d)) := by
    refine (hw x).perturb_norm ?_
    simp only [map_add, add_sub_cancel_left]
    have : ‖H d‖ ≺ₛ 1 := by
      fgrow [hd, Ev.of_forall (H.le_opNorm d)]
    exact fun h => this (h.mono sharp_le)
  have h := AllJetAt.id hn
  have hC := (h.map H).comp_left ((hz.allJetAt hc).mono_budget sharp_le)
  simpa only [mul_one] using (hC.clm_apply (h.map B)).clm_apply (h.map B)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Rh.Repair
