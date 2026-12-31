module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.OpenPartialHomeomorph.Constructions
public import Mathlib.Analysis.Matrix.Normed

/-!
# Common coordinate conventions

`Mfd n` bundles a Hausdorff second countable C¹ manifold of dimension n
(in Type to simplify quantification and gluing). Boundaries handled by subsets.
`Reg M k` says its given atlas is Cᵏ. In particular we don't need to assume that
charts of the full finite-order extension are smooth even locally where smooth
passage is asserted; one can give a higher regularity atlas separately.

We use `V n` (plain vectors; sup norm, `dotProduct` for Euclidean inner product)
as model and `Mat m n` (use `open scoped Matrix.Norms.Elementwise` if a norm is
needed) for matrices. Tangent vectors are represented in the preferred chart
`M.chart x`, hence their type doesn't depend on the base point `x`. In
particular, fields in these frames need *not* be continuous as functions even
when intrinsically smooth: express them in a fixed chart to test this.

Conventions mirror Mathlib’s `ContDiff` etc., with two explicit manifolds M N:
* `Cd M N k f` means the map f is Cᵏ, in **all** pairs of preferred charts.
  Usually used with `Reg M k`, `Reg N k`.
* `jac M N f x` is the differential matrix in preferred charts at x and f x.
* `vel M f t` for curves.
* `flat n` has carrier `V n`; `line` has carrier `ℝ`.
* `M ×ᵐ N` product (concatenated coordinates); `M.restrict hs` open submanifold.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
noncomputable section

open Set TopologicalSpace
open scoped ContDiff

abbrev V (n : ℕ) := Fin n → ℝ
abbrev Mat (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ

structure Mfd (n : ℕ) where
  carrier : Type
  [top : TopologicalSpace carrier]
  [t2 : T2Space carrier]
  [second : SecondCountableTopology carrier]
  chart : carrier → OpenPartialHomeomorph carrier (V n)
  mem (p : carrier) : p ∈ (chart p).source
  compat (p q : carrier) :
    ContDiffOn ℝ 1 (chart q ∘ (chart p).symm) ((chart p).target ∩ (chart p).symm ⁻¹' (chart q).source)

instance {n} : CoeSort (Mfd n) Type := ⟨Mfd.carrier⟩
attribute [instance] Mfd.top Mfd.t2 Mfd.second

variable {m n : ℕ} (M : Mfd m) (N : Mfd n)

def inCharts (f : M → N) (p : M) (q : N) := N.chart q ∘ f ∘ (M.chart p).symm

def CdWithinAt (k : ℕ∞ω) (f : M → N) (s : Set M) (x : M) : Prop :=
  ContinuousWithinAt f s x ∧
  ∀ (p : M) (q : N), x ∈ (M.chart p).source → f x ∈ (N.chart q).source →
    ContDiffWithinAt ℝ k (inCharts M N f p q) ((M.chart p).symm ⁻¹' s) (M.chart p x)

def CdAt (k : ℕ∞ω) (f : M → N) (x : M) : Prop :=
  CdWithinAt M N k f univ x

def CdOn (k : ℕ∞ω) (f : M → N) (s : Set M) : Prop :=
  ∀ x ∈ s, CdWithinAt M N k f s x

def Cd (k : ℕ∞ω) (f : M → N) : Prop :=
  ∀ x, CdAt M N k f x

def Reg (k : ℕ∞ω) : Prop :=
  Cd M M k id

def matCL (m n : ℕ) : Mat m n ≃L[ℝ] (V n →L[ℝ] V m) :=
  (Matrix.toLin'.trans LinearMap.toContinuousLinearMap).toContinuousLinearEquiv

/-- Differential, as a matrix, in preferred charts. Use when differentiable. -/
def jac (f : M → N) (x : M) : Mat n m :=
  (matCL n m).symm (fderiv ℝ (inCharts M N f x (f x)) (M.chart x x))

/-- Differential within a set. Use when the derivative exists and is unique. -/
def jacWithin (f : M → N) (s : Set M) (x : M) : Mat n m :=
  (matCL n m).symm (fderivWithin ℝ (inCharts M N f x (f x))
    ((M.chart x).symm ⁻¹' s) (M.chart x x))

def HasJacWithinAt (f : M → N) (A : Mat n m) (s : Set M) (x : M) : Prop :=
  ContinuousWithinAt f s x ∧
  HasFDerivWithinAt (inCharts M N f x (f x)) (matCL n m A)
    ((M.chart x).symm ⁻¹' s) (M.chart x x)

def HasJacAt (f : M → N) (A : Mat n m) (x : M) : Prop :=
  HasJacWithinAt M N f A univ x

def UniqueJacWithinAt (s : Set M) (x : M) : Prop :=
  UniqueDiffWithinAt ℝ ((M.chart x).symm ⁻¹' s) (M.chart x x)

def UniqueJacOn (s : Set M) : Prop := ∀ x ∈ s, UniqueJacWithinAt M s x

abbrev flat (n : ℕ) : Mfd n where
  carrier := V n
  chart _ := OpenPartialHomeomorph.refl _
  mem _ := trivial
  compat _ _ := contDiffOn_id

abbrev line : Mfd 1 where
  carrier := ℝ
  chart _ := (Homeomorph.piUnique (fun _ : Fin 1 => ℝ)).symm.toOpenPartialHomeomorph
  mem _ := trivial
  compat p q := by
    refine contDiffOn_id.congr ?_
    intro v _
    funext i
    change v default = v i
    rw [Subsingleton.elim (default : Fin 1) i]

def vel (f : ℝ → M) (t : ℝ) : V m :=
  (jac line M f t).col 0

def velWithin (f : ℝ → M) (s : Set ℝ) (t : ℝ) : V m :=
  (jacWithin line M f s t).col 0

def HasVelWithinAt (f : ℝ → M) (v : V m) (s : Set ℝ) (t : ℝ) : Prop :=
  HasJacWithinAt line M f (Matrix.replicateCol _ v) s t

def HasVelAt (f : ℝ → M) (v : V m) (t : ℝ) : Prop :=
  HasVelWithinAt M f v univ t

structure IsChart (k : ℕ∞ω) (e : OpenPartialHomeomorph M (V m)) : Prop where
  cdOn : CdOn M (flat m) k e e.source
  symm_cdOn : CdOn (flat m) M k e.symm e.target

def vprod (m n : ℕ) : (V m × V n) ≃L[ℝ] V (m + n) :=
  (ContinuousLinearEquiv.sumPiEquivProdPi ℝ _ _ (fun _ => ℝ)).symm.trans
    (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ => ℝ) finSumFinEquiv)

def prodChart (e : OpenPartialHomeomorph M (V m)) (f : OpenPartialHomeomorph N (V n)) :=
  (e.prod f).trans (vprod m n).toHomeomorph.toOpenPartialHomeomorph

abbrev Mfd.prod : Mfd (m + n) where
  carrier := M × N
  chart p := prodChart M N (M.chart p.1) (N.chart p.2)
  mem p := ⟨⟨M.mem _, N.mem _⟩, trivial⟩
  compat p q := by
    have h : ContDiff ℝ 1 ⇑(vprod m n).symm := (vprod m n).symm.contDiff
    refine (vprod m n).contDiff.comp_contDiffOn <| ContDiffOn.prodMk
        ((M.compat p.1 q.1).comp h.fst.contDiffOn ?_)
        ((N.compat p.2 q.2).comp h.snd.contDiffOn ?_)
    · intro x hx
      exact ⟨hx.1.2.1, hx.2.1.1⟩
    · intro x hx
      exact ⟨hx.1.2.2, hx.2.1.2⟩

scoped infixr:35 " ×ᵐ " => Mfd.prod

abbrev Mfd.restrict {s : Set M} (hs : IsOpen s) : Mfd m where
  carrier := s
  chart p := (M.chart p.val).subtypeRestr (s := ⟨s, hs⟩) ⟨p⟩
  mem p := ⟨trivial, M.mem _⟩
  compat p q := by
    refine ((M.compat p.val q.val).mono ?_).congr ?_
    · intro x hx
      refine ⟨hx.1.1, ?_⟩
      change (M.chart p.val).symm x ∈ (M.chart q.val).source
      rw [← (M.chart p.val).subtypeRestr_symm_apply _ hx.1]
      exact hx.2.2
    · intro x hx
      exact congrArg (M.chart q.val) ((M.chart p.val).subtypeRestr_symm_apply _ hx.1)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
