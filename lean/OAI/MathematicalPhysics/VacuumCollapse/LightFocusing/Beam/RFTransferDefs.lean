module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.PackAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOStdDefs

/-!
# Delivery between mailboxes

Definitions shared by:
* the microsupported standard calculus;
* delivery between *two* torus patches, including the Egorov theorem;
* bundles and packed sections;
* the larger operator calculus that includes delivery.

Everything is based on the packed atlas `Pack`. One uses fixed disk
radii ≤ 1; e.g., we specify bundle identifications needed through radius 0.9.
Use `disk` with *unperiodized* coordinates; `orbit` for periodic fields.
Besides `Pack.iso`, see `move` and `Overlap`.

On Fourier arrays the main operators here are `deliver` (torus to torus)
and `PBun.glue` (copy between disks **with** the bundle transition law and
masks). E.g., `PBun.proj` is the projection onto packed presentations of
a bundle section (on regular fields).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open SmoothBranching
open scoped Extensions.Matrix
open Set SmoothBranching.Micro SmoothBranching.Ultra Pack
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
sb_fix_matrix
open Classical

/-! ## Operator support -/

variable {I J : Type} [Fintype I] [Fintype J]

/-- `StdOp` with symbol supports contained in the internal set `s`. -/
def PZone (b : Budget) (m : ℝ) (s : Hy (Set (PS 3))) (A : Hy (FOp 3 I J)) : Prop :=
  ∀ r : ℝ, ∃ a : Hy (MSym 3 I J),
    Symb b 1 0 m a ∧ Ev (tsupport a ⊆ s) ∧ OrdOp b r (A - qt 0 a)

/-! ## The mailboxes and message delivery -/

variable {Y : Mfd 3} [Pack Y]

def orbit (i : Disk Y) (r : ℝ) : Set (V 3) :=
  {x | ∃ k, x + grid k ∈ disk i r}

/-- Cotangent lift of `move`. -/
def jumpP (i j : Disk Y) (z : PS 3) : PS 3 :=
  (move i j z.1, (jmat j i (move i j z.1))ᵀ *ᵥ z.2)

/-- The overlap test anywhere on the torus. -/
def Overlap (i j : Disk Y) (r : ℝ) (x : V 3) : Prop :=
  x ∈ orbit i r ∧ move i j x ∈ orbit j r

/-- Pullback by `move i j`. -/
irreducible_def deliver (i j : Disk Y) : FOp 3 I I :=
  matK (fun k l => analyze (fun x => osc l (move i j x)) k • (1 : Matrix I I ℂ))

/-! ## Masks -/

abbrev PM (Y : Mfd 3) [Pack Y] := Disk Y → V 3 → ℝ

structure PMask (r : ℝ) (m : PM Y) : Prop where
  cd (i) : ContDiff ℝ ∞ (m i)
  per (i) : TPer (m i)
  supp (i) : tsupport (m i) ⊆ orbit i r

def joined (m : PM Y) (x : V 3) : ℝ := ∑ i, m i x

def pcut (Y : Mfd 3) [Pack Y] : PM Y :=
  fun i => periodSum ((disk i 1).indicator (cut Y))

def pad (Y : Mfd 3) [Pack Y] (r s : ℝ) : PM Y :=
  epsilon fun m => PMask s m ∧ ∀ i, EqOn (m i) 1 (orbit i r)

/-- Scalar multiplication on arrays. -/
irreducible_def byField (m : V 3 → ℝ) : FOp 3 I I :=
  vmulOp (fun x => (m x : ℂ) • 1)

/-! ## Bundles and sections -/

/-- The transition law of a bundle with fibers indexed by `I`. Only used
on the slightly smaller disks, radius 0.9, where they satisfy the cocycle
and are orthogonal; extended smoothly, periodically. At `x` in mailbox
`i`, the matrix `mat i j x` takes `j` coordinates to `i` coordinates. -/
structure PBun (Y : Mfd 3) [Pack Y] (I : Type) [Fintype I] where
  mat : Disk Y → Disk Y → V 3 → Matrix I I ℝ
  cd (i j) : ContDiff ℝ ∞ (mat i j)
  per (i j) : TPer (mat i j)
  self [DecidableEq I] {i x} : x ∈ disk i 0.9 → mat i i x = 1
  swap {i j x} : x ∈ disk i 0.9 → move i j x ∈ disk j 0.9 →
    (mat i j x)ᵀ = mat j i (move i j x)
  chain {i j k x} : x ∈ disk i 0.9 → move i j x ∈ disk j 0.9 →
    move i k x ∈ disk k 0.9 →
    mat i j x * mat j k (move i j x) = mat i k x

namespace PBun

variable (F : PBun Y I)

/-- Complex representation of the same matrix. -/
def cmat (i j : Disk Y) (x : V 3) : Matrix I I ℂ := (F.mat i j x).map Complex.ofReal

def trivial (Y : Mfd 3) [Pack Y] (I : Type) [Fintype I] : PBun Y I where
  mat _ _ _ := 1
  cd _ _ := contDiff_const
  per _ _ := by intros x k; rfl
  self := by intro _ i x h; ext; simp only [Matrix.one_apply]; split <;> simp_all
  swap _ _ := Matrix.transpose_one
  chain _ _ _ := one_mul _

def glue (m n : PM Y) : FOp 3 I I :=
  ∑ i, ∑ j, byField (m i) ∘ₗ vmulOp (F.cmat i j) ∘ₗ deliver i j ∘ₗ byField (n j)

def proj : FOp 3 I I := F.glue (pcut Y) (pcut Y)

/-- Coherent section on the radius-r disks. Tested on all translates of
the disks; usually imposed on periodic fields. -/
def Coh (r : ℝ) (f : V 3 → Arr I) : Prop :=
  ∀ ⦃i j x⦄, Overlap i j r x →
    F.cmat i j x *ᵥ f (move i j x) = f x

/-- Reconstruct from an arbitrary field in mailbox i via input mask n.
Coherent if n supported in the approved radii. -/
def readAt (n : PM Y) (f : V 3 → Arr I) (i : Disk Y) (x : V 3) : Arr I :=
  ∑ j, n j (move i j x) • (F.cmat i j x *ᵥ f (move i j x))

end PBun

def Aligned (r : ℝ) (F : PBun Y I) (G : PBun Y J) (a : V 3 → Matrix J I ℂ) : Prop :=
  ∀ ⦃i j x⦄, Overlap i j r x →
    G.cmat i j x * a (move i j x) = a x * F.cmat i j x

def Synced (r : ℝ) (F : PBun Y I) (G : PBun Y J) (a : MSym 3 I J) : Prop :=
  ∀ ⦃i j⦄ ⦃z : PS 3⦄, Overlap i j r z.1 → z.2 ≠ 0 →
    G.cmat i j z.1 * a (jumpP i j z) = a z * F.cmat i j z.1

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam
