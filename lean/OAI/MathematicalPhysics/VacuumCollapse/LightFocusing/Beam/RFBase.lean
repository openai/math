module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.SysDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.ParaDefs
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.PBun.RFTransferTensor
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.FIODefs

/-!
# Slab evolution system: lifting from an atlas

We store all unknowns on a *single* Fourier torus. Over disjoint disks in the
torus we have bundle trivializations in charts on the manifold; transfers
between disks on overlaps. Pseudodifferential operators and their symbols
encode an equation on bundle-valued spatial fields. The renderer will actually
use the entire torus; so we need a system which has appropriate estimates
even on extended arrays, not necessarily coming from fields on the manifold.

Throughout this summary, claims about operators on general fields/arrays
are on suitably regular inputs (e.g. Schwartz); as in Rf the operators
are defined on *all* arrays.

Here is the encoding:

* Base operators are defined on the whole Fourier-array space. They respect
  the orthogonal projection `P` onto packed fields (arrays arising as
  windowed chart copies of a field). At principal order they are local:
  an ordinary PDO on the torus. One order down, there can be jumps across
  disks by transfer. Their principal symbols are covariant under coordinate
  and frame change.
* Hence covariance of frozen data on overlaps, ordinary principal-symbol
  identities on the *whole* phase space, and also an exact global equation
  whenever working on packed fields.
* Make such linear operators by compression onto diagonal blocks:
  `P A P + (1-P) A (1-P)` has the same principal symbol as `A` due to
  covariance. For the nonlinearities one cannot expect pointwise products
  to respect packing (two window factors instead of one).
* We use the following asymmetric rule. Multiply unweighted slots times
  one weighted slot (acting like the above). E.g., for the coefficient
  depending on a low field, use the actual low field, analyzed from the
  packed array via unpack/transfer (so its values on overlaps are coherent).
  Then:
  * Products and the full RHS respect packing.
  * At principal order the high linearization is still local on the torus,
    because high frequencies entering the low or otherwise unweighted
    slots never cost a full derivative.
* Crucially the unweighted low slot acts coherently even on general inputs.
  Thus on overlaps, principal waves suffer identical phase shifts in
  response to the low corrections. This enables the sharp covariance
  estimates for *all* admissible feedback paths of the full renderer.

See also the inherited `Stat.Rf.Sys` for the system format. `base`
is a convenient presentation in which all slots are still weighted
when acting on packed arrays (include one factor of the partition
window). Thus `base` is **not** the intended equation: first one has
to specify where the unweighting goes. In `sys`, the system actually
used, we duplicate a slot and insert the unpacking maps where necessary.
In `Valid`, estimates like the `Modes` hypotheses and even the `NullQuadratic`
condition can already be checked on `base`.

Reach of the operations (as a fraction of the disk radius):
* `core` 0.5: windows supported here, and transfer range for slots
  in `base` and for general `Layer` operators.
* `reach` 0.55: unpacked fields coherent here, across disks.
* `wide` 0.6: unpacked fields supported here; all slots in `sys`
  only transfer up to here.
* `buffer` 0.7: compatibility asked of principal data, where applicable.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching
open scoped Extensions.Matrix

open SmoothBranching.Micro SmoothBranching.Ultra SmoothBranching.Stat SmoothBranching.Stat.Rf
open scoped Matrix Matrix.Norms.Elementwise ComplexConjugate Kronecker
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

variable {I J K : Type}

/-! ## Operators -/

def PBun.unpack {Y : Mfd 3} [Pack Y] [Fintype I] (i : PBun Y I) : FOp 3 I I :=
  i.glue (pad Y Rad.reach Rad.wide) (pcut Y)

namespace RF

section
variable (Y : Mfd 3) [Pack Y] [Fintype I] [Fintype J]

/-- A smooth atlas operator family with *local* principal symbol. -/
structure Layer (m : ℝ) (A : ℝ → FOp 3 I J) (a : ℝ → MSym 3 I J) : Prop where
  smooth (k : ℕ) : OpSmooth m k A (paint Y .core)
  real (t) : RealOp (A t)
  top : HomGood m a
  parity (t x ξ) : ξ ≠ 0 → a t (x, -ξ) = (a t (x, ξ)).map conj
  front (t : Hy ℝ) : FTop Y .core sharp m (A t) (homCut (a t))

end

section
variable [Fintype I] [Fintype J]

/-- Keep the diagonal blocks (on packed arrays and on their orthogonal
complement separately). Formula using the commutator. -/
def compress {Y : Mfd 3} [Pack Y] (i : PBun Y I) (j : PBun Y J)
    (A : FOp 3 I J) : FOp 3 I J :=
  A + (j.proj + j.proj - LinearMap.id) ∘ₗ ((A ∘ₗ i.proj) - (j.proj ∘ₗ A))

/-- Also respects the packed block decomposition. Its principal data
sync across coordinate overlaps, through the specified radius
(by default `buffer`; in a uniqueness argument we also use
`core`, because the low input there needn't agree through `buffer`).
The operator itself transfers at most through `core` as usual. -/
structure BlockedLayer {Y : Mfd 3} [Pack Y] (i : PBun Y I) (j : PBun Y J)
    (m : ℝ) (A : ℝ → FOp 3 I J) (a : ℝ → MSym 3 I J)
    (radius : Rad := .buffer) : Prop
    extends Layer Y m A a where
  sync (t) : Synced radius i j (a t)
  commute (t) {u} (hu : VRapid u) : A t (i.proj u) = j.proj (A t u)

end

/-! ## Data and actual renderer system -/

/-- Fixed data for evolution on the closed slab.
The `L` fiber uses the trivial cocycle (but can encode other bundles). -/
structure StageSetup (Y : Mfd 3) [Pack Y] (I : Type) [Fintype I] (X : Indices) where
  cell : PBun Y I
  u₀ : PBun Y X.U₀
  u₁ : PBun Y X.U₁
  v₀ : PBun Y X.V₀
  v₁ : PBun Y X.V₁
  base : Sys I X

/-- Duplicate the order-zero slot. -/
abbrev dup (X : Indices) : Indices := { X with U₀ := Bool × X.U₀, finU₀ := inferInstance }

open Classical in
/-- Pick one copy. -/
def pick (b : Bool) : Matrix I (Bool × I) ℂ :=
  Matrix.of fun i j => if j = (b, i) then 1 else 0

open Classical in
/-- Two copies identically. -/
def repeatTwo : Matrix (Bool × I) I ℂ :=
  Matrix.of fun i j => if j = i.2 then 1 else 0

/-- Stack two operators. -/
def tandem (A B : FOp 3 I J) : FOp 3 I (Bool × J) :=
  LinearMap.pi fun k => LinearMap.proj (k.1,k.2.2) ∘ₗ cond k.2.1 B A

variable {Y : Mfd 3} [Pack Y] {X : Indices} [Fintype I]

namespace StageSetup

variable (p : StageSetup Y I X)

def ell (_p : StageSetup Y I X) : PBun Y X.L :=
  .trivial ..

/-- Use unweighted copies in c₂-left and for the low arguments.
Otherwise retain weighted slots. -/
def sys : Sys I (dup X) where
  d := p.base.d
  L := ⟨fun t => p.ell.unpack ∘ₗ p.base.L.op t, p.base.L.top⟩
  U₀ := ⟨fun t => tandem (p.base.U₀.op t) (p.u₀.unpack ∘ₗ p.base.U₀.op t),
    fun t z => repeatTwo * p.base.U₀.top t z⟩
  U₁ := p.base.U₁
  V₀ := p.base.V₀
  V₁ := p.base.V₁
  c₀ t x b := p.base.c₀ t x b * pick false
  c₁ := p.base.c₁
  c₂ t x b := p.base.c₂ t x b * (pick true ⊗ₖ pick false)
  R := p.base.R
  Rinv := p.base.Rinv
  D := p.base.D
  phase := p.base.phase
  wave := p.base.wave
  damp := p.base.damp
  length := p.base.length
  rate := p.base.rate

end StageSetup

/-! ## Hypotheses -/

variable (p : StageSetup Y I X)

/-- Assumptions on the fixed system for evolution estimates. -/
structure Valid : Prop extends Modes p.base where
  d : SourceGood p.base.d
  pack (t) : p.cell.proj (p.base.d t) = p.base.d t
  L : BlockedLayer p.cell p.ell (-1) p.base.L.op p.base.L.top
  U₀ : BlockedLayer p.cell p.u₀ 0 p.base.U₀.op p.base.U₀.top
  U₁ : BlockedLayer p.cell p.u₁ 1 p.base.U₁.op p.base.U₁.top
  V₀ : BlockedLayer p.v₀ p.cell 0 p.base.V₀.op p.base.V₀.top
  V₁ : BlockedLayer p.v₁ p.cell 1 p.base.V₁.op p.base.V₁.top

  c₀ : CoeffGood p.base.c₀
  c₁ : CoeffGood p.base.c₁
  c₂ : CoeffGood p.base.c₂
  c₀_sync (t b) : Aligned Rad.buffer p.u₀ p.v₁ (fun x => p.base.c₀ t x b)
  c₁_sync (t b) : Aligned Rad.buffer p.u₁ p.v₀ (fun x => p.base.c₁ t x b)
  c₂_sync (t b) : Aligned Rad.buffer (p.u₀.tensor p.u₀) p.v₀ (fun x => p.base.c₂ t x b)
  wave_sync (i t b) : Synced Rad.buffer p.cell p.cell (p.base.wave i t b)
  damp_sync (i t) : Synced Rad.buffer p.cell p.cell (p.base.damp i t)
  length_sync : ∀ i j : Disk Y, ∀ z : PS 3, Overlap i j Rad.buffer z.1 → z.2 ≠ 0 →
    p.base.length (jumpP i j z) = p.base.length z
  phase_sync (i t b) : ∀ j k : Disk Y, ∀ z : PS 3, Overlap j k Rad.buffer z.1 → z.2 ≠ 0 →
    p.base.phase i t b (jumpP j k z) = p.base.phase i t b z
  R : HomGood₂ 0 p.base.R
  Rinv : HomGood₂ 0 p.base.Rinv
  D : HomGood₂ 0 p.base.D
  perturbed (t b z) : z.2 ≠ 0 → Perturbed p.base t b z
  null : NullQuadratic p.base .raw

/-- Sys arises from fixed data with the appropriate properties. -/
inductive Ready (Y : Mfd 3) [Pack Y] {I : Type} [Fintype I] :
    {X : Indices} → Hy (Sys I X) → Prop
  | intro {X : Indices} (p : StageSetup Y I X) (hp : Valid p) : Ready Y p.sys

/-- Backend for the Rf renderer, parametrized by the fixed atlas. -/
abbrev backend (Y : Mfd 3) [Pack Y] : Engine where
  good := Ready Y

end RF

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam
