module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Auxiliary.ReductionEval
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.ReductionBundles
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RFBase
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.PBun.RFBundles

/-!
# Assembly plan for the beam evolution

We separate pointwise and microlocal data from operator choices.
`Plan` will contain coefficients and spectral objects; `Ops` contains
only operators. Principal slots are fixed, as is the encoding of
the lower dependency (in the unweighted presentation: embed the leg
increment into a trivial bundle). The actual system is
`(stage a p o).sys`, not `base a p o`; see RF.Base on where to use
unweighted fields.

`Conforms`, requested of the plan, includes:
* abstract evolution hypotheses (assuming operators meeting slot conditions);
* pointwise identities so RHS slots reconstruct the physical equations;
* exact reproduction of the forcing by the prescribed covariance.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open scoped Matrix Matrix.Norms.Elementwise Topology ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

open SmoothBranching.CEFE SmoothBranching.CEFE.Wave SmoothBranching.Stat.Rf SmoothBranching.Micro

section

variable (Y : Mfd 3) [Pack Y]

abbrev LowIdx := PBun.Rows Y (Idx Leg)
abbrev Low := LowIdx Y → ℝ
abbrev layoutY := layout (LowIdx Y)

structure Ops where
  L : ℝ → FOp 3 I (LowIdx Y)
  U₀ : ℝ → FOp 3 I (Idx In₀)
  U₁ : ℝ → FOp 3 I (Idx In₁)
  V₀ : ℝ → FOp 3 (Idx Out₀) I
  V₁ : ℝ → FOp 3 (Idx Out₁) I

structure Plan where
  c₀ : Coeff (layoutY Y) (Idx In₀) (Idx Out₁)
  c₁ : Coeff (layoutY Y) (Idx In₁) (Idx Out₀)
  c₂ : Coeff (layoutY Y) (Idx In₀ × Idx In₀) (Idx Out₀)
  R : ℝ → Low Y → MSym 3 I (layoutY Y).Energy
  Rinv : ℝ → Low Y → MSym 3 (layoutY Y).Energy I
  D : ℝ → Low Y → MSym 3 I (layoutY Y).Diss
  phase : Bool → ℝ → Low Y → PS 3 → ℝ
  wave : Bool → ℝ → Low Y → MSym 3 I I
  damp : Bool → ℝ → MSym 3 I I
  rate : Bool → ℝ

end

variable {Y : Mfd 3} [Pack Y] (a : Auxiliary Y) (p : Plan Y) (o : Ops Y)

/-- Lower argument from the leg. -/
def lower (x : V 3) (e : Leg) : Low Y :=
  (a.bundle Leg).embed x *ᵥ coords e

def lowerMatrix (x : V 3) : Matrix (LowIdx Y) (Idx Leg) ℂ :=
  ((a.bundle Leg).embed x).map Complex.ofReal

def topL (t : ℝ) (z : PS 3) : Matrix (LowIdx Y) I ℂ :=
  lowerMatrix a z.1 * a.eval topLeg t z

/-- Vacuum defect. -/
def source (t : ℝ) (x : V 3) : Out₀ :=
  hout (a.m (tx t x)) (a.r (tx t x))

def drive (t : ℝ) : FSeq 3 I := o.V₀ t (store Y (source a t))

def base : Sys I (layoutY Y) where
  d := drive a o
  L := ⟨o.L, topL a⟩
  U₀ := ⟨o.U₀, a.eval topU₀⟩
  U₁ := ⟨o.U₁, a.eval topU₁⟩
  V₀ := ⟨o.V₀, a.eval topV₀⟩
  V₁ := ⟨o.V₁, a.eval topV₁⟩
  c₀ := p.c₀
  c₁ := p.c₁
  c₂ := p.c₂
  R := p.R
  Rinv := p.Rinv
  D := p.D
  phase := p.phase
  wave := p.wave
  damp := p.damp
  rate := p.rate
  length := a.length

def stage : RF.StageSetup Y I (layoutY Y) where
  cell := a.bundle State
  u₀ := a.bundle In₀
  u₁ := a.bundle In₁
  v₀ := a.bundle Out₀
  v₁ := a.bundle Out₁
  base := base a p o

structure ReadyOps : Prop where
  L : RF.BlockedLayer (a.bundle State) (.trivial ..) (-1) o.L (topL a)
  U₀ : RF.BlockedLayer (a.bundle State) (a.bundle In₀) 0 o.U₀ (a.eval topU₀)
  U₁ : RF.BlockedLayer (a.bundle State) (a.bundle In₁) 1 o.U₁ (a.eval topU₁)
  V₀ : RF.BlockedLayer (a.bundle Out₀) (a.bundle State) 0 o.V₀ (a.eval topV₀)
  V₁ : RF.BlockedLayer (a.bundle Out₁) (a.bundle State) 1 o.V₁ (a.eval topV₁)

/-- Reading the equations in a small fixed range for the lower argument.
Here `w = (spin increment, D leg)`, `u = (leg increment, D spin)`.
Time derivatives are not included. -/
structure Reads (tol : ℝ) : Prop where
  torsion (t x e) (h : ‖lower a x e‖ ≤ tol) :
    p.c₀ t x (lower a x e) = mtx (tors (a.mNew (tx t x) e))
  curvature (t x) (w : In₀) (u : In₁) (h : ‖lower a x u.1‖ ≤ tol) :
    enc (source a t x)
      + (p.c₁ t x (lower a x u.1) *ᵥ enc u
         + p.c₂ t x (lower a x u.1) *ᵥ outer (enc w) (enc w)) =
    enc (hout (a.mNew (tx t x) u.1)
      (a.r (tx t x) + u.2 + sqSpin w.1 w.1))

structure Conforms : Prop where
  valid (o : Ops Y) (ho : ReadyOps a o) : RF.Valid (stage a p o)
  reads : ∃ tol : ℝ, 0 < tol ∧ Reads a p tol
  c₁_zero_high (t x) :
    p.c₁ t x 0 * inRight Leg (Two LorAlg) = mtx (hout (a.m (tx t x)))
  phase_zero (σ t) {z : PS 3} (hz : z.2 ≠ 0) : p.phase σ t 0 z = a.phase σ t z
  wave_zero (σ t) {z : PS 3} (hz : z.2 ≠ 0) :
    p.wave σ t 0 z = a.lift σ t z * a.listen σ t z
  mean (o : Ops Y) {N : ℝ} (hN : 0 < N) {t} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    drive a o t + (base a p o).principalStress N t
      (fun z => joined (pcut Y) z.1 • qsum (a.q N) t z) = 0

class FactoryAPI : Prop where
  plan {Y : Mfd 3} [Pack Y] (a : Auxiliary Y) : ∃ p, Conforms a p

lemma lower_zero (x) : lower a x 0 = 0 := by simp [lower]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction
