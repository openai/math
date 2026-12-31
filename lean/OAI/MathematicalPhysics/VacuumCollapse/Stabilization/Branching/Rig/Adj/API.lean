module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gravity
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Spaces.WaveAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Exit.Exit
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Adj

/-!
# Adjoint lemma (interface)

Decay of high frequencies in the dual gravitational test, given
elimination at low frequencies and the approximate adjoint kernel condition.
Cf. Mh–Mi; used by Solve.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Rig

open SmoothBranching.Ultra SmoothBranching.Rig.Zoom SmoothBranching.Render SmoothBranching.Cyl SmoothBranching.Rig.Spaces
open scoped ContDiff Matrix Matrix.Norms.Elementwise

sb_fix_matrix

/-- Reduced linearized gravity on the cylinder. -/
def lin (g : Tensor) (B : BlockField) (v : Tensor) : Tensor :=
  gravLin g v + gaugeZ B (gaugeC B v)

abbrev Sheets := Fin 2 → Tensor

def testPair (p : ℕ) (u v : Sheets) : ℝ :=
  pInt p (fun x => ∑ i, u i x ⬝ᵥ v i x)

structure Setup where
  p : Hy ℕ
  twist : Hy Circle
  B : Hy BlockField
  ref : Hy Tensor
  g : Hy Tensor
  N : Hy ℝ
  J : ℕ
  m : ℕ

section

variable [Zoom]

structure GoodBlock (B : Hy BlockField) : Prop where
  bound (n : ℕ) : B ≲g[mac, cdGauge n] 1
  range : ∃ K : Hy (Set Block), Std 2 K ∧
    Ev (IsCompact K ∧ (∀ b ∈ K, b.Pos) ∧ ∀ x, x ≠ 0 → B x ∈ K)

variable [Depth]

/-- ref is for X norms and the low-frequency escape argument;
g is the actual trial. -/
structure World (d : Setup) : Prop where
  std : Std 2 d.p
  pos : Ev (0 < d.p)
  echo : Ev (Echo d.p d.ref ∧ Echo d.p d.g ∧ Echo d.p d.B)
  block : GoodBlock d.B
  metricCd : Ev (IsCd 2 d.g)
  base : GoodMetric (met d.ref)
  refBound (n : ℕ) : d.ref ≲g[mac, cdGauge n] 1
  mild : Exit.Smooth d.p d.ref
  wild : Exit.Rough d.p d.ref d.g
  hw : Ev (1 ≤ d.N)
  hj : 1000 ≤ d.J
  hm : 30 ≤ d.m

abbrev Setup.w (d : Setup) (i : ℝ) : Hy (ℝ → ℝ) :=
  wt r d.N d.J d.m i

structure Test (d : Setup) (v : Hy Sheets) : Prop where
  cd : Ev (∀ i, IsCd ∞ (v i))
  twist : Ev (Twists d.p d.twist v)

/-- Approximate adjoint kernel conditions after eliminating very low tests. -/
structure Weak (d : Setup) (z : Hy Sheets) : Prop extends Test d z where
  bound (i : Fin 2) : z i ≲g[poly, Spaces.X (met d.ref) (d.w 6)⁻¹] 1
  low (v : Hy Sheets) (hv : Test d v) (hc : ∀ (n : ℕ) (i : Fin 2), v i ≲g[poly, cdGauge n] 1) :
    testPair d.p z v ≺[poly] 1
  lin (v : Hy Sheets) (hv : Test d v)
    (hx : ∀ i : Fin 2, v i ≲g[poly, Spaces.X (met d.ref) (d.w 0)] 1)
    (hh : ∀ i : Fin 2, v i ≲g[poly, H (1/2) (d.w 4)] 1) :
    testPair d.p z (fun i => lin d.g d.B (v i)) ≺[poly] 1

structure Decay (d : Setup) (z : Hy Sheets) : Prop where
  x (i : Fin 2) : z i ≺₀g[poly, Spaces.X (met d.ref) (d.w 6)⁻¹] 1
  h (i : Fin 2) : z i ≺₀g[poly, H (1/2) (d.w 4.5)⁻¹] 1

/-- Localized pairing with operator difference. -/
def changePair (η : V 4 → ℝ) (ref g v z : Tensor) : ℝ :=
  ∫ x, η x * (v x ⬝ᵥ (gravLin g z x - gravLin ref z x))

structure Charge (d : Setup) (k l A : Hy ℝ) : Prop where
  close (hl : l ≐ k) (hk : r*k ≲[subp] b ^ (-0.37:ℝ)) : A ≲[subp] b ^ (0.02:ℝ)
  far (hs : Ev (2^40 * min k l ≤ max k l)) : d.w 100 (max k l) * A ≲[poly] 1
  separated (hs : Ev (2^40 * min k l ≤ max k l)) (hl : 1 ≺[poly] l) (n : ℕ) :
    d.w 100 (max k l) * A ≲[subp]
      b ^ (0.39:ℝ) * ((tau r (max k l)) ^ n)⁻¹ + r ^ (0.1:ℝ)

/-- The Mh2 hypothesis, handled using Spaces. -/
def Changes (d : Setup) : Prop :=
  ∀ (η : V 4 → ℝ), TestMask η → ∀ (j : Hy ℤ) ⦃k m l n : Hy ℝ⦄ ⦃v z : Hy Tensor⦄,
    1 ≺[poly] k →
    Ev (Atom (torInv (met d.ref) j) 1000 k m v) →
    Ev (Atom (torInv (met d.ref) j) 1000 l n z) →
    Charge d k l (changePair η (recenter j d.ref) (recenter j d.g) v z)

end

class API : Prop where
  decay [Zoom] [Depth] [Early] [Slow] [Deep] {d : Setup} {z : Hy Sheets}
    (hd : World d) (hc : Changes d) (hz : Weak d z) : Decay d z

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Adj
