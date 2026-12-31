module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Backstage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Wave.Shape
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Gamble
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StatRfCaps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierTensorDefs

/-!
# Slice changes on launch charts

In taking the data of generated waves on a new spacelike surface, we need
control not just of size and mean stress, but of covariance. See R.i.4–5.

This interface encompasses both horizontal and tilted surfaces, in one
propagation chart, before any change in the spatial coordinates. All waves
are still complex-valued, associated to one branch of the characteristic
cone. On such surfaces we ask for:

* An accurate band-limited approximation to the waves.
* Covariance of the approximation, as an operator, to one order in
  Hilbert-Schmidt norm.
* Identification of its symbol: the beam of polarizations continues to
  be evaluated on the same null covector; spectral density just transforms
  by change of variables.

The frequency argument of `q` here is normalized. Surface heights are
given in *natural* time.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri.Temporal

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Ultra Micro Stat Stat.D Set
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise Matrix
sb_fix_matrix

local notation "X" => V 3

/-- Compressed coordinates on a graph in the chart. -/
def point (c : Chart) (h : X → ℝ) (x : X) : V 4 :=
  tx (h x / c.D) x

def slope (h : X → ℝ) (x : X) : X := fun i => pd i h x

/-- Spatial frequency as it appears on a surface of slope `n`. -/
def shift (c : Chart) (d : Core) (j : ℤ) (y : V 4) (n ξ : X) : X :=
  ξ - c.root d.g j y ξ • n

abbrev JetSym := MSym 3 JetIx JetIx

/-- Transport of polarized density, evaluated on the true chart. -/
def Identifies (c : Chart) (d : Core) (j : ℤ) (h : X → ℝ) (q : JetSym) : Prop :=
  ∀ x ξ : X, ξ ≠ 0 → (point c h x ∈ c.zone (1/10)) →
    let y := point c h x
    let f := shift c d j y (slope h x)
    let B := Wave.oscillate (Wave.polarJet c d j d.g y ξ)
    |(jacmat f ξ).det| • q (x, f ξ) =
      spectrum c d.g d.launch j (y 0) (x, ξ) • (B * Bᴴ)

/-- Left quantization, in a frequency annulus. -/
def bandOp {I J : Type} [Fintype I] (N U : ℝ) (q : MSym 3 I J) : FOp 3 I J :=
  projOp (Rf.ann U N) ∘ₗ qt 0 (fun z => q (z.1, N⁻¹ • z.2)) ∘ₗ projOp (Rf.ann U N)

variable [Freq]
local notation "N" => Freq.N

/-- An error small as operator, with a better rate of decay in
normalized Hilbert-Schmidt norm. -/
structure Error {I J : Hy Type} (b : Budget) (T : Family (Op I J)) : Prop where
  op : RBd subpow.Little 1 1 T 1
  hs : OBall b 1 (vecOp T) (N ^ (0.5 : ℝ))

structure RingSym {I J : Type} [Fintype I] [Fintype J]
    (b : Budget) (U : Hy ℝ) (q : Hy (MSym 3 I J)) : Prop where
  width : U ≲[b] 1
  large : Ev (4 ≤ U)
  per : Ev (∀ ξ, TPer (fun x => q (x, ξ)))
  supp : Ev (∀ z ∈ tsupport q, rad z.2 ∈ Icc (2 / U) (U / 2))
  jet (z : Hy (PS 3)) : AllJetAt b 1 q z

/-- Forward-wave columns in an annulus, with covariance transport. -/
def Reads (b : Budget) (c : Hy Chart) (d : Hy Core)
    (bs : Family (Backstage NoiseSlot)) (u : Hy Render.Seed)
    (j : Hy ℤ) (h : Hy (X → ℝ)) : Prop :=
  ∃ (q : Hy JetSym) (U : Hy ℝ) (Z : Family (Op NoiseSlot (Λ 3 × JetIx))),
    RingSym b U q ∧
    Ev (Identifies c d j h q) ∧
    Ev (Box univ (Rf.ann U N) Z) ∧
    Error b (Z ∘ₗ adj Z - bandOp N U q) ∧
    Ev (∀ (x : X) (s : NoiseSlot),
      let y := point c h x
      y ∈ c.zone (1/10) →
      ‖bs.slot N c u j (c.phys j y) s -
        lamp c y • vsynth (Z (unit s)) x‖ ≤ (N ^ 300)⁻¹)

structure Near (h : Hy (X → ℝ)) : Prop where
  per : Ev (TPer h)
  size : Ev (∀ x, |h x| ≤ 1)
  jet (x : Hy X) : AllJetAt sharp 1 h x
  flat (x : Hy X) : ‖slope h x‖ ≺[Budget.level 1] 1

/-- Chart waves satisfying the horizontal and near-graph requirements.
For horizontal slices the budget is determined by the propagation time.
-/
structure ReadsAll (c : Hy Chart) (d : Hy Core)
    (bs : Family (Backstage NoiseSlot)) (u : Hy Render.Seed) : Prop where
  exact : Ev (∃ P n, bs.Exact P n ∧ Backstage.Apart P (c.window 0))
  cont : Ev (∀ j s, ContinuousOn (fun x => bs.slot N c u j x s) {0}ᶜ)
  wave : Ev (∀ s x, x ≠ 0 → ContDiffAt ℝ 2 ((bs.toTroupe N c).wave u s) x)
  level (j : Hy ℤ) {t : Hy ℝ} : Ev (t ∈ propCap) →
    Reads (Chart.age c t) c d bs u j (fun _ => c.D * t)
  tilt (j : Hy ℤ) {h : Hy (X → ℝ)} :
    Near h → Reads sharp c d bs u j h

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri.Temporal
