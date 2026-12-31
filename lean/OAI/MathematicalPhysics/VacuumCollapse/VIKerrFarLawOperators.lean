module

public import OAI.MathematicalPhysics.VacuumCollapse.VIKerrWeylSpin
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.Shape
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastCLM
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Boost operator on spin-2 fields

The far-field Bianchi system is degenerate, with characteristic subspace the
highest-weight space for a radial boost. We use its spectral projection, which
is smooth on the whole sphere (no need to choose spin frames).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse

set_option autoImplicit false

open scoped ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastCLM

noncomputable section
namespace BlackHoleFormation.Kerr.Far
open SmoothBranching.CEFE

@[expose] public section
open SmoothBranching
open scoped SmoothBranching.PolyFamily
namespace Backend

def bilin {E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : E → F → G) (h : IsBilinearMap ℝ f) : E →L[ℝ] F →L[ℝ] G :=
  ((LinearMap.toContinuousLinearMap.toLinearMap).comp (h.toLinearMap)).toContinuousLinearMap

abbrev EndSpin := Spin →L[ℝ] Spin

def ρ : LorAlg →L[ℝ] EndSpin := bilin _ Spin.bilin_act

def boost (n : V 3) : LorAlg := (n, 0)

/-- Action of the boost with positive direction *opposite* to `n`. -/
def H : V 3 →L[ℝ] EndSpin :=
  ρ.comp ((plin% (fun n => boost (-n))).mk' _).toContinuousLinearMap

/-- Projection onto weight +2 of `H` at unit direction. -/
def P (n : V 3) : EndSpin :=
  let h := H n
  (1/24 : ℝ) • ((h + (2 : ℝ) • 1) * (h * h - 1) * h)

def rot (v : V 3) : LorAlg := (0, v)

def e3 (i : Fin 3) : V 3 := Pi.single i 1

def R (i : Fin 3) : EndSpin := ρ (rot (e3 i))

def pair (v w : V 2) : ℝ := v 0 * w 0 + v 1 * w 1

/-- The positive form, with binomial weights as appropriate for four symmetric
spinor slots. -/
def g : Spin →L[ℝ] Spin →L[ℝ] ℝ :=
  bilin (fun y z =>
    pair (y 0) (z 0) + 4 * pair (y 1) (z 1) + 6 * pair (y 2) (z 2) +
      4 * pair (y 3) (z 3) + pair (y 4) (z 4))
    (by poly_fam)

/-- Coefficient of outgoing null derivative. -/
def A (n : V 3) : EndSpin := (1/8 : ℝ) • ((2 : ℝ) • 1 - H n)

/-- Coefficient of incoming null derivative. -/
def S (n : V 3) : EndSpin := (1/4 : ℝ) • ((2 : ℝ) • 1 + H n)

/-- Coefficient of time derivative at the Schwarzschild boundary. -/
def T (n : V 3) : EndSpin := A n + S n

/-- Coefficient of angular derivative. -/
def B (i : Fin 3) (n : V 3) : EndSpin := (-1/4 : ℝ) • H (cross (e3 i) n)

/-- Weight +1 projection on the Lorentz algebra. -/
def up (n : V 3) (m : LorAlg) : LorAlg :=
  let a := (boost (-n)).br m
  (1/2 : ℝ) • (a + (boost (-n)).br a)

abbrev Conn := Frm TAlg

def down (n : V 3) (a : TAlg) : TAlg := (a.lam, a.e, 0, a.γ - up n a.γ)

poly_compile [boost, up, down]

lemma cdP : ContDiff ℝ ∞ P :=
  ContDiff.const_smul _
    (((H.contDiff.add contDiff_const).mul
      ((H.contDiff.mul H.contDiff).sub contDiff_const)).mul H.contDiff)

lemma cdA : ContDiff ℝ ∞ A := ContDiff.const_smul _ (contDiff_const.sub H.contDiff)

lemma cdT : ContDiff ℝ ∞ T :=
  cdA.add (ContDiff.const_smul _ (contDiff_const.add H.contDiff))

lemma cdB (i) : ContDiff ℝ ∞ (B i) :=
  ContDiff.const_smul _ (H.contDiff.comp (f := cross (e3 i)) (by poly_fam))

end Backend

open Backend

/-- Shape at infinity used in the far-field estimates. -/
def weylShape : Shape Spin where
  spin := ⟨R⟩
  g := g
  P := P
  T := T
  A := A
  B := B
  cdP := cdP
  cdT := cdT
  cdA := cdA
  cdB := cdB

/-- Extract the connection slots for which stronger estimates will be needed.
This omits the Schouten slot and the weight +1 Lorentz components. -/
def deep (n : V 3) : End (Frm TAlg) :=
  ((plin% (fun a : Frm TAlg => fun i => down n (a i))).mk' _).toContinuousLinearMap

lemma contDiff_deep : ContDiff ℝ ∞ deep :=
  contDiff_clm_apply_iff.mpr fun _ => by poly_fam

end
end BlackHoleFormation.Kerr.Far

end

end OAI.MathematicalPhysics.VacuumCollapse
