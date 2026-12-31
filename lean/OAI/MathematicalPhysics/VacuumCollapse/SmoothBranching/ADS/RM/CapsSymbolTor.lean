module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSymbolDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsLocalSob
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOStdDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency

/-!
# Torus step in the cylinder calculus

We use the standard-class torus PDO calculus (`Micro.StdOp`), here
in the `MatOp` language with an additional cost parameter. Recall
`torLeft` (left quantization) and `TorSymbol` (all-order estimates).
This is the local model. We'll use it in both directions:

* transport such operators to the cylinder, proving Beals conditions
  using stability of `TorPDO` under the test commutators;
* localize cylinder operators, then read off information on their
  exact local symbols from the torus calculus. E.g., the two-term
  product expansion **as a symbol estimate** will let us transport
  the Poisson bracket.

See ADS XLocal.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Micro Ultra
open scoped Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

variable {n : ℕ} {I J : Type}

/-- Sobolev order. -/
def TorOrd (b : Budget) (A : Hy ℝ) (m : ℝ)
    (T : Hy (MatOp (Λ n × I) (Λ n × J))) : Prop :=
  ∀ s : ℝ, OMB b (vsob (s + m)) (vsob s) T A

/-- Standard-class torus pseudodifferential operator, scaled by the cost. -/
def TorPDO [Fintype I] [Fintype J] (b : Budget) (A : Hy ℝ) (m : ℝ)
    (T : Hy (MatOp (Λ n × I) (Λ n × J))) : Prop :=
  ∃ U : Hy (MatOp (Λ n × I) (Λ n × J)), StdOp b m U.run ∧ Ev (T = (A : ℂ) • U)

attribute [irreducible] TorPDO

theorem torLeft_get (a : MSym n I J) (j i) :
    (torLeft a).get j i =
      analyze (fun x => a (x, freq i.1) j.2 i.2) (j.1 - i.1) := by
  unfold torLeft
  change analyze (fun x => a (x, freq i.1 + (0 : ℝ) • freq (j.1 - i.1)) j.2 i.2)
    (j.1 - i.1) = _
  rw [zero_smul, add_zero]

theorem torLeft_col (a : MSym n I J) (i) :
    (torLeft a).col i =
      vanalyze (fun x => osc i.1 x • (fun j => a (x, freq i.1) j i.2)) := by
  funext j
  rw [MatOp.col_apply, torLeft_get]
  exact (analyze_osc_mul i.1 (fun x => a (x, freq i.1) j.2 i.2) j.1).symm

theorem torLeft_position (f : V n → Matrix J I ℂ) :
    torLeft (fun z => f z.1) = torMatrixOp f :=
  MatOp.ext fun _ _ => torLeft_get ..

theorem torLeft_mul_diag (a : MSym n I J) (f : V n → ℂ) :
    torLeft a ⊚ MatOp.diag (fun p => f (freq p.1)) =
      torLeft (fun z => f z.2 • a z) := by
  ext j i
  rw [MatOp.mul_diag_get, torLeft_get, torLeft_get, mul_comm]
  exact (congrFun (map_smul analyze (f (freq i.1))
    (fun x => a (x, freq i.1) j.2 i.2)) (j.1 - i.1)).symm

theorem torLeft_mul_diff (a : MSym n I J) (j : Fin n) :
    torLeft a ⊚ torDiffOp j = torLeft (fun z => (Complex.I * z.2 j) • a z) :=
  torLeft_mul_diag a (fun ξ => Complex.I * ξ j)

theorem torLeft_scalar [DecidableEq I] (f : V n → ℂ) :
    torLeft (fun z => f z.1 • 1) = torScalarOp (I := I) f := by
  ext j i
  rw [torLeft_get]
  change _ = analyze f (j.1 - i.1) * unit i.2 j.2
  by_cases h : j.2 = i.2
  · simp [h]
  · simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, ite_eq_right h, mul_zero,
      unit_apply]
    change analyze 0 _ = _
    simp only [map_zero, Pi.zero_apply]

theorem torLeft_col_unit [Fintype I] (a : MSym n I J) (i) :
    (torLeft a).col i =
      vanalyze (fun x => a (x, freq i.1) *ᵥ (osc i.1 x • unit i.2)) := by
  classical
  rw [torLeft_col]
  congr 1
  funext x
  rw [Matrix.mulVec_smul]
  congr 1
  funext j
  simp [Matrix.mulVec, dotProduct, unit_apply]

open MeasureTheory in
theorem torMatrixOp_mul_torLeft [LocalSobAPI] {K : Type}
    [Fintype I] [Fintype J] [Fintype K]
    {f : V n → Matrix K J ℂ} (fp : TPer f) (hf : MemLp f ⊤ tvol)
    {a : MSym n I J}
    (ap : ∀ ξ, TPer (fun x => a (x, ξ)))
    (ha : ∀ ξ, MemLp (fun x => a (x, ξ)) ⊤ tvol) :
    torMatrixOp f ⊚ torLeft a = torLeft (fun z => f z.1 * a z) := by
  refine MatOp.ext_col fun i => ?_
  have hi : (torLeft a).col i = (torMatrixOp (fun x => a (x, freq i.1))) (unit i) := by
    rw [MatOp.ap_unit, ← torLeft_position, torLeft_col, torLeft_col]
  rw [MatOp.mul_col, hi, torLeft_col_unit]
  simp only [← Matrix.mulVec_mulVec]
  exact (torMatrixOp_rep (torMatrixOp_rep (TorRep.rep_unit i)
    (ap _) (ha _)) fp hf).vanalyze_eq.symm

class TorAPI : Prop where
  order {n : ℕ} {I J : Type} [Fintype I] [Fintype J]
    {b : Budget} {A : Hy ℝ} {m : ℝ} {T : Hy (MatOp (Λ n × I) (Λ n × J))}
    (h : TorPDO b A m T) : TorOrd b A m T

  pdo {n : ℕ} {I J : Type} [Fintype I] [Fintype J]
    {b : Budget} {A : Hy ℝ} {m : ℝ} {a : Hy (MSym n I J)}
    (ha : TorSymbol b A m a) : TorPDO b A m (torLeft a)

  pdo_torScalarOp {n : ℕ} {I : Type} [Fintype I]
    {b : Budget} {f : Hy (V n → ℂ)} (hf : TorCoeff b 1 f) :
    TorPDO b 1 0 (torScalarOp (I := I) f)

  pdo_torMomOp {n : ℕ} {I : Type} [Fintype I]
    {b : Budget} {v : Hy (V n → V n)} (hv : TorCoeff b 1 v) :
    TorPDO b 1 1 (torMomOp (I := I) v)

  comm_scalar {n : ℕ} {I J : Type} [Fintype I] [Fintype J]
    {b : Budget} {A : Hy ℝ} {m : ℝ} {T : Hy (MatOp (Λ n × I) (Λ n × J))}
    (h : TorPDO b A m T) {f : Hy (V n → ℂ)} (hf : TorCoeff b 1 f) :
    TorPDO b A (m - 1) (torScalarOp f ⊚ T - T ⊚ torScalarOp f)

  comm_mom {n : ℕ} {I J : Type} [Fintype I] [Fintype J]
    {b : Budget} {A : Hy ℝ} {m : ℝ} {T : Hy (MatOp (Λ n × I) (Λ n × J))}
    (h : TorPDO b A m T) {v : Hy (V n → V n)} (hv : TorCoeff b 1 v) :
    TorPDO b A m (torMomOp v ⊚ T - T ⊚ torMomOp v)

  mono_budget {n : ℕ} {I J : Type} [Fintype I] [Fintype J]
    {b : Budget} {A : Hy ℝ} {m : ℝ} {T : Hy (MatOp (Λ n × I) (Λ n × J))}
    (h : TorPDO b A m T) {c : Budget} (hb : b ≤ c) : TorPDO c A m T

  /-- Product expansion on exact symbols (any difference operator smoothing is OK). -/
  product {n : ℕ} {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {b : Budget} {A B : Hy ℝ} {m l : ℝ}
    {a : Hy (MSym n J K)} {g : Hy (MSym n I J)} {c : Hy (MSym n I K)}
    (ha : TorSymbol b A m a) (hg : TorSymbol b B l g)
    (hc : TorSymbol b (A * B) (m + l) c)
    (he : ∀ r : ℝ, TorOrd b (A * B) r (torLeft c - torLeft a ⊚ torLeft g)) :
    TorSymbol b (A * B) (m + l - 2)
      (fun z => c z - a z * g z + Complex.I • (∑ i, pξ i a z * px i g z))

  adjoint {n : ℕ} {I J : Type} [Fintype I] [Fintype J]
    {b : Budget} {A : Hy ℝ} {m : ℝ} {a : Hy (MSym n I J)} {c : Hy (MSym n J I)}
    (ha : TorSymbol b A m a) (hc : TorSymbol b A m c)
    (he : Ev (torLeft c = (torLeft a)†)) :
    TorSymbol b A (m - 1) (fun z => c z - (a z)ᴴ)

namespace TorPDO
export TorAPI (order comm_scalar comm_mom mono_budget)
end TorPDO

namespace TorCoeff
export TorAPI (pdo_torScalarOp pdo_torMomOp)
end TorCoeff

namespace TorSymbol
export TorAPI (pdo product adjoint)
end TorSymbol

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
