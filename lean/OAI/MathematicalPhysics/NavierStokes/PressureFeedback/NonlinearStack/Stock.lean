module

public import OAI.Analysis.AsymptoticField.GaugeSpace.DifferentialLayer.StackedCells
public import OAI.Analysis.AsymptoticField.AnalyticDisc.RestrictedRegularity
public import Mathlib.Analysis.Matrix.Normed
import OAI.Analysis.AsymptoticField.Representatives

/-!
# Gauges for level elimination

Paper III §§RD–RM. `CellLaw` below gives extra structure for
the graded estimates of RD. `CellEst` specifies some
consequent quantitative bounds including a strict linearization estimate
in cell-dependent units.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.GaugeSpace
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.NonlinearStack

open DifferentialLayer Analysis.AsymptoticField
open scoped Matrix.Norms.Elementwise

section

open Filter Topology
variable [Scale]

/-- Mode of variation of a family over the open unit disc. E.g., analytic
dependence, or analytic with Fourier constraints for the final probe. -/
structure Mark (X : Type) where
  ok : (𝓡 → X) → Prop

namespace Mark

variable {X Y : Type} (m : Mark X)

def prod (n : Mark Y) : Mark (X × Y) :=
  ⟨fun f => m.ok (fun t => (f t).1) ∧ n.ok (fun t => (f t).2)⟩

def pi (I : Type) : Mark (I → X) :=
  ⟨fun f => ∀ i, m.ok (fun t => f t i)⟩

def vec : Mark (Vec X) := m.pi _
def mat : Mark (Mat3 X) := m.vec.vec
def state : Mark (State X) := m.vec.prod m
def defo : Mark (Defo X) := m.mat.prod m.mat
def knob : Mark (LayerSplice.Knob X) := m.vec.prod m.state
def disp : Mark (Vec X × Vec X) := m.vec.prod m.vec
def ins : Mark (LayerSplice.Inputs X) := m.defo.prod (m.mat.prod m.knob)
def outs : Mark (LayerSplice.Outputs X) := m.defo.prod (m.mat.prod m.state)

def analytic (X : Type) [NormedAddCommGroup X] [NormedSpace 𝓡 X] : Mark X :=
  ⟨Disc⟩

/-- Stable under linear combinations and sequential pointwise limits
on the open disc. -/
structure Laws [AddCommGroup X] [Module 𝓡 X] [TopologicalSpace X] : Prop where
  zero : m.ok (fun _ => 0)
  add ⦃f g⦄ : m.ok f → m.ok g → m.ok (fun t => f t + g t)
  neg ⦃f⦄ : m.ok f → m.ok (fun t => -f t)
  smul (a : 𝓡) ⦃f⦄ : m.ok f → m.ok (fun t => a • f t)
  limit ⦃f : ℕ → 𝓡 → X⦄ ⦃g⦄ :
    (∀ n, m.ok (f n)) →
    (∀ t : 𝓡, ‖t‖ < 1 → Tendsto (fun n => f n t) atTop (𝓝 (g t))) → m.ok g

/-- Mark preserved by basic cell operators. Includes rational scaling
for convenience (also follows from scalar stability). -/
structure CellOK [CommRing X] [Module 𝓡 X] [Algebra ℚ X] [TopologicalSpace X]
    (c : Cell X) : Prop extends m.Laws where
  one : m.ok (fun _ => 1)
  mul ⦃f g⦄ : m.ok f → m.ok g → m.ok (fun t => f t * g t)
  rat (a : ℚ) ⦃f⦄ : m.ok f → m.ok (fun t => a • f t)
  avg ⦃f⦄ : m.ok f → m.ok (fun t => c.avg (f t))
  prim ⦃f⦄ : m.ok f → m.ok (fun t => c.prim (f t))
  d (i) ⦃f⦄ : m.ok f → m.ok (fun t => c.d i (f t))
  b (i) ⦃f⦄ : m.ok f → m.ok (fun t => c.b i (f t))

end Mark
end

variable {A : Type} [Scale] [NormedCommRing A] [IsUltrametricDist A] [Algebra ℚ A]
  [NormedAlgebra 𝓡 A]

/-- A graded stock suited to analytic calculations. Cf.
`DifferentialLayer` for the basic hypotheses. -/
structure Stock.OK (s : LayerSplice.Stock A) : Prop extends s.Graded where
  radial ⦃a b x r⦄ : (∀ u, r < u → (s.test a b).B x u) → (s.test a b).B x r
  smul ⦃a b⦄ ⦃c : 𝓡⦄ ⦃x p q⦄ :
    ‖c‖ ≤ Real.exp p → (s.test a b).B x q → (s.test a b).B (c • x) (p + q)
  compare (a b c d) : ∃ p, (s.test a b).Cost (s.test c d) id p
  bound ⦃x p⦄ : (s.test 0 0).B x p → ‖x‖ ≤ Real.exp p

/-- Hypotheses on a cell in the stock gauges.
`p` is a price, `g` is a gap exponent. -/
structure CellLaw (s : LayerSplice.Stock A) (c : Cell A) (p g : ℝ) : Prop
    extends c.Good (Gauge.norm A) p g, LayerSplice.GradeCosts s c p g where
  smul_avg (k : 𝓡) (x) : c.avg (k • x) = k • c.avg x
  smul_prim (k : 𝓡) (x) : c.prim (k • x) = k • c.prim x
  smul_d (i) (k : 𝓡) (x) : c.d i (k • x) = k • c.d i x
  smul_b (i) (k : 𝓡) (x) : c.b i (k • x) = k • c.b i x
  smul_dt (k : 𝓡) (x) : c.dt (k • x) = k • c.dt x
  smul_init (k : 𝓡) (x) : c.init (k • x) = k • c.init x

/-- A conservative budget for one-cell estimates. -/
def tax (p : ℝ) := 1000000 * p

variable {s : LayerSplice.Stock A} {c : Cell A} {p g : ℝ}

omit [IsUltrametricDist A] in
theorem Stock.OK.stable_test (ok : (Stock.OK s)) (i j) : (s.test i j).Stable where
  smul a _ _ hx := by
    have h : ‖(a : 𝓡)‖ ≤ Real.exp 0 :=
      (norm_ratCast_col_le a).trans Real.exp_zero.ge
    simpa [Rat.cast_smul_eq_qsmul] using ok.smul h hx

/-- Apply the graded estimates with the default norm as base. -/
theorem CellLaw.bill (l : CellLaw s c p g) (ok : (Stock.OK s)) (large : tax p < g) :
    LayerSplice.Est.Bill s c (Gauge.norm A) p g :=
  { l with
    wide := lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right (by norm_num : (100 : ℝ) ≤ 1000000) l.nn) large
    ok := ok.toGraded
    stable := ok.stable_test
    base_bound := ok.bound }

/-- One-cell estimates used in the solver. In particular:

* Cost bound and gap gain over frozen outputs.
* Strict linearization: linearize differences, with an extra gain on
  the error up to how close we are to the linearization center (and
  limited by gap).
* Depth gain for change in deformation (`dF` gauge).
* Preservation of marks by inputs-to-outputs operators. -/
structure CellEst (s : LayerSplice.Stock A) (c : Cell A) (p g : ℝ) : Prop where
  result_bound ⦃x⦄ : s.ins.B x p → (s.outs c).B (LayerSplice.result c x) (tax p)
  freeze ⦃x⦄ : s.ins.B x p →
    (s.outs c).B (LayerSplice.result c x - LayerSplice.frozen c x) (tax p - g)
  lin_add (F v x y) : LayerSplice.lin c F v (x + y) =
    LayerSplice.lin c F v x + LayerSplice.lin c F v y
  lin_smul (F v) (k : 𝓡) (x) : LayerSplice.lin c F v (k • x) = k • LayerSplice.lin c F v x
  lin_cost ⦃F v⦄ : s.F.B F p → s.v.B v p →
    s.ins.Cost (s.outs c) (LayerSplice.lin c F v) (tax p)
  strict ⦃F m X x y k d⦄ :
    s.ins.B (F, 0, m, X) p → 0 ≤ k → k ≤ g →
    s.ins.B (x - (F, 0, m, X)) (-k) → s.ins.B (y - (F, 0, m, X)) (-k) →
    s.ins.B (x - y) d →
    (s.outs c).B (LayerSplice.result c x - LayerSplice.result c y -
      LayerSplice.lin c F X.1 (x - y)) (d + tax p - k)
  child_change ⦃F v⦄ : s.F.B F p → s.v.B v p →
    s.dF.B (c.child F v - c.parent F) (tax p)
  displ ⦃F v⦄ : s.F.B F p → s.v.B v p →
    s.disp.B (c.displ F v) (tax p)
  displ_lip ⦃F v G w r⦄ :
    s.F.B F p → s.v.B v p → s.F.B G p → s.v.B w p →
    s.F.B (F - G) r → s.v.B (v - w) r →
    s.disp.B (c.displ F v - c.displ G w) (r + tax p)
  push (a b) ⦃v⦄ : s.v.B v p →
    (s.test a b).Cost (s.test a b) (c.push (c.h v)) (tax p)
  lin_mark {m : Mark A} ⦃F v x⦄ :
    m.CellOK c → m.defo.ok F → m.vec.ok v → m.ins.ok x →
    m.outs.ok (fun t => LayerSplice.lin c (F t) (v t) (x t))
  result_mark {m : Mark A} ⦃x⦄ :
    m.CellOK c → m.ins.ok x → (∀ t : 𝓡, ‖t‖ < 1 → s.ins.B (x t) p) →
    m.outs.ok (fun t => LayerSplice.result c (x t))
  frozen_mark {m : Mark A} ⦃x⦄ :
    m.CellOK c → m.ins.ok x → m.outs.ok (fun t => LayerSplice.frozen c (x t))
  displ_mark {m : Mark A} ⦃F v⦄ :
    m.CellOK c → m.defo.ok F → m.vec.ok v →
    (∀ t : 𝓡, ‖t‖ < 1 → s.v.B (v t) p) →
    m.disp.ok (fun t => c.displ (F t) (v t))
  push_mark {m : Mark A} ⦃v f⦄ :
    m.CellOK c → m.vec.ok v → m.ok f →
    (∀ t : 𝓡, ‖t‖ < 1 → s.v.B (v t) p) →
    m.ok (fun t => c.push (c.h (v t)) (f t))

class CellTheory : Prop where
  est {A : Type} [Scale] [NormedCommRing A] [IsUltrametricDist A]
    [CompleteSpace A] [Algebra ℚ A] [NormedAlgebra 𝓡 A]
    {s : LayerSplice.Stock A} {c : Cell A} {p g : ℝ} :
    (Stock.OK s) → CellLaw s c p g → tax p < g → CellEst s c p g

end PressureFeedback.NonlinearStack

end

end OAI.MathematicalPhysics.NavierStokes
