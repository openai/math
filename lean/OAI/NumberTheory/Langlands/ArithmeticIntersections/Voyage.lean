module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Conductor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.QAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HNSection

/-!
# Arithmetic realization of a conductor, interface for Q:realize
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Arith LMS

section
variable [CompletionTheory.{0}] [HaveCanSpec]
  {C : Ac.{0}} [Tensor C] [Rows C] {I : Type} [Fintype I]
  {T : I → LMS C} {w : I → ℝ}

/-- Arithmetic realization over measured places `u`. -/
structure Voyage (c : Conductor T w) {S : Arith} [Full S] (u : I → S.Place) where
  F : RowFun C S.B
  weight (i) : (u i).weight = w i
  gen : c.G.Embedding (S.generic.pull F)
  loc (i) : (T i).Embedding ((u i).system.pull F)
  sun (i) {A} (x : c.G A) : loc i (c.sun i x) = (u i).canSun (gen x)
  deg (A) : (F.row A).bdl.deg = A.dim * rk (c.k A)
  profit (A) (t) : (F.row A).bdl.degree.profit t ≤ A.dim * gap (c.k A) (shift 0 t)
  cost {A} (h : c.k A = 0) {x : c.G A} {a} (hx : c.q.cap x a) : S.rowCost (gen x) ≤ a

structure Origin (c : Conductor T w) (R : Arith) [Full R] [BsClosed R] where
  r : RowFun R.Bs C
  v : I → R.Place
  weight (i) : (v i).weight = w i
  gen : (R.generic.pull R.bs.inclR).Embedding (c.G.pull r)
  loc (i) : ((v i).system.pull R.bs.inclR).Embedding ((T i).pull r)
  sun (i) {A} (x : R.generic.pull R.bs.inclR A) :
    c.sun i (gen x) = loc i ((v i).canSun x)
  k (A) : c.k (r.row A) = gen (R.hnSection A)
end

class VoyageAPI : Prop where
  voyage [CompletionTheory.{0}] [HaveCanSpec]
    {C : Ac.{0}} [Tensor C] [Rows C] [Rows.Mixable C] [QLinear C]
    {I : Type} [Fintype I] [Nonempty I] {T : I → LMS C} {w : I → ℝ}
    (c : Conductor T w) (hw : ∀ i, 0 < w i) :
    ∃ S : Arith, ∃ _ : Full S, Trimmed S ∧ ∃ u : I → S.Place, Nonempty (Voyage c u)

class VoyageOverAPI : Prop where
  over [CompletionTheory.{0}] [HaveCanSpec]
    {C : Ac.{0}} [Tensor C] [Rows C] [Rows.Mixable C] [QLinear C]
    {I : Type} [Fintype I] [Nonempty I] {T : I → LMS C} {w : I → ℝ} {c : Conductor T w}
    {R : Arith} [Full R] [Trimmed R] [BsClosed R] (hr : R.Abounds) (o : Origin c R) :
    ∃ S : Arith, ∃ _ : Full S, Trimmed S ∧ ∃ m : Map R S, m.Strong ∧
    ∃ f : Voyage c (fun i => m.place (o.v i)),
      Nonempty (TI (o.r.seq f.F).toTFun (R.bs.inclR.seq m.bundleR).toTFun)

end OAI.NumberTheory.Langlands.ArithmeticIntersections
