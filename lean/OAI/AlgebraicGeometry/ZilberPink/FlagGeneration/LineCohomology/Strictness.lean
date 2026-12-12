module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.LeibnizRule
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.Growth
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.Duality

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology

/-!
# Strictness, Sound

Bridge to the analytic Wave test. In particular we now have all
dualities and filtered gauges from LaurentComplex.
-/
open _root_.Topology Filter
open scoped Matrix.Norms.Operator
open Matrix LaurentPolynomial
open Polynomial hiding C eval₂
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Transport

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι} {G : Geometry B} {n : Type} [DecidableEq n] [Fintype n]

namespace Line
variable (L : Line G n)
variable {p : B.H.Pt} {Y : Type} [TopologicalSpace Y] (V : View G p Y)

open FiberVariation

def wave (a f : Col n ℂ) : (L.fiberVariation V).Wave where
  a y := L.note V y a
  f y := L.bell V y f
  df y := L.note V y ((L.page p).D f)

namespace Setup
variable {L} {M : G.Choice} (h : L.Setup M)
include h

lemma tuned {a f} (c : (L.page p).Cycle a f) : (L.wave V a f).Tuned where
  agrees := L.note_agrees V _
  agrees_f := L.bell_agrees V _
  hol e := h.hol_note V e _
  derivative e := h.der_bell V e _
  moderate := L.moderate_bell V f
  remainder := by
    simp only [wave, ← map_sub]
    exact h.far_bound V c.minus

lemma logs (s : ¬ Geometry.Edge p) {a f} (c : (L.page p).Cycle a f) :
    (L.wave V a f).Logs :=
  fun _ => h.near_bound V s c.plus

omit h in
lemma high {i a f} (c : (L.page p).At i a f) : (L.wave V a f).High i :=
  fun y => ⟨(L.note_step V).mp c.ha y, (L.bell_step V).mp c.hf y⟩

include V in
lemma strict : (L.page p).Strict := by
  intro i x f hx c
  apply (L.bell_step V).mpr
  apply (h.laws V).strict (h.tuned V c.toCycle) (high V c) _ (L.bounded_bell V hx)
  exact ⟨L.bell_agrees V _, fun e => h.der_bell V e _⟩

lemma sound (p) : (L.page p).Sound := by
  let V := Geometry.fullView h.geom p
  exact {
    toReg := h.reg p
    toPatch := h.patch p
    Q_plus := fun _ _ => Bound.toLaurent _
    Qi_plus := fun _ _ => Bound.toLaurent _
    Q_up := fun i j => up_toLaurent ((h.QDeg p).deg i j)
    Qi_up := fun i j => up_toLaurent ((h.QDeg p).inv i j)
    D_step := fun hx => h.D_step V hx
    step_exact := fun e => h.step_exact V e
    chord_swap := h.chord_swap V
    by_parts := h.by_parts V
    strict := h.strict V }

lemma cl_zero (s : ¬ Geometry.Edge p) {a f} (c : (L.page p).Cycle a f)
    (k : (L.wave V a f).Exact) : (L.page p).cl a = 0 := by
  obtain ⟨γ,g⟩ := k
  obtain ⟨t,e⟩ := (h.laws V).kernel (h.clean V s) (h.tuned V c) (h.logs V s c) g
  let x i := (t i).toLaurent
  have ex : γ = fun y => L.bell V y x := by
    funext y
    rw [bell_eq,e,show evalColumn (V.z y) x = fun i => (t i).eval (V.z y) from
      funext fun _ => laurentEval_poly (V.nz y) _]; rfl
  rw [ex] at g
  have r : a = (L.page p).D x := by
    refine L.note_ext V fun y => ?_
    obtain ⟨b,d,u⟩ := V.branch y
    rw [← u]
    exact (g.derivative d).unique (h.der_bell V d x)
  rw [r]
  exact (h.reg p).cl_D (fun _ => Bound.toLaurent _)
