module

public import OAI.MeasureTheory.Langlands.MapOrZero
public import OAI.NumberTheory.Langlands.FundamentalCurve.WindowEquiv
public import OAI.NumberTheory.Langlands.FundamentalCurve.Area
import OAI.NumberTheory.Langlands.FundamentalCurve.TensorDerivative
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Coprime

/-!
Trace identification for a pair of calibrated realizations matched by
a coherent equivalence.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Area

open MeasureTheory.Langlands

open ArithmeticIntersections Arith _root_.MeasureTheory Set _root_.Topology
open scoped Ac

variable {R R' S S' : Arith} [SlopeTensor S] [SlopeTensor S']

public section

/-- Weight-efficient gauges with prescribed lower depth. -/
@[expose] def Funded (i : Map R S) (v : S.Place) : Prop :=
  ∀ s t : ℝ, 0 < s → s < t → ∃ g : Gauge R,
    (∀ e : v.Eval, g.B.rank * s ≤ e.trace (i.c g.U.quot) s) ∧
    R.deg g.U.quot / v.weight ≤ t * g.B.rank

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X]

/-- Realizations calibrated on both sides; two places of equal weight with
a common locus and law; matching initial point ranks. We suppose lengths
descend on the right; on the left it will follow. -/
structure Couple (F : TFun R.C R'.C) (i : Map R S) (j : Map R' S')
    (v : S.Place) (w : S'.Place) (p : v.Eval → X) (q : w.Eval → X) : Prop where
  equiv : WindowEquiv F
  left : Funded i v
  right : Funded j w
  weight : w.weight = v.weight
  cp : Continuous p
  cq : Continuous q
  onto : range p = range q
  law : mapOrZero p v.law = mapOrZero q w.law
  match_pt {e e'} : p e = q e' → ∀ Y,
    e'.slope (j.c (F Y)) 0 = e.slope (i.c Y) 0
  descent {e e'} : q e = q e' → ∀ Y t,
    e.trace (j.c Y) t = e'.trace (j.c Y) t

end

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    {F : TFun R.C R'.C} {i : Map R S} {v : S.Place}

def Funded.model (h : Funded i v) (μ : Measure X) {k} (hk : v.weight = k)
    (e : X → v.Eval)
    (law : ∀ Y t, Continuous (fun x => (e x).trace (i.c Y) t) ∧
      ∫ x, (e x).trace (i.c Y) t ∂μ = ∫ b, b.trace (i.c Y) t ∂v.law) :
    Model R S μ k where
  i := .ofTMap i.toTMap i.rank_eq
  v := v
  e := e
  cont Y t := (law Y t).1
  tight s t hs hst := by
    obtain ⟨g,hg,hb⟩ := h s t hs hst
    exact ⟨g, fun x => hg _, hk ▸ hb⟩
  budget g t := by
    change ∫ x, (e x).trace (i.c _) t ∂μ ≤ _
    rw [(law _ t).2, ← hk, le_div_iff₀' v.weight_pos]
    have : IsTorsion (i.c g.U.quot) :=
      ⟨(i.g.map_isZero (IsTorsion.zero (X := g.U.quot))).of_iso (i.fiber.app _)⟩
    simpa [deg_reduce_trace, i.deg_eq] using v.deg_reduce_le_deg 0 t (i.c g.U.quot)

def Backdrop.pre (i : Backdrop R' S) (h : WindowEquiv F) : Backdrop R S where
  c := F.toAF.seq i.c
  exactC := h.equiv.exact.seq i.exactC
  tensor e X Y x :=
    (e.slope_iso (i.c.iso (F.mul X Y).symm) x).trans (i.tensor ..)
  rank e B x := (i.rank e (h.pushBundle B) x).trans (h.rank_pushBundle _)

def Model.pre {μ : Measure X} {k} (M : Model R' S μ k) (h : WindowEquiv F) :
    Model R S μ k where
  i := M.i.pre h
  v := M.v
  e := M.e
  cont Y t := M.cont (F Y) t
  tight s t hs hst := by
    obtain ⟨g,hg,hb⟩ := M.tight s t hs hst
    let a := h.symm.pushGauge g
    have rank : a.B.rank = g.B.rank := h.symm.rank_pushBundle _
    let r : IsoA (F a.U.quot) g.U.quot :=
      (F.iso (h.symm.quot g).symm).trans (h.ε _)
    refine ⟨a, fun x => ?_, ?_⟩
    · change _ ≤ (M.e x).trace (M.i.c (F a.U.quot)) s
      rw [rank, (M.e x).trace_iso (M.i.c.iso r)]
      exact hg x
    · rw [rank, ← h.degree, R'.deg_iso r]
      exact hb
  budget g t := by
    change ∫ x, (M.e x).trace (M.i.c (F g.U.quot)) t ∂μ ≤ _
    rw [← h.degree, R'.deg_iso (h.quot g)]
    simp_rw [Place.Eval.trace_iso _ (M.i.c.iso (h.quot g))]
    exact M.budget _ _

namespace Couple

variable [T2Space X] [BorelSpace X]
    {j : Map R' S'} {w : S'.Place} {p : v.Eval → X} {q : w.Eval → X}
    (h : Couple F i j v w p q)

include h

omit [SlopeTensor S] [SlopeTensor S'] [T2Space X] [BorelSpace X] in
private theorem exists_select : ∃ a : v.Eval → w.Eval, ∀ e, p e = q (a e) := by
  suffices ∀ e, ∃ x, p e = q x from Classical.skolem.mp this
  intro e
  have : p e ∈ range q := h.onto ▸ mem_range_self _
  exact ⟨_, this.choose_spec.symm⟩

omit [SlopeTensor S] [SlopeTensor S'] in
private theorem select_law {a : v.Eval → w.Eval} (ha : ∀ e, p e = q (a e)) (Y t) :
    Continuous (fun e => (a e).trace (j.c Y) t) ∧
      ∫ e, (a e).trace (j.c Y) t ∂v.law = ∫ e, e.trace (j.c Y) t ∂w.law := by
  let P (e) : range q := ⟨p e, a e, (ha e).symm⟩
  let Q := rangeFactorization q
  have cP : Continuous P := h.cp.subtype_mk _
  have cQ : Continuous Q := h.cq.subtype_mk _
  have map : v.law.map P = w.law.map Q := by
    apply (MeasurableEmbedding.subtype_coe (isCompact_range h.cq).isClosed.measurableSet).map_injective
    rw [Measure.map_map measurable_subtype_coe cP.measurable,
        Measure.map_map measurable_subtype_coe cQ.measurable]
    have law := h.law
    rw [mapOrZero_eq_map h.cp.aemeasurable, mapOrZero_eq_map h.cq.aemeasurable] at law
    exact law
  let f (x : range q) := x.prop.choose.trace (j.c Y) t
  have hp (e) : (a e).trace (j.c Y) t = f (P e) :=
    h.descent ((ha e).symm.trans (P e).prop.choose_spec.symm) Y t
  have hq (e : w.Eval) : e.trace (j.c Y) t = f (Q e) :=
    h.descent (Q e).prop.choose_spec.symm Y t
  have cf : Continuous f := by
    apply (cQ.isClosedMap.isQuotientMap cQ rangeFactorization_surjective).continuous_iff.mpr
    exact (Place.Eval.continuous_trace ..).congr hq
  refine ⟨(cf.comp cP).congr (fun e => (hp e).symm), ?_⟩
  simp_rw [hp, hq]
  rw [← integral_map cP.measurable.aemeasurable cf.aestronglyMeasurable,
      ← integral_map cQ.measurable.aemeasurable cf.aestronglyMeasurable, map]

public theorem trace {e e'} (he : p e = q e') (Y t) :
    e'.trace (j.c (F Y)) t = e.trace (i.c Y) t := by
  obtain ⟨a,ha⟩ := h.exists_select
  let M := h.left.model v.law rfl id (fun Y t => ⟨Place.Eval.continuous_trace ..,rfl⟩)
  let N := (h.right.model v.law h.weight a (h.select_law ha)).pre h.equiv
  exact (h.descent (he.symm.trans (ha e)) _ _).trans
    (M.trace_eq N (fun e => h.match_pt (ha e)) Y e t)

public theorem total (Y) : w.total (j.c (F Y)) = v.total (i.c Y) := by
  obtain ⟨a,ha⟩ := h.exists_select
  refine iSup_congr fun t => ?_
  rw [deg_reduce_trace, deg_reduce_trace, h.weight,
      ← (h.select_law ha _ _).2]
  simp_rw [fun e => h.trace (ha e)]

end Couple
end OAI.NumberTheory.Langlands.FundamentalCurve.Area
