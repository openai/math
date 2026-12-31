module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Marks
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.StateSystem
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionRanked
public import OAI.NumberTheory.Langlands.Jensen.TameDefs
import OAI.NumberTheory.Langlands.BLine.LineBasic

/-!
# Paint: uniform estimates

Interface for continuous extension and uniformity of paint
(shear lattices) in arithmetic coordinates. Uniformity in the
parameter metric, even for evaluated lattices, is used twice:
for transport of Jensen, and (with an estimate for nearby
blurred frames) for initial verification of Jensen.

This file has the statements, as an API class.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

open Filter BLine
open scoped Topology

variable {p : ℕ} [Fact p.Prime] {R : Arith} {v : R.Place}

namespace Request

variable (r : Request p)

/-- Two-sided scalar bound (for the request itself, not blurs). -/
def fee : ℝ := r.a * r.cost

/-- Value (total, not normalizing by rank). -/
def value : ℝ := r.a * (r.r * r.X.rank + r.s * r.Y.rank)

def mean : ℝ := r.value / r.block.rank

lemma fee_nonneg (h : r.f.Clean) : 0 ≤ r.fee :=
  mul_nonneg r.a.prop.le (cost_nonneg h)

end Request

namespace ReelCase

variable (d : ReelCase p v) (r : Request p)

/-- Properties of the paint itself. -/
structure PaintFacts : Prop where
  paint_eq {x} : x ∈ r.f.blue → d.paint r x = d.dry r x
  bound {x} : x ∈ r.f.valid →
    d.paint r x ∈ Set.Icc (shift 0 (-r.fee)) (shift 0 r.fee)
  rank {x} : x ∈ r.f.valid → rk (d.paint r x) = r.value
  value (e : v.Eval) {x} : x ∈ r.f.valid → e.value (d.paint r x) = r.value

variable [LMS.RevalueAPI.{0}]

/-- Point given by a lattice on the request row. -/
abbrev pt (pos : 0 < (d.base r).rank) (e : v.Eval) (y : v.Lat (d.base r)) :
    e.system (d.row r pos) :=
  e.pt y

/-- Evaluated family on classical points. -/
abbrev trace (pos : 0 < (d.base r).rank) (e : v.Eval) (z : Ground p) :
    e.system (d.row r pos) :=
  d.pt r pos e (d.stroke r z)

/-- Two lattices close globally and on every evaluation. -/
structure Near (ε : ℝ) (x y : v.Lat (d.base r)) : Prop where
  le : dist x y ≤ ε
  eval (pos : 0 < (d.base r).rank) (e : v.Eval) :
    dist (d.pt r pos e x) (d.pt r pos e y) ≤ ε

/-- Test a proposed radius `δ` for an accuracy `ε`. -/
structure Works (ε δ : ℝ) : Prop where
  paint {x y} (hx : x ∈ r.f.valid) (hy : y ∈ r.f.valid) :
    r.f.sep x y ≤ δ → d.Near r ε (d.paint r x) (d.paint r y)
  blur {z : Ground p} (hz : r.f.obs z ∈ r.f.valid) {t : ℝ} (ht : t ≤ δ) {F} :
    F ∈ r.blur t z → d.Near r ε (d.imprint r.a F r.blurCost) (d.stroke r z)

end ReelCase

/-- Test a radius simultaneously for any archive. -/
def Request.Uniform [LMS.RevalueAPI.{0}] (r : Request p) (ε δ : ℝ) : Prop :=
  ∀ ⦃R : Arith⦄ [R.Complete] ⦃v : R.Place⦄ ⦃d : ReelCase p v⦄,
    d.Valid → d.Works r ε δ

/-- API for shear continuity at arithmetic scales, including uniformity over evaluations. -/
class PaintAPI : Prop where
  facts {p : ℕ} [Fact (Nat.Prime p)] {R : Arith} [R.Complete] {v : R.Place}
    {d : ReelCase p v} (hd : d.Valid)
    {r : Request p} (hr : r.f.Clean) (pos : 0 < r.block.rank) :
    d.PaintFacts r
  uniform [LMS.RevalueAPI.{0}] {p : ℕ} [Fact (Nat.Prime p)]
    {r : Request p} (hr : r.f.Clean) (pos : 0 < r.block.rank) :
    ∀ ε, 0 < ε → ∃ δ > 0, r.Uniform ε δ
  tame [LMS.RevalueAPI.{0}] {p : ℕ} [Fact (Nat.Prime p)] {R : Arith} [R.Complete] {v : R.Place}
    {d : ReelCase p v} (hd : d.Valid)
    {S : StudyOf p} {U : Region p} {r : Request p} (h : r.Good S U) (hU : IsOpen U)
    (pos : 0 < (d.base r).rank) (e : v.Eval) :
    Jensen.TameOn U (d.trace r pos e)

variable {S : StudyOf p} {U : Region p} {r : Request p}

namespace Request

variable [LMS.RevalueAPI.{0}]

lemma Good.equi (h : r.Good S U) (hU : IsOpen U) {ε δ : ℝ}
    (hδ : 0 < δ) (u : r.Uniform ε δ)
    {z} (hz : pt z ∈ U) :
    ∀ᶠ y in 𝓝 z, ∀ ⦃R : Arith⦄ [R.Complete] ⦃v : R.Place⦄ ⦃d : ReelCase p v⦄,
      d.Valid → d.Near r ε (d.stroke r y) (d.stroke r z) := by
  filter_upwards [continuous_pt.continuousAt.eventually (hU.eventually_mem hz),
    h.info.continuous hz δ hδ] with y hy hy'
  exact fun _ _ _ _ hd => (u hd).paint (h.info.valid hy) (h.info.valid hz) hy'

variable [PaintAPI]

lemma Good.uniform (h : r.Good S U) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, r.Uniform ε δ :=
  PaintAPI.uniform h.info.toClean h.rank_pos ε hε

lemma Good.equicontinuous (h : r.Good S U) (hU : IsOpen U)
    {z} (hz : pt z ∈ U) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 z, ∀ ⦃R : Arith⦄ [R.Complete] ⦃v : R.Place⦄ ⦃d : ReelCase p v⦄,
      d.Valid → d.Near r ε (d.stroke r y) (d.stroke r z) := by
  obtain ⟨δ, hδ, u⟩ := h.uniform ε hε
  exact h.equi hU hδ u hz

end Request

namespace ReelCase

variable {d : ReelCase p v}

lemma pt_mem [LMS.RevalueAPI.{0}] {pos : 0 < (d.base r).rank} (e : v.Eval) {a b : ℝ} {x}
    (h : x ∈ Set.Icc (shift 0 a) (shift 0 b)) :
    d.pt r pos e x ∈ Set.Icc (shift 0 a) (shift 0 b) := by
  constructor
  · simpa [e.pt_shift] using e.pt_mono (A := d.row r pos) h.1
  · simpa [e.pt_shift] using e.pt_mono (A := d.row r pos) h.2

namespace Valid

variable [PaintAPI] [R.Complete] (hd : d.Valid) (h : r.Good S U)

include hd h

lemma paintFacts : d.PaintFacts r :=
  PaintAPI.facts hd h.info.toClean h.rank_pos

variable {z : Ground p}

lemma stroke_bound (hz : BLine.pt z ∈ U) :
    d.stroke r z ∈ Set.Icc (shift 0 (-r.fee)) (shift 0 r.fee) :=
  (hd.paintFacts h).bound (h.info.valid hz)

lemma stroke_value (e : v.Eval) (hz : BLine.pt z ∈ U) :
    e.value (d.stroke r z) = r.value :=
  (hd.paintFacts h).value e (h.info.valid hz)

lemma stroke_rank (hz : BLine.pt z ∈ U) :
    rk (d.stroke r z) = r.value :=
  (hd.paintFacts h).rank (h.info.valid hz)

variable [LMS.RevalueAPI.{0}]

lemma stroke_continuous (hU : IsOpen U) (hz : BLine.pt z ∈ U) :
    ContinuousAt (d.stroke r) z := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [h.equicontinuous hU hz _ (half_pos hε)] with y hy
  exact (hy hd).le.trans_lt (half_lt_self hε)

variable (pos : 0 < (d.base r).rank) (e : v.Eval)

lemma trace_bound (hz : BLine.pt z ∈ U) :
    d.trace r pos e z ∈ Set.Icc (shift 0 (-r.fee)) (shift 0 r.fee) :=
  pt_mem e (hd.stroke_bound h hz)

lemma trace_rank (hz : BLine.pt z ∈ U) :
    rk (d.trace r pos e z) = r.mean := by
  rw [ReelCase.trace, pt, e.rank_pt, hd.stroke_value h e hz, Request.mean]
  congr 1
  exact hd.law.rank_eq r.a _

lemma trace_tame (hU : IsOpen U) : Jensen.TameOn U (d.trace r pos e) :=
  PaintAPI.tame hd h hU pos e

lemma trace_continuous (hU : IsOpen U) (hz : BLine.pt z ∈ U) :
    ContinuousAt (d.trace r pos e) z := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [h.equicontinuous hU hz _ (half_pos hε)] with y hy
  exact ((hy hd).eval pos e).trans_lt (half_lt_self hε)

end Valid

end ReelCase

/-- Literal generators at a single prime and evaluation. -/
def ReelCase.generators [LMS.RevalueAPI.{0}] (d : ReelCase p v) (e : v.Eval)
    (S : StudyOf p) (U : Region p) : Rack.Gens e.system (Ground p) :=
  d.gens S U e.system (fun _ => e.pt)

/-- Marking of a base by literal generators (type definitionally `Marking B`). -/
def Archive.marking [LMS.RevalueAPI.{0}] {B : Base} (A : Archive B)
    (p : Nat.Primes) (e : (B.prime p).Eval) (S : StudyOf p) (U : Region p) :
    Rack.Gens e.system (Ground p) :=
  (A p).generators e S U

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel
