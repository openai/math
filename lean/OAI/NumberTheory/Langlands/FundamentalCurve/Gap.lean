module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ReadGap
public import OAI.NumberTheory.Langlands.FundamentalCurve.PointBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation
import Mathlib.Tactic.Linarith

/-!
# Specialization gap at a point

`x.spGap A Y Z`: directed gap between specialized cuts. Computed using saturation on
rational cuts; extends by contraction on visible cuts; on other cuts extended via triangle rule.
`x.spDist` symmetric.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} {a : R.C → ℝ} {c : ℝ} {A : R.Bundle} {Y Z : A.Cut}

namespace IsProbe

variable (h : IsProbe a c)
include h

theorem rkSub_sat (hy : A.Rational Y) : rkSub a (A.sat Y) = c * rk Y := by
  have : IsBundle (A.sat Y).quot := hy.isSat.2
  exact (h.rkArrow_short (A.sat Y).short).trans (h.apply_bundle hy.subbundle)

theorem gap_sat_le (hy : A.Rational Y) (hz : A.Rational Z) :
    readGap a (A.sat Y) (A.sat Z) ≤ c * gap Y Z := by
  refine (h.read.gap_triangle _ (A.sat (Y ⊓ Z)) _).trans ?_
  have hi := hy.inf hz
  rw [readGap_of_ge _ ((hi.sat_le_sat hy).mpr inf_le_left),
      readGap_of_le _ ((hi.sat_le_sat hz).mpr inf_le_right), add_zero,
      h.rkSub_sat hy, h.rkSub_sat hi, gap,mul_sub]

end IsProbe

namespace Point

variable (x : Point R)

theorem gap_sat_le (hy : A.Rational Y) (hz : A.Rational Z) :
    readGap x (A.sat Y) (A.sat Z) ≤ gap Y Z := by
  simpa using x.probe.gap_sat_le hy hz

variable (A Y Z)

/-- Specialization gap, extended Lipschitzly. -/
def spGap : ℝ :=
  sInf (insert (gap Y Z) {r | ∃ U V, A.Rational U ∧ A.Rational V ∧
    r = gap Y U + readGap x (A.sat U) (A.sat V) + gap V Z})

theorem le_spGap {r : ℝ} :
    r ≤ x.spGap A Y Z ↔ r ≤ gap Y Z ∧
      ∀ ⦃U V⦄, A.Rational U → A.Rational V →
        r ≤ gap Y U + readGap x (A.sat U) (A.sat V) + gap V Z := by
  unfold spGap
  rw [le_csInf_iff]
  · exact ⟨fun h => ⟨h _ (.inl rfl), fun U V hu hv => h _ (.inr ⟨U,V,hu,hv,rfl⟩)⟩, by
      rintro ⟨le,h⟩ _ (rfl | ⟨U,V,hu,hv,rfl⟩)
      exact le
      exact h hu hv⟩
  · refine ⟨0, ?_⟩
    rintro _ (rfl | ⟨U,V,-,-,rfl⟩)
    · exact gap_nonneg ..
    · exact add_nonneg (add_nonneg (gap_nonneg ..) (x.read.gap_nonneg ..)) (gap_nonneg ..)
  · exact ⟨_,.inl rfl⟩

theorem spGap_nonneg : 0 ≤ x.spGap A Y Z :=
  (x.le_spGap ..).mpr ⟨gap_nonneg ..,fun _ _ _ _ =>
    add_nonneg (add_nonneg (gap_nonneg ..) (x.read.gap_nonneg ..)) (gap_nonneg ..)⟩

theorem spGap_le : x.spGap A Y Z ≤ gap Y Z :=
  ((x.le_spGap ..).mp le_rfl).1

theorem spGap_le_via {U V} (hu : A.Rational U) (hv : A.Rational V) :
    x.spGap A Y Z ≤ gap Y U + readGap x (A.sat U) (A.sat V) + gap V Z :=
  ((x.le_spGap ..).mp le_rfl).2 hu hv

variable {A Y Z} in
theorem spGap_eq (hy : A.Rational Y) (hz : A.Rational Z) :
    x.spGap A Y Z = readGap x (A.sat Y) (A.sat Z) := by
  apply le_antisymm
  · simpa using x.spGap_le_via A Y Z hy hz
  refine (x.le_spGap ..).mpr ⟨x.gap_sat_le hy hz, ?_⟩
  intro U V hu hv
  exact (x.read.gap_triangle _ (A.sat V) _).trans (add_le_add
    ((x.read.gap_triangle _ (A.sat U) _).trans (add_le_add (x.gap_sat_le hy hu) le_rfl))
    (x.gap_sat_le hv hz))

theorem spGap_triangle (W : A.Cut) :
    x.spGap A Y W ≤ x.spGap A Y Z + x.spGap A Z W := by
  rw [← sub_le_iff_le_add, le_spGap]
  constructor
  · rw [sub_le_comm,le_spGap]
    refine ⟨?_,?_⟩
    · linarith only [x.spGap_le A Y W,gap_triangle Y Z W]
    intro U V hu hv
    linarith only [x.spGap_le_via A Y W hu hv,gap_triangle Y Z U]
  · intro U V hu hv
    rw [sub_le_comm,le_spGap]
    constructor
    · linarith only [x.spGap_le_via A Y W hu hv,gap_triangle V Z W]
    intro U' V' hu' hv'
    linarith only [x.spGap_le_via A Y W hu hv', gap_triangle V Z U', x.gap_sat_le hv hu',
      x.read.gap_triangle (A.sat U) (A.sat V) (A.sat V'),
      x.read.gap_triangle (A.sat V) (A.sat U') (A.sat V')]

/-- Symmetrized specialization gap. -/
def spDist : ℝ := x.spGap A Y Z + x.spGap A Z Y

theorem spDist_le : x.spDist A Y Z ≤ dist Y Z :=
  add_le_add (x.spGap_le ..) (x.spGap_le ..)

theorem spGap_le_dist : x.spGap A Y Z ≤ dist Y Z :=
  (x.spGap_le ..).trans (gap_le_rdist ..)

theorem spGap_lipschitz (Y' Z' : A.Cut) :
    dist (x.spGap A Y Z) (x.spGap A Y' Z') ≤ dist Y Y' + dist Z Z' := by
  have h (u v u' v') : x.spGap A u v - x.spGap A u' v' ≤ dist u u' + dist v v' := by
    rw [dist_comm v v']
    linarith only [x.spGap_triangle A u u' v,x.spGap_triangle A u' v' v,
      x.spGap_le_dist A u u',x.spGap_le_dist A v' v]
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨h .., by rw [dist_comm Y,dist_comm Z]; exact h ..⟩

@[fun_prop] theorem continuous_spGap {B : Type*} [TopologicalSpace B] {u v : B → A.Cut}
    (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun b => x.spGap A (u b) (v b)) := by
  refine continuous_iff_continuousAt.mpr fun b => ?_
  refine tendsto_iff_dist_tendsto_zero.mpr ?_
  apply squeeze_zero (fun _ => dist_nonneg) (fun b' => x.spGap_lipschitz A (u b') (v b') (u b) (v b))
  simpa using (tendsto_iff_dist_tendsto_zero.mp (hu.tendsto b)).add
    (tendsto_iff_dist_tendsto_zero.mp (hv.tendsto b))

open Filter Topology

variable {A Y Z}

/-- On visible cuts the gap is also continuous in the point. -/
theorem continuous_spGap_point (hy : A.Visible Y) (hz : A.Visible Z) :
    Continuous (fun x : Point R => x.spGap A Y Z) := by
  refine continuous_iff_continuousAt.mpr fun x => Metric.tendsto_nhds.mpr ?_
  intro ε he
  obtain ⟨u,hu,du⟩ := Metric.mem_closure_iff.mp hy (ε/5) (by linarith)
  obtain ⟨v,hv,dv⟩ := Metric.mem_closure_iff.mp hz (ε/5) (by linarith)
  have c : Continuous (fun y : Point R => y.spGap A u v) := by
    simp_rw [fun y : Point R => (y.spGap_eq hu hv).trans (y.read.gap_eq ..)]
    exact (continuous_apply _).sub (continuous_apply _)
  filter_upwards [Metric.tendsto_nhds.mp (c.tendsto x) (ε/5) (by linarith)] with y d
  exact (dist_triangle4 _ (y.spGap A u v) (x.spGap A u v) _).trans_lt
    (by rw [dist_comm (x.spGap A u v)]; linarith only [du,dv,d,
      x.spGap_lipschitz A Y Z u v,y.spGap_lipschitz A Y Z u v])

theorem spGap_formula (hy : A.Rational Y) (hz : A.Rational Z) :
    x.spGap A Y Z = A.rank - rk Z - x (A.sat Y ⊔ A.sat Z).quot := by
  rw [x.spGap_eq hy hz,x.read.gap_eq]
  congr 1
  have eq := x.read.rkSub_eq (A.sat Z)
  rw [x.probe.rkSub_sat hz,one_mul,x.probe.apply_bundle,one_mul] at eq
  linarith only [eq]

end Point

/-- Equality on visible pairs by continuity. -/
theorem visible_pair {S : Type*} [TopologicalSpace S] [T2Space S] {f g : A.Cut → A.Cut → S}
    (hy : A.Visible Y) (hz : A.Visible Z)
    (cf : Continuous (Function.uncurry f)) (cg : Continuous (Function.uncurry g))
    (e : ∀ u v, A.Rational u → A.Rational v → f u v = g u v) :
    f Y Z = g Y Z := by
  let s := {p | A.Rational p}
  change (Y,Z) ∈ {x | Function.uncurry f x = Function.uncurry g x}
  apply (isClosed_eq cf cg).closure_subset
  have sub : s ×ˢ s ⊆ {x | f x.1 x.2 = g x.1 x.2} := fun _ h => e _ _ h.1 h.2
  apply closure_mono sub
  rw [closure_prod_eq]
  exact ⟨hy,hz⟩

namespace PointFunctor

variable (P : PointFunctor R)

theorem gap_sp (hy : A.Rational Y) (hz : A.Rational Z) :
    gap (P.sp A Y) (P.sp A Z) = P.point.spGap A Y Z := by
  rw [P.point.spGap_eq hy hz, gap_eq]
  exact (gap_read (len P.D) P.rightExact ..).symm

theorem dist_sp (hy : A.Rational Y) (hz : A.Rational Z) :
    dist (P.sp A Y) (P.sp A Z) = P.point.spDist A Y Z :=
  congrArg₂ _ (P.gap_sp hy hz) (P.gap_sp hz hy)

theorem rk_sp (hy : A.Rational Y) :
    rk (P.sp A Y) = rk Y :=
  (rkSub_read (len P.D) P.rightExact _).symm.trans
    ((P.point.probe.rkSub_sat hy).trans (one_mul _))

end PointFunctor

end OAI.NumberTheory.Langlands.FundamentalCurve
