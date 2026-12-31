module

public import OAI.NumberTheory.Langlands.ED.Mix.WindowCut
public import OAI.NumberTheory.Langlands.ED.Mix.Forecast
public import OAI.NumberTheory.Langlands.AF.Generates
public import Mathlib.Topology.Semicontinuity.Basic
import OAI.NumberTheory.Langlands.ED.Mix.Cylinder.CylinderPerturb
import OAI.NumberTheory.Langlands.ED.Mix.ElevationForecast
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.IntervalBundle

/-!
# Reduction to move/jet estimates on vertical wires

Given estimates on the lifted window bounds, for `crosscut` constructed
out of two arbitrary wire cuts, obtain them for all cylinder intersections.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Mix

open ArithmeticIntersections Arith

variable {R S : Arith} {W : Ac.{0}} [Tensor W]
  {F : TFun W R.B} {H : TFun W S.B}

/-- Static inputs on two wire cuts. -/
structure FieldTest (F : TFun W R.B) (H : TFun W S.B) where
  C : W
  P : W
  Y : S.Bundle
  x : (F.bundle C).Cut
  a : ((F.bundle C).tensor (F.bundle P)).Cut
  b : ((H.bundle P).tensor Y).Cut

namespace FieldTest
variable (T : FieldTest F H) {m : AddMap R S}

def top (M : m.Mover F H) : Patch S where
  V := ((m.bundle (F.bundle T.C)).tensor (H.bundle T.P)).tensor T.Y
  u := crosscut (m.g.sub T.x) (carry M _ T.P T.a) T.b

def low (M : m.Mover F H) : (T.top M).V.Cut :=
  fringe (m.g.sub T.x) (H.bundle T.P).gen T.Y.gen

def Fits (M : m.Mover F H) : Prop :=
  T.low M ≤ (T.top M).u

def Budget (M : m.Mover F H) :=
  IntervalBudget (T.top M).V (T.low M) (T.top M).u

end FieldTest

private def Tariff.rate {G : Type} (t : Tariff) (z : TimeGroup G) := t.total 1 z.scale 0

variable {G : Type} [TopologicalSpace G]

private theorem Tariff.continuous_rate (t : Tariff) : Continuous (t.rate (G := G)) := by
  have := TimeGroup.continuous_scale (G := G)
  unfold rate total
  fun_prop

namespace Forecast

variable {m : TimeGroup G → AddMap R S} {M : ∀ z, (m z).Mover F H}
  (pt : ∀ z, Priced (M z) 1 z.scale 0)
  (D : Cylinder F H)

include pt

omit [TopologicalSpace G] in
private theorem build (fr : D.Framed) :
    ∃ (T : FieldTest F H) (t : Tariff),
      (∀ z, Elevates (D.patch (M z)) _ (T.low (M z)) (T.top (M z)).u t.size (t.rate z)) ∧
      (∀ {n : AddMap R S} {N : n.Mover F H} {u v p}, Priced N u v p →
        Elevates (D.patch N) _ (T.low N) (T.top N).u (u * t.size) (t.total u v p)) := by
  obtain ⟨C,k⟩ := fr
  obtain ⟨V,a,b,ha,hb⟩ := (Bundle.interval_iff ..).mp k
  let w : WindowSpan (F.bundle C) D.X := ⟨V,a,b,ha,hb⟩
  refine ⟨⟨C, D.P, D.Y, w.q.lo, D.above w, D.B⟩, D.tariff w, fun z => ?_,
    fun h => D.window_lift w h⟩
  simpa only [one_mul] using! D.window_lift w (pt z)

variable {c : Bool} (gen : F.FormGenerates c)
include gen

theorem usc_reduce
    (wire : ∀ T : FieldTest F H, UpperSemicontinuous (fun z => (T.top (M z)).d)) :
    UpperSemicontinuous (fun z => (D.patch (M z)).d) := by
  refine usc_approx (D.continuous_factor.comp TimeGroup.continuous_scale) fun ε he => ?_
  obtain ⟨D',fr,near⟩ := D.approx gen he
  obtain ⟨T,t,e,_⟩ := build pt D' fr
  exact ⟨_, Elevates.usc e t.continuous_rate (wire T),
    fun z => near (pt z).affine (pt z).valid⟩

variable [Group G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {n : AddMap R S} {N : n.Mover F H} {g : Profile G} {l P : ℝ}
  (sl : Priced N (l * g.mass) (l * g.moment) P)
include sl

private theorem run {ε} (he : 0 < ε) :
    ∃ (X : TimeGroup G → Patch S) (Y : Patch S) (T : FieldTest F H) (t : Tariff),
      (∀ z, Elevates (X z) _ (T.low (M z)) (T.top (M z)).u t.size (t.rate z)) ∧
      Elevates Y _ (T.low N) (T.top N).u (l*g.mass*t.size) (t.size*P + l*income g t.rate) ∧
      (∀ z, (D.patch (M z)).Near (X z) (D.factor z.scale * ε)) ∧
      (D.patch N).Near Y (D.factor (l*g.moment)*ε) := by
  obtain ⟨D',fr,near⟩ := D.approx gen he
  obtain ⟨T,t,e,k⟩ := build pt D' fr
  refine ⟨_, _, T, t, e, ?_, fun z => near (pt z).affine (pt z).valid, near sl.affine sl.valid⟩
  have ht : t.rate (G := G) = (fun z => t.slope * z.scale + t.base) := by
    funext; simp [Tariff.rate, Tariff.total]
  have hc : Continuous (fun z : TimeGroup G => t.slope * z.scale) :=
    continuous_const.mul TimeGroup.continuous_scale
  rw [ht, income_add _ hc continuous_const, income_const, income_mul, income_scale, mul_add,
    mul_left_comm l t.slope, mul_left_comm l t.base]
  exact k sl

theorem exact_reduce
    (wire : ∀ T : FieldTest F H, T.Fits N →
      Exact g l P (fun z => T.top (M z)) (T.top N)) :
    Exact g l P (fun z => D.patch (M z)) (D.patch N) := by
  refine Exact.approx (D.continuous_factor.comp TimeGroup.continuous_scale)
    (D.factor (l*g.moment)) fun ε he => ?_
  obtain ⟨X,Y,T,t,e,k,near⟩ := run pt D gen sl he
  exact ⟨X,Y, Exact.elevated e t.continuous_rate k (wire T k.le), near⟩

theorem cost_reduce {k : TimeGroup G → ℝ} {p : ℝ}
    (wire : ∀ T : FieldTest F H, T.Fits N →
      ∀ {h : ℝ} {f : TimeGroup G → ℝ}, 0 ≤ h → Continuous f →
        (∀ z ∈ tsupport g, T.Budget (M z) (k z) h (f z)) →
        (T.top N).rank ≤ l*g.mass*h ∧
        (T.top N).d ≤ ↑(h*P + l*income g f + p*(l*g.mass*h - (T.top N).rank))) :
    Cost g l P k p (fun z => D.patch (M z)) (D.patch N) := by
  refine Cost.approx (D.continuous_factor.comp TimeGroup.continuous_scale)
    (D.factor (l*g.moment)) fun ε he => ?_
  obtain ⟨X,Y,T,t,e,k,near⟩ := run pt D gen sl he
  exact ⟨X,Y, Cost.elevated e t.continuous_rate k (wire T k.le), near⟩

end Forecast
end OAI.NumberTheory.Langlands.ED.Mix
