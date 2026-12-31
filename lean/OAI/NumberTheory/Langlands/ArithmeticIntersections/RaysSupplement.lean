module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.RaysProblem
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.QOldTits
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LocalSections
public import OAI.NumberTheory.Langlands.LMS.Tits
public import Mathlib.MeasureTheory.Measure.GiryMonad
import OAI.NumberTheory.Langlands.LMS.JointDisplacement
import OAI.NumberTheory.Langlands.LMS.Bend
import OAI.NumberTheory.Langlands.LMS.PullMore
import OAI.NumberTheory.Langlands.Dilational
import OAI.NumberTheory.Langlands.LMS.Rel
import OAI.NumberTheory.Langlands.LMS.Solar.RayRelation
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SolarTitsAPI
import OAI.NumberTheory.Langlands.CAT0Ray
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.SolarMap
import OAI.NumberTheory.Langlands.LMS.Centered

/-!
## Supplements to relative realization
-/

noncomputable section

namespace OAI.NumberTheory.Langlands
open LMS _root_.Filter MeasureTheory _root_.Topology

section General

variable {C : Ac.{0}} [Tensor C] [Rows C] {S : LMS C}

public theorem ArithmeticIntersections.tits_ratio (t : S.TitsSystem) {A} (x y : t.space A) : Tendsto
    (fun r => dist (t.solar (dilate r x)) (t.solar (dilate r y)) / r)
    atTop (𝓝 (dist x y)) := by
  simp only [t.eval]
  rw [← t.iso.dist_eq x y]
  exact (t.iso x).tendsto_ratio (t.iso y) 0 0

/-- Realize a specialization ray in any Tits system. -/
public theorem ArithmeticIntersections.solar_tits [JTheory.{0}] {G : LMS C} [G.Cone] (s : G.Solar S)
    (t : S.TitsSystem) {A} (x : G A) :
    ∃ y : t.space A, ∀ r, t.solar (dilate r y) = s (dilate r x) := by
  obtain ⟨y, hy⟩ := t.iso.surjective (s.dir x)
  refine ⟨y, fun r => ?_⟩
  rw [t.eval, hy, s.laws.dir_ray]

@[expose] public def ArithmeticIntersections.tits_samples
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L : Ω → LMS C} [∀ i, (L i).Pure]
    {d : S.Disintegration μ L}
    {t : S.TitsSystem} {k : ∀ i, (L i).TitsSystem}
    (D : TitsDisintegration d t k) : RaySamples t.space where
  Ω := Ω
  μ := μ
  fiber i := (k i).space
  pure i := (k i).pure inferInstance
  d := D.toDisintegration


namespace ArithmeticIntersections.RaysProblem.Realization

private def chain {G U : LMS C} (a : G.Solar S) (e : S.Embedding U) :
    G.Solar U where
  toFun x := e (a x)
  dist_zero x := (e.dist_zero _).trans (a.dist_zero x)
  dist_le x y := (e.dist_map ..).le.trans (a.dist_le x y)
  map_shift := by intros; rw [a.map_shift, e.map_shift]
  map_act := by intros; rw [a.map_act, e.map_act]
  map_sum := by intros; rw [a.map_sum, e.map_sum]
  map_mul := by intros; rw [a.map_mul, e.map_mul]

private theorem lift [JTheory.{0}] {G : LMS C} [G.Cone] (t : S.TitsSystem) (a : G.Solar S)
    (h : ∀ {A} (x y : G A), Tendsto (fun r => dist (a (dilate r x)) (a (dilate r y)) / r)
      atTop (𝓝 (dist x y))) :
    ∃ e : G.Embedding t.space,
      ∀ A (x : G A) r, 0 ≤ r → a (dilate r x) = t.solar (dilate r (e x)) := by
  let d : S.Rel S :=
    ⟨(· = ·), fun _ => rfl, by intros; congr 1,
      by intros; congr 1, by intros; congr 1, by intros; congr 1⟩
  have hd : d.Isometric := by rintro _ _ _ _ _ rfl rfl; rfl
  have hi := a.rayRel_isometric t.solar hd h (tits_ratio t)
  have surj {A} (x : G A) : ∃ y, (a.rayRel t.solar d).has x y := by
    obtain ⟨y, hy⟩ := solar_tits a t x
    exact ⟨y, fun r _ => (hy r).symm⟩
  obtain ⟨e, he⟩ := (hi.embedding fun _ gen _ x => gen (surj x)).exists
  refine ⟨e, fun A x => ?_⟩
  obtain ⟨y, hy⟩ := surj x
  rw [he hy]
  exact hy

public theorem common [JTheory.{0}] {G H U : LMS C} [G.Cone] [H.Cone]
    (t : S.TitsSystem) (l : U.Embedding S) (g : G.Solar U) (k : H.Solar S)
    (hg : ∀ {A} (x y : G A), Tendsto (fun r => dist (g (dilate r x)) (g (dilate r y)) / r)
      atTop (𝓝 (dist x y)))
    (hk : ∀ {A} (x y : H A), Tendsto (fun r => dist (k (dilate r x)) (k (dilate r y)) / r)
      atTop (𝓝 (dist x y))) :
    ∃ (a : G.Embedding t.space) (b : H.Embedding t.space),
      ∀ A (x : G A) (y : H A),
        a x = b y ↔ ∀ r, 0 ≤ r →
          l (g (dilate r x)) = k (dilate r y) := by
  obtain ⟨a, ha⟩ := lift t (chain g l) (by
    intro A x y; simp only [chain, l.dist_map]; exact hg x y)
  obtain ⟨b, hb⟩ := lift t k hk
  refine ⟨a, b, fun A x y => ⟨fun e r h => (ha A x r h).trans ?_, fun e => ?_⟩⟩
  · rw [e]
    exact (hb A y r h).symm
  · apply dist_eq_zero.mp
    apply tendsto_nhds_unique (tits_ratio t ..)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with r h
    rw [← ha A x r h, ← hb A y r h]
    symm
    exact div_eq_zero_iff.mpr (.inl (dist_eq_zero.mpr (e r h)))

end ArithmeticIntersections.RaysProblem.Realization

end General

namespace ArithmeticIntersections.RaysProblem.Realization

open Arith

variable [CompletionTheory.{0}] [HaveCanSpec]
  {R S : Arith} [Full R] [BsClosed R] [Full S]
  {G : SG.{0, 0}} {L : LabelCat R.Bs G} [L.Law]
  {I : Type} {v : I → R.Place} {P : RaysProblem L v}
  {m : Map R S}

variable (p : P.Realization m (fun i => (m.place (v i)).canSpec))

/-- Compare all points of `M` and all new generic flags in a common cone.
They become equal iff their specialized rays match via `p.loc`, thus in
particular if in the `gen` relation. This gives the same calculations at
infinity as generically. No need to restrict to basic operations here. -/
public theorem comparisons [JTheory.{0}] (i)
    (t : ((m.place (v i)).system.pull p.F).TitsSystem) :
    ∃ (a : (P.M i).Embedding t.space) (b : (S.generic.pull p.F).Embedding t.space),
      ∀ A (x : P.M i A) (y : S.generic.pull p.F A),
        a x = b y ↔ ∀ r, 0 ≤ r →
          p.loc i (P.sun i (dilate r x)) = (m.place (v i)).canSun (dilate r y) := by
  exact common t (p.loc i) (P.sun i) ((m.place (v i)).canSun.pull p.F)
    (P.ratio i) (fun x y => (m.place (v i)).canSpec.tendsto_ratio x y)

variable [RevalueAPI.{0}] [HaveSections.{0,0}]

/-- Joint laws of sample displacements and displacements under evaluation. -/
public theorem joint (i) [∀ j : (m.place (v i)).Eval, j.system.Pure]
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K : Ω → LMS L.cat} [∀ ω, (K ω).Pure] (d : (P.T i).Disintegration μ K)
    {ι : Type*} {A : ι → Row L.cat}
    (x y : ∀ j, P.T i (A j))
    {s : Set (ι → Measure ℝ)} (hs : MeasurableSet s) :
    let w := m.place (v i)
    let X := {ω | (fun j => displacement (d.rep (x j) ω) (d.rep (y j) ω)) ∈ s}
    let Y := {e | (fun j => displacement (w.sections.rep (p.loc i (x j)) e)
      (w.sections.rep (p.loc i (y j)) e)) ∈ s}
    NullMeasurableSet X μ ∧ NullMeasurableSet Y w.law ∧ μ X = w.law Y := by
  have h : (p.loc i).toGraphRel.Isometric := by
    rintro _ _ _ _ _ rfl rfl
    exact ((p.loc i).dist_map ..).symm
  exact joint_displacement d
    ((m.place (v i)).sections.toDisintegration.bend p.F) h x y
    (fun j => p.loc i (x j)) (fun j => p.loc i (y j)) (fun _ => rfl) (fun _ => rfl) hs

end ArithmeticIntersections.RaysProblem.Realization

namespace ArithmeticIntersections.QProblem.Solution

open Arith

variable [CompletionTheory.{0}]
  {R S : Arith} [Full R] [BsClosed R]
  {G : SG.{0, 0}} {L : LabelCat R.Bs G} [L.Law]
  {I : Type} {v : I → R.Place} {P : QProblem L v}
  {m : Map R S} (p : P.Solution m)

/-- Joint laws of sample displacements and displacements under evaluation. -/
public theorem joint [RevalueAPI.{0}] [HaveSections.{0,0}]
    (i) [∀ j : (m.place (v i)).Eval, j.system.Pure]
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K : Ω → LMS L.cat} [∀ ω, (K ω).Pure] (d : (P.T i).Disintegration μ K)
    {ι : Type*} {A : ι → Row L.cat}
    (x y : ∀ j, P.T i (A j))
    (hx : ∀ j, p.Covers i (x j)) (hy : ∀ j, p.Covers i (y j))
    {s : Set (ι → Measure ℝ)} (hs : MeasurableSet s) :
    let w := m.place (v i)
    let X := {ω | (fun j => displacement (d.rep (x j) ω) (d.rep (y j) ω)) ∈ s}
    let Y := {e | (fun j => displacement (w.sections.rep (p.point i (x j)) e)
      (w.sections.rep (p.point i (y j)) e)) ∈ s}
    NullMeasurableSet X μ ∧ NullMeasurableSet Y w.law ∧ μ X = w.law Y := by
  exact joint_displacement d
    ((m.place (v i)).sections.toDisintegration.bend p.F) (p.isometric i) x y
    (fun j => p.point i (x j)) (fun j => p.point i (y j))
    (fun j => p.has (hx j)) (fun j => p.has (hy j)) hs

public theorem embedding (i) (h : ∀ A (x : P.T i A), p.Covers i x) :
    ∃ e : (P.T i).Embedding ((m.place (v i)).system.pull p.F),
      ∀ A (x : P.T i A) y, e x = y ↔ (p.loc i).has x y := by
  obtain ⟨e, he⟩ := ((p.isometric i).embedding (fun _ g _ x => g (h _ x))).exists
  refine ⟨e, fun A x y => ⟨?_, fun h => he h⟩⟩
  obtain ⟨z, hz⟩ := h A x
  rintro rfl
  rwa [he hz]

variable [HaveCanSpec] [Full S]

/-- Cone at infinity of T and generic of extension embed in same LMS,
coinciding precisely for matching specialization rays. The matching
condition holds on realized requests by definition; on old via `rays_old`. -/
public theorem comparisons [JTheory.{0}] (i)
    (h : ∀ A (x : P.T i A), p.Covers i x)
    (s : (P.T i).TitsSystem)
    (t : ((m.place (v i)).system.pull p.F).TitsSystem) :
    ∃ (a : s.space.Embedding t.space) (b : (S.generic.pull p.F).Embedding t.space),
      ∀ A (x : s.space A) (y : S.generic.pull p.F A),
        a x = b y ↔ ∀ r, 0 ≤ r →
          (p.loc i).has (s.solar (dilate r x)) ((m.place (v i)).canSun (dilate r y)) := by
  obtain ⟨l, hl⟩ := p.embedding i h
  simp only [← hl]
  exact RaysProblem.Realization.common t l s.solar ((m.place (v i)).canSun.pull p.F)
    (tits_ratio s) (fun x y => (m.place (v i)).canSpec.tendsto_ratio x y)

public theorem rays_old (i) {A} (f : (R.generic.pull R.bs.inclR) A) (t : ℝ) :
    (p.loc i).has (P.old i ((v i).canSun (dilate t f)))
      ((m.place (v i)).canSun (dilate t (S.generic.act
        ((L.inclR.seq p.F).bridge _ p.over (RowFun.grade_unique_bdl ..) A).symm
        (m.generic f)))) := by
  rw [← S.generic.act_dilate, ← m.generic.map_dilate]
  rw [(m.place (v i)).canSun.map_act,
    ← m.loc_solar rfl (v i).canSpec (m.place (v i)).canSpec]
  exact p.old i _

end ArithmeticIntersections.QProblem.Solution
end OAI.NumberTheory.Langlands
