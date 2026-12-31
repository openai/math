module

import OAI.NumberTheory.Langlands.LMS.Basic

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Factory
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.CostAPI
public import OAI.NumberTheory.Langlands.Charts.Volume.Recovery
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.HasBridge.Bridge
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Sym
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Raw.HasPG
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Joint
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.TriAPI

/-!
# Separation construction: interfaces
Pipeline:
1. Start with geometric symmetrization on `Sheet`, jointly calibrated
   via adelic comparison. Produce `Deck` (schedule of symmetrizations
   with controlled transitions).
2. Recover each into a metric system and produce common subsystem.
   Transition inequalities now on projections there (`Route`).
3. Produce Factory by estimating Busemann transitions.

Steps 1–3 turn upstream inputs into a `Factory`, retaining the common
images of small geometric pages.
Each step is isolated in its own interface here.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open Filter MeasureTheory
set_option autoImplicit false

namespace Step

/-- An edge runs in time direction. -/
inductive Edge (w : ℝ) : Step → Step → ℝ → Prop
  | down (n) : Edge w (.geo n) (.loc n) 0
  | up (n) : Edge w (.loc n) (.geo (n+1)) (rate n / w)

theorem Edge.nonneg {w r} {i j} (e : Edge w i j r) (h : 0 ≤ w) : 0 ≤ r := by
  cases e with
  | down => exact le_rfl
  | up => exact div_nonneg (rate_pos _).le h

end Step

section
variable {F B : Type} [Field F] [NumberField F]
variable (s : Assay F B) (p : B → ℕ+) (U : Ultrafilter ℕ+) (v : FinPlace F)

structure Panel where
  sheet : Sheet F
  sym : sheet.Sym s p

/-- A deck is a sequence of panels with controlled projected transitions,
and equipped for geometric purity by the bridge. -/
structure Deck where
  panel : Step → Panel s p
  filter (i) : (panel i).sheet.U = U
  trivial (n) : (panel (.geo n)).sheet.Trivial
  local_abs (n K) : (panel (.loc n)).sheet.abs K = v.toPlace.abv
  local_scale (n K) : (panel (.loc n)).sheet.scale K = Step.rate n / K.val
  bridge (n) : HasBridge (panel (.geo n)).sym.volume
  sticky (i j) {A} (x : s.Page p A) (hx : x.Small) :
    (panel i).sym.val x = (panel j).sym.val x
  price {i j r} (h : Step.Edge v.toPlace.weight i j r)
    {A D} (x : s.Page p A) (hx : x.Small) (π : A.Proj D) :
    (panel j).sym.val (x.proj π) ≤
      (panel i).sym.val (x.proj π) + r * s.unitCost U π

variable {s p}

/-- The fork price in total units. -/
def toll {C : Ac.{0}} [Tensor C] [Rows C] (T : LMS C)
    {A} (x : T A) (π : A.Fork) : ℝ :=
  π.L.dim * rk (T.proj π.same (T.act π.iso x))

structure Route {S : LMS s.fabric.C} (X : Floor s S) : Prop where
  raw : RawGraphs s U v X.T
  pure (n) : (X.T (.geo n)).Pure
  price {i j r} (h : Step.Edge v.toPlace.weight i j r)
    {A} (x : S A) (π : (s.fabric.drop A).Fork) :
    toll (X.T j) (s.fabric.view (X.emb j x)) π ≤
      toll (X.T i) (s.fabric.view (X.emb i x)) π + r * s.cost U π.proj

/-- Common system includes images of all small pages. -/
def Shop (P : Panel s p) (S : LMS s.fabric.C) : Prop :=
  ∃ (R : P.sym.volume.Realization) (e : S.Embedding (s.fabric.pull R.S)),
    ∀ (A : Row s.fabric.C) (x : s.Page p (s.fabric.drop A)), x.Small →
      ∃ y : S A, s.fabric.view (e y) = R.point x

/-- A geometric sheet jointly calibrated at one place; PG included. -/
structure Charged (G : Sheet F) : Prop where
  filter : G.U = U
  trivial : G.Trivial
  pg (K) : (G.raw K).HasPG
  joint (K) (c : ℝ) (hc : 0 < c) :
    ∃ g μ, G.raw K = Raw.ofPrice g ∧ Joint g μ v c hc ∧
      ∀ᵐ q ∂μ.toMeasure, q.MetricLaw (v.toPlace.tariffAt c hc)

end

/-- Stage one: schedule. -/
class ScheduleAPI : Prop where
  deck {F B} [Field F] [NumberField F] {s : Assay F B} {p}
    {U : Ultrafilter ℕ+} {v} (top : U.toFilter ≤ atTop) (P : Panel s p)
    (charge : Charged U v P.sheet) (sticky : P.sym.Sticky) :
    ∃ D : Deck s p U v, D.panel (.geo 0) = P

/-- Stage two: polar recovery and transitions. -/
class RouteAPI : Prop where
  route {F B} [Field F] [NumberField F] {s : Assay F B} {p U v}
    (cost : s.CostLaw U) (D : Deck s p U v) :
    ∃ (S : LMS s.fabric.C) (X : Floor s S), Route U v X ∧ ∀ i, Shop (D.panel i) S

/-- Stage three: flags and Busemann budget. -/
class FlagAPI : Prop where
  factory [DecorKit] {F B} [Field F] [NumberField F] {s : Assay F B} {U v}
    (cost : s.CostLaw U) {S} {X : Floor s S} :
    Route U v X → Nonempty (Factory U v X)

variable {F B : Type} [Field F] [NumberField F]
variable {s : Assay F B} {p : B → ℕ+} (U : Ultrafilter ℕ+) (v : FinPlace F)

theorem build [ScheduleAPI] [RouteAPI] [FlagAPI] [CostAPI] [DecorKit]
    (top : U.toFilter ≤ atTop) (P : Panel s p)
    (charge : Charged U v P.sheet) (sticky : P.sym.Sticky) :
    ∃ (S : LMS s.fabric.C) (X : Floor s S), Nonempty (Factory U v X) ∧ Shop P S := by
  obtain ⟨D,rfl⟩ := ScheduleAPI.deck top P charge sticky
  have c := CostAPI.law s top
  obtain ⟨S,X,r,h⟩ := RouteAPI.route c D
  exact ⟨S,X, FlagAPI.factory c r, h _⟩

section
variable {C : Ac.{0}} [Tensor C] [Rows C] {A D : Row C}

theorem wide_fork (S : LMS C) (h : A.Same D)
    {x x' : S A} {y y' : S D} {z : S h.sum}
    (lo : S.sum h x y' ≤ z) (hi : z ≤ S.sum h x' y) :
    z ⊔ S.sum h x y = S.sum h (S.proj h z) y := by
  obtain ⟨a,e⟩ := S.sum_interval h (le_sup_right (a := z))
    (sup_le hi (S.sum_mono h ((S.sum_le_sum h).mp (lo.trans hi)).1 le_rfl))
  have least : IsLeast {b | ∃ c, z ≤ S.sum h b c} a := by
    refine ⟨⟨y, e ▸ le_sup_left⟩, ?_⟩
    rintro b ⟨c,bound⟩
    have x_le : x ≤ b := ((S.sum_le_sum h).mp (lo.trans bound)).1
    have j : S.sum h a y ≤ S.sum h b (c ⊔ y) :=
      e ▸ sup_le (bound.trans (S.sum_mono h le_rfl le_sup_left)) (S.sum_mono h x_le le_sup_right)
    exact ((S.sum_le_sum h).mp j).1
  have eq : a = S.proj h z := least.unique (Classical.epsilon_spec ⟨_,least⟩)
  rwa [← eq]

end

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
