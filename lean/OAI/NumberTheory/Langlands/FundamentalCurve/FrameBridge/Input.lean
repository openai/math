module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spec.Test
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TwistMover
public import OAI.NumberTheory.Langlands.ED.Landing
public import OAI.NumberTheory.Langlands.TimeMode.ModeAlg
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap

/-!
# Frame specialization: input data

Paper 2, part of the attainment argument.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge

open ArithmeticIntersections Arith ED Spec Filter _root_.MeasureTheory
open scoped Ac Analysis.Langlands.Frobenius Topology

variable {G : Type} [Group G] [TopologicalSpace G]
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {q : TimeMode G} {d : Type} [Fintype d]

/-- Label of coordinates of the `d` columns, relative to a spectator. -/
abbrev Columns (q : TimeMode G) (d V : Type)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] :=
  d → q.Mat →L[ℝ] V

/-- Joint labels with a `d`-column reference (and relative frame rotation). -/
abbrev Pair (q : TimeMode G) (d V : Type)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] :=
  (Columns q d V × (d → V)) × Rotation V

/-- Support and ideal diagonal norm data. -/
structure Model (q : TimeMode G) (d V : Type)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  K : Set (Columns q d V)
  c : d → ℝ

structure Model.Good (M : Model q d V) : Prop where
  compact : IsCompact M.K
  independent : ∀ y ∈ M.K, LinearIndependent ℝ (fun j => y j 1)

/-- Near the prescribed lengths. -/
def Model.Near (M : Model q d V) (ε : ℝ) (y : Columns q d V) : Prop :=
  y ∈ M.K ∧ ∀ (j : d) (z : TimeGroup G),
    |‖y j (q.S z)‖ ^ 2 - z.scale * M.c j| ≤ ε * z.scale

/-- Prescribed mixed diagonal. -/
def square (j : d) (t : TimeGroup G) (x : Unit ⊕ d → ℤ) (y : Pair q d V) : ℝ :=
  ‖x (.inl ()) • y.1.1 j (q.S t) + y.2 (Spec.combo (x ∘ Sum.inr) y.1.2)‖ ^ 2

variable [Division]
variable {I : Type} {U : UFrame I}
variable {R S : Arith} [R.NeutralTensor]
variable {L : PrimePlaces R} {m : PrimeMotion L G}

/-- Accuracy condition of a framed observation `A`, relative to reference `F`. -/
structure Predicts (M : Model q d V) (s : Scalar S) {P : S.B}
    (r : Label (P ⊗ₒ P) (Rotation V)) (F : Test P d V)
    (ε ρ : ℝ) (ν : Measure (Pair q d V)) (j : d) (t : TimeGroup G)
    (A : FramedList P Unit (Columns q d V)) : Prop where
  valid : A.Valid s r
  rank : brank (A.A 0) = ρ
  neutral : Bundle.Neutral (A.full 0)
  law : (A.weave F r).law = ν
  near : ∀ᵐ y ∂A.m.law, M.Near ε y
  price (x : Unit ⊕ d → ℤ) (E) : MeasurableSet E →
    (A.crossPrice s F r (fun i => (x i : ℂ)) (fun i => (x i : ℂ)) E).re =
      ∫ y in E, square j t x y ∂ν

section rod

variable {J Y : Type} [MeasurableSpace Y] {p : Passage U (fun _ => R) S}

/-- Vertical raw data before renewal at common shift. The relations carry
events after tensoring with a fixed neutral spectator. In the application
`J` indexes columns, with `X j` the unary diagram for the `j`th mark;
`Y` is the label type `Columns`. -/
structure Rod (m : PrimeMotion L G) (P : I → R.N) (J Y : Type) where
  shift : I → ℝ
  X : J → I → RelDiagram Unit m.H
  y : ∀ (j : J) (W : Width Unit) (_E : Set Y) (i : I),
    RelA (m.H.gen (X j i W ⊗ₒ (m.horiz false).F (P i)))
      (m.H.gen (X j i W ⊗ₒ (m.horiz false).F (P i)))

variable {P : I → R.N} {Q : S.B}

structure Observe (I : Type) (m : PrimeMotion L G) where
  f : I → AddMap m.H R
  mover : ∀ i, (f i).Mover (m.horiz false).F R.nInclT

variable (D : Rod m P J Y)

abbrev Rod.pin (v : Place R) : Observe I m where
  f i := m.twist false v (D.shift i)
  mover i := m.twistMover false v (D.shift i)

abbrev Rod.move (v : Place R) (z : I → TimeGroup G) : Observe I m where
  f i := m.moved false v (D.shift i) (z i)
  mover i := m.movedMover false v (D.shift i) (z i)

/-- Data underlying a particular observation: a framed diagram,
its landing, event lifts. -/
structure Sight (b : Bridge p (fun i => R.ofN (P i)) Q) (O : Observe I m) (j : J) where
  a : FramedList Q Unit Y
  landing : Landing p (fun i => (D.X j i).post (O.f i)) a.A
  lift (W) (E) : MeasurableSet E →
    ((landing.bridge W).tensor b).Lifts ((landing.bridge W).tensor b)
      (fun i => (O.mover i).rotate _ _ _ _ (D.y j W E i))
      (a.full.proj a.m E W)

variable {D} {b : Bridge p (fun i => R.ofN (P i)) Q} {O : Observe I m} {j k : J}

/-- Common labelled base up to lifted isomorphism. -/
def Sight.Same (a : Sight D b O j) (c : Sight D b O k) : Prop :=
  ∃ e : IsoA (a.a.A 0) (c.a.A 0), a.a.m.iso (e.tensor (.refl _)) = c.a.m ∧
    ∃ u : ∀ i, RelA (m.H.gen (D.X j i 0)) (m.H.gen (D.X k i 0)),
      (a.landing.bridge 0).Lifts (c.landing.bridge 0)
        (fun i => (O.f i).g.relMap (u i)) e.hom

end rod

variable {P : I → R.N} {p : Passage U (fun _ => R) S} {Q : S.B}

/-- Meets the observation requirements for a given precision. -/
structure Fits (M : Model q d V) (s : Scalar S) (r : Label (Q ⊗ₒ Q) (Rotation V))
    (F : Test Q d V) (b : Bridge p (fun i => R.ofN (P i)) Q) (v : Place R)
    (ε ρ : ℝ) (D : Rod m P d (Columns q d V)) (ν : Measure (Pair q d V)) : Prop where
  pin : ∃ a : ∀ j, Sight D b (D.pin v) j,
    (∀ j, Predicts M s r F ε ρ ν j 1 (a j).a) ∧ (∀ j k, (a j).Same (a k))
  move (j) {z : I → TimeGroup G} {t} (h : Tendsto z U.f (𝓝 t))
      (hc : IsCompact (closure (Set.range z))) :
    ∃ a : Sight D b (D.move v z) j, Predicts M s r F ε ρ ν j t a.a

/-- The spectator edge events admit clear lifts. -/
def ClearCutLift {B : Type} [MeasurableSpace B]
    (b : Bridge p (fun i => R.ofN (P i)) Q) (r : Label (Q ⊗ₒ Q) B) : Prop :=
  ∀ E, MeasurableSet E → ∃ U, (∀ i, Bundle.Clear _ (U i)) ∧ (b.tensor b).Cut U (r.cell E)

/-- Setup in one arithmetic. -/
structure Ready (M : Model q d V) (s : Scalar S) (r : Label (Q ⊗ₒ Q) (Rotation V))
    (F : Test Q d V) : Prop where
  valid : s.Valid
  good : M.Good
  pos : 0 < brank Q
  edge : Edge r
  reference : Reference s r F
  firm : Firm F

/-- Frame specialization input. -/
structure Input (M : Model q d V) (s : Scalar S) (r : Label (Q ⊗ₒ Q) (Rotation V))
    (F : Test Q d V) (b : Bridge p (fun i => R.ofN (P i)) Q)
    (m : PrimeMotion L G) (v : Place R) : Prop extends Ready M s r F where
  lift : ClearCutLift b r
  fits (ε) (h : 0 < ε) : ∃ ρ, ∃ D : Rod m P d (Columns q d V), ∃ ν, Fits M s r F b v ε ρ D ν

end OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge
