module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Run
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.HasHeightLaw.HeightLaw

/-!
# Abstract station stabilization result

Precise targets for P1 `stabilization:main` in our presentation (upstream
manufacture of a station with Prep is separate).
Use `Semienergy.add_sum_convolve` and Lie `IsEnergy.smooth_cutoff` as well.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Filter TimeGroup
open scoped Topology

namespace Station

open Langlands

variable {G ι : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G] [LinearOrder ι]
  {K : WordKit}

open scoped ENNReal

/-- In stabilization: fresh quotient charts in a chosen active epoch,
width-dependent height and energy formula. -/
structure Formula (A : Station G ι K) (T : K.Stabilization)
    (h : ℝ → Profile G → ℝ≥0∞) (E : (TimeGroup G → ℝ) → ℝ≥0∞) : Prop where
  /-- Every positive width realized by an earlier base cut. -/
  exists_width (i : ι) (w : ℝ) (hw : 0 < w) :
    ∃ (p : Pack) (b : MP G ι), 2 ≤ p.level ∧ (∀ j ∈ b.support, j < i) ∧
      stationSize p.level - b.mass = w
  /-- Quotient chart calculus: denominators contained in all numerators. -/
  le (p : Pack) (b f : MP G ι) :
    A.placed T p b ≤ A.placed T p (b + f)
  sup (p : Pack) (b f g : MP G ι) :
    A.placed T p (b + (f ⊔ g)) = A.placed T p (b + f) ⊔ A.placed T p (b + g)
  width (p : Pack) (b : MP G ι) (hb : b.mass ≤ stationSize p.level) :
    stationSize p.level * (T.space.len (⊤ : T.space.pred Mat.one) -
        T.space.len (A.placed T p b)) = stationSize p.level - b.mass
  len (p : Pack) (b : MP G ι) (hb : b.mass ≤ stationSize p.level) (f : MP G ι) :
    stationSize p.level * (T.space.len (A.placed T p (b + f)) - T.space.len (A.placed T p b)) =
      min (stationSize p.level - b.mass) f.mass
  flat (i : ι) (p : Pack) (b : MP G ι) (hb : ∀ j ∈ b.support, j < i) :
    T.gauge (A.gauge i) (A.placed T p b) = 0
  /-- Cost in quotient interval = gauge on numerator (here unnormalized).
  Levels at least two are the packet wires of interest. -/
  cost (i : ι) (p : Pack) (hp : 2 ≤ p.level)
      (b : MP G ι) (hb : ∀ j ∈ b.support, j < i) (f : Profile G) :
    ENNReal.ofReal (stationSize p.level) *
      T.gauge (A.gauge i) (A.placed T p (b + Finsupp.single i f)) = h (stationSize p.level - b.mass) f
  affine : HasAffineHeight h E
  energy : IsEnergy E

/-- From integer epochs with partial interpolation, full interpolation and
stabilized formula in a suitable indiscernibilization. -/
def Result (A : Station G ℤ K) : Prop :=
  A.MDS ∧ ∃ (P : Plan ℝ) (L : WordKit) (B : Station G ℝ L) (T : L.Stabilization),
    Nonempty (A.Run P B) ∧ B.MDS ∧ B.Indisc T ∧ ∃ h E, B.Formula T h E

/-- Target. -/
def Theorem : Prop :=
  ∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    {K : WordKit} (A : Station G ℤ K), A.Prep → A.Result

end Station
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
