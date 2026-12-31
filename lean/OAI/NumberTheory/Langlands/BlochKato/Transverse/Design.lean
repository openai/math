module

public import OAI.NumberTheory.Langlands.BlochKato.Transverse.RayLaws
public import OAI.NumberTheory.Langlands.BlochKato.Ding

/-!
# Design of ray fields

Read trail coefficients. For dark, allow zero if unspecified.
For height, lift pointwise.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse

open Probability.Langlands

open Section Fam Model _root_.MeasureTheory Filter Topology
open scoped ENNReal

local notation "e+" => ENNReal.ofReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}


/-- Second coefficient, unspecified on failure to converge. -/
def second (s r : ℝ) (f : ℝ → ℝ≥0∞) :=
  limUnder atTop fun t => s/t * (f t).toReal - r*t/2

lemma Trail.second_eq {s r d f} (h : Trail s f r d) : second s r f = d :=
  h.limit.limUnder_eq

namespace Design

variable (p : Nat.Primes) (s : ℝ)

def dark (g : Gap F) (x : F.Generic) :=
  max (-second s (rk x) fun t => g (F.free.tip x) (F.rail p s 0 t)) 0

def raw (s : ℝ) (g : Gap F) (A : ℝ → F) :=
  -second s 1 fun t => g F.free.val (A t)

def height (L : PointLift (legMeasure G p)) (j : PhasePair G p → Gap F)
    (z) (A : ℝ → F) :=
  limUnder (L z) fun w => raw s (j w) A

end Design

/-- Initial hypotheses for Day. -/
structure Dawn (R : Radar F) (p : Nat.Primes) (s : ℝ) (L : PointLift (legMeasure G p)) : Prop where
  good : p ∈ B.good
  pos : 0 < s
  jet : R.JetLaws
  free : F.free.Admissible
  height : R.rayHt p s = Design.height p s L (R.j p)
  dark (x z) : R.dark p s x z = Design.dark p s (R.j p z) x

lemma Dawn.film [F.Sound] [BasicAPI] [AxisAPI] [RRAPI] {R : Radar F} {p s L}
    (k : Dawn R p s L) (z) : Film (R.j p z) p F.free.val 1 :=
  k.jet.film_model k.good z k.free

lemma Dawn.readable {R : Radar F} {p s L} (k : Dawn R p s L)
    {x y : ℝ → F} {r : ℝ} {d : PhasePair G p → ℝ}
    (h : ∀ᵐ z ∂legMeasure G p, Trail s (fun t => R.j p z (x t) (y t)) r (-(d z))) :
    AEMeasurable d (legMeasure G p) := by
  refine aemeasurable_of_tendsto_metrizable_ae atTop
    (f := fun t z => -(s/t * (R.j p z (x t) (y t)).toReal - r*t/2)) (fun t => ?_) ?_
  · exact ((aemeasurable_const.mul
      (k.jet.meas k.good _ _).ennreal_toReal).sub aemeasurable_const).neg
  · exact h.mono fun _ hz => by simpa using hz.limit.neg

end OAI.NumberTheory.Langlands.BlochKato.Transverse
