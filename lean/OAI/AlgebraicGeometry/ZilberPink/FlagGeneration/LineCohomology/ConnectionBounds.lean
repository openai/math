module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.Boundary
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.FiberBounds
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.MonicDivision

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology

/-!
# In series: laurentComplex economics applied; connection
-/
open LaurentPolynomial
open _root_.Topology Filter Matrix
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Transport
open OAI.NumberTheory.Transcendence.Groups (FI)
open HodgeMetric GrowthBounds

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι} {G : Geometry B} {n : ℕ → FI}

structure FamilyBounds (M : G.Choice) (L : ∀ m, Line G (n m)) : Prop extends BoundedSeries L where
  pages (m) : (L m).Setup M

abbrev bank (m : ℕ) : ThermalInput := ⟨m,.two⟩

namespace FamilyBounds
variable {L : ∀ m, Line G (n m)} {M : G.Choice} (h : FamilyBounds M L)
include h
open Line

lemma geom : G.Good := (h.pages 0).geom

lemma laurentComplex : BoundExists fun t => ∀ m, WithinBound (bank m) (L m).laurentComplex t := by
  start_ticket; intro m; exact laurentComplex_fee.pay _ (h.prices.pay m)

lemma card : BoundExists fun t => ∀ m, WithinBound (bank m) (Fintype.card (n m)) t := by
  start_ticket; intro m; exact LaurentComplex.light_card (h.laurentComplex.pay m)

lemma verticalCorrection : BoundExists fun t => ∀ m i, WithinBound (bank m) ((L m).verticalCorrection i) t := by
  have d : (0:ℤ) ≤ G.d + 1 := by omega
  start_ticket; intro m i
  apply WithinBound.mat; intro a b
  apply (tariff (h.pages 0).reg_laurentComplex.g_up (h.pages 0).reg_laurentComplex.g_top d).pay
  · exact Bound.toLaurent _
  change WithinBound _ (((L m).laurentComplex.g • (L m).verticalCorrection i) a b) _
  rw [(h.pages m).verticalCorrection_eq,Matrix.add_apply,Matrix.smul_apply]
  have k := (h.prices.pay m).snd.snd.snd.snd.snd.snd.fst
  exact ((C_cheap.run ((WithinBound.fixed (x := Geometry.fac B)).ap i)).mul
    (toLaurent_cheap.run ((k.ap (some i)).entry a b))).add
      (((WithinBound.fixed (x := puff G)).ap i).mul ((LaurentComplex.light_N (h.laurentComplex.pay m)).entry a b))

omit h in
lemma low_fee : BoundExists fun t => ∀ m (j : G.Index (n m)), WithinBound (bank m) (low (R := B.A) j) t := by
  start_ticket; intro m j
  apply WithinBound.pi; intro a
  rw [low,peg_apply]
  exact WithinBound.ite _ ((WithinBound.fixed (x := fun k : Fin G.d => (T k.val : LP B.A))).ap j.1) .fixed

lemma wind : BoundExists fun t => ∀ m i (j : G.Index (n m)),
    WithinBound (bank m) ((L m).wind i (low j)) t := by
  start_ticket; intro m i j
  have e := low_fee.pay m j
  rw [Line.wind,low,drift_peg,zero_add]
  apply WithinBound.pi; intro a
  exact ((dz_cheap.run (((WithinBound.fixed (x := puff G)).ap i).mul (e.ap a))).add
    ((WithinBound.mulVec (h.card.pay m) (h.verticalCorrection.pay m i) e).ap a)).sub
      (((WithinBound.fixed (x := fold G)).ap i).mul (e.ap a))

def rise (m) : PeriodVariation B (G.Index (n m)) := (h.pages m).cohomologyVariation

lemma slots : BoundExists fun t => ∀ m, WithinBound (bank m) (Fintype.card (G.Index (n m))) t := by
  start_ticket; intro m; exact LaurentComplex.idx_fee.pay (h.card.pay m) WithinBound.fixed

lemma economic_of
    (a : Moderate (n := fun m => .of (G.Index (n m))) h.rise) :
    GeometricDetection.UniformCost (n := fun m => .of (G.Index (n m))) h.rise where
  shift := h.shifts
  prices := by
    start_ticket; intro m
    have d := h.laurentComplex.pay m
    apply WithinBound.pair (h.slots.pay m)
    apply WithinBound.pair ((LaurentComplex.light_w d).add (WithinBound.fixed (x := (1:ℤ))))
    apply WithinBound.pair (LaurentComplex.limit_fee.pay d)
    apply WithinBound.pair (LaurentComplex.J_fee.pay d)
    apply WithinBound.pi; intro i
    apply WithinBound.mat; intro k j
    exact (LaurentComplex.cl_fee.pay d (h.wind.pay m i j)).ap k
  upper := a
  gauges := by
    start_ticket; intro m x
    obtain ⟨e,k,s,u,r⟩ := (h.pages m).horizon x
    exact ⟨_,_,r,u,LaurentComplex.chart_fee.pay (h.laurentComplex.pay m) k s⟩
