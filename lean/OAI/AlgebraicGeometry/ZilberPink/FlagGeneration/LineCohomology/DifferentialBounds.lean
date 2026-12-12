module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.SemialgebraicPieces
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GrowthBounds.Maxima
import Mathlib.Algebra.Algebra.Hom.Rat

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology

/-!
# Differential costs on a party
-/
open scoped unitInterval
open _root_.Topology Filter Matrix
open OAI.NumberTheory.Transcendence Geo PeriodBounds MarkedSystems
open Transport
open OAI.NumberTheory.Transcendence.Groups (FI)
open HodgeMetric GrowthBounds

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι} {G : Geometry B}

namespace LoopFamily

variable {C : Cart G} (P : LoopFamily C) (M : G.Choice)

-- As Metric.EvalCost; adapting final afford_eval
lemma price_visit {s} : BoundExists fun u => ∀ m x i t {a : G.H.A},
    WithinBound (P.pocket m x) a s →
      WithinBound (P.pocket m x) (G.H.eval (P.visit M x i t) a) u := by
  obtain ⟨_,y,f,hf,h⟩ := BoundedGenerators.rep (A := G.H.A)
  start_ticket
  intro m x i t a ha
  rw [← h a]
  change WithinBound _ ((G.H.loc _).toRingHom.toRatAlgHom.comp (MvPolynomial.aeval y) (f a)) _
  rw [MvPolynomial.comp_aeval]
  exact WithinBound.aevalPaid.pay (hf.run ha)
    (WithinBound.piGather (t := fun k => (P.there M (y k)).bill)
      (fun k => (P.there M (y k)).pay m x i t))

end LoopFamily

lemma cheapRing (G : Geometry B) : Cheap G.ringMap := by
  apply Cheap.intro; start_ticket; intro r p hp
  change WithinBound _ (p.eval₂ _ _) _
  rw [Polynomial.eval₂, Polynomial.sum]
  apply WithinBound.sum hp.toFinsupp.amCard
  intro d hd
  exact ((farm_sale G.base.ψ).run (hp.toFinsupp.amCoeff d)).mul
    (WithinBound.fixed.pow (hp.toFinsupp.amExp d hd))

lemma denominator (s : G.H.Mark) :
    ((G.eval (G.base.pt (G.H.loc s))).eval (G.H.loc s G.z))⁻¹ =
      G.H.eval s (G.unit.unit⁻¹).val := by
  rw [Plain.Strip.eval,show _ = G.H.loc s (G.ringMap G.poly) from (G.ringMap_apply _ _).symm]
  exact inv_eq_of_mul_eq_one_right ((map_mul (G.H.loc s) _ _).symm.trans
    ((congrArg _ G.unit.unit.val_inv).trans (map_one _)))

namespace FamilyBounds
open Line
variable {n : ℕ → FI} {L : ∀ m, Line G (n m)} {M : G.Choice}
  (h : FamilyBounds M L) {C : Cart G} (P : LoopFamily C)
include h

lemma fare_old : BoundExists fun u => ∀ m x i t,
    WithinBound (P.pocket m x) ((L m).V.P (P.visit M x i t)).val u :=
  let s i := h.upper (P.placeAt M i) P.growth (P.marks M i)
  ⟨_,fun m x i t => WithinBound.gather (fun j => (s j).bill) i ((s i).pay m (x,t))⟩

lemma fare_split : BoundExists fun u => ∀ m x i t,
    WithinBound (P.pocket m x) ((L m).split.P (P.visit M x i t)).val u := by
  start_ticket; intro m x i t
  change WithinBound _ (((L m).V.P _).val *
    (((L m).K.S.val.map G.ringMap).map (G.H.eval (P.visit M x i t)))) _
  apply WithinBound.matMul (P.raise x (h.card.pay m)) ((h.fare_old P).pay m x i t)
  apply WithinBound.mat; intro j k
  exact (P.price_visit M).pay m x i t ((cheapRing G).run
    (P.raise x ((h.prices.pay m).snd.snd.snd.snd.fst.val.entry j k)))

lemma fare_diff : BoundExists fun u => ∀ m x (j : G.Index (n m)) i t k,
    WithinBound (P.pocket m x) ((h.pages m).loopIntegrand (P.r x) (low j) i t k) u := by
  start_ticket; intro m x j i t k
  rw [Setup.loopIntegrand,(h.pages m).note_low]
  change WithinBound _ ((L m).differential (P.visit M x i t) k j) _
  simp only [Line.differential,Matrix.of_apply, div_eq_mul_inv]
  rw [denominator (P.visit M x i t)]
  exact (((P.there M G.z).pay m x i t).pow
    (WithinBound.fixed.smaller j.1.isLt.le) |>.mul (((h.fare_split P).pay m x i t).entry k j.2)).mul
    ((P.there M _).pay m x i t)
