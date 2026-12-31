module

public import OAI.NumberTheory.Langlands.BlochKato.SW.Trade
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Desk column readings

Parseval for trades. At a width, integrate against phase pair measure.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open MeasureTheory Filter
open scoped Classical Topology
open scoped RealInnerProductSpace

variable {I : Type} {X : I → Type} [∀ i, MeasurableSpace (X i)]
  {U : UFrame I} {μ : ∀ i, Measure (X i)} {A : I → Lab finiteKit}
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {D : Desk U μ A V} {m : Mesh}

namespace Desk.Trade

variable (t : D.Trade m)

/-- Meter for one assay column. -/
def curve (v : V) (i x) := Bid.listen (fun j => t.bid j i x) v

def meter (v : V) (j : m.Index) (i x) :=
  ⟪t.flow i x j,v⟫ * (t.curve v i x).curv j

def energy (v : V) (i x) := (t.curve v i x).pair (t.curve v i x)

lemma parseval {ι : Type} [Fintype ι] (b : OrthonormalBasis ι ℝ V) (i x) :
    t.bill i x = ∑ k, (∑ j, t.meter (b k) j i x)
      - (∑ k, t.energy (b k) i x) / 2 - t.twice i x / 2 := by
  -- parentheses matter
  rw [bill,Bid.payoff,Bid.listen_read b,Bid.listen_pair b]
  simp only [meter,energy,curve,mul_comm]

namespace Valid

variable {t} (ht : t.Valid)
include ht

lemma curve (v j) : Calm (fun i x => (t.curve v i x).curv j) :=
  (ht.bid j).comp (continuous_id.inner continuous_const)

lemma curve_off (v i x) (h : x ∉ t.active i) : t.curve v i x = 0 := by
  apply Curve.ext; funext j
  change ⟪t.bid _ _ _,_⟫ = 0
  rw [(ht.off i x h).2,inner_zero_left]

lemma energy (v) : Calm (t.energy v) := by
  have := Calm.pi _ (ht.curve v)
  let g (x : m.Index → ℝ) := Curve.pair ⟨x⟩ ⟨x⟩
  have e : Continuous g := by unfold g Curve.pair Curve.eval; dsimp; fun_prop
  exact this.comp e

lemma meter (h : D.Good) (v j) : Calm (t.meter v j) :=
  (((ht.reply j).sub (h.pull _ j.pos)).comp (continuous_id.inner continuous_const)).mul
    (ht.curve v j)

lemma integral_bill (h : D.Good) {ι : Type} [Fintype ι]
    (b : OrthonormalBasis ι ℝ V) (i) [IsFiniteMeasure (μ i)] :
    ∫ x, t.bill i x ∂μ i =
      (∑ k, ∑ j, ∫ x, t.meter (b k) j i x ∂μ i)
      - (∑ k, ∫ x, t.energy (b k) i x ∂μ i) / 2 -
      (∫ x in t.active i, t.twice i x ∂μ i) / 2 := by
  have hm (k j) : Integrable (t.meter (b k) j i) (μ i) := (ht.meter h _ _).integrable _
  have he (k) : Integrable (t.energy (b k) i) (μ i) := (ht.energy _).integrable _
  have ms (k) := integrable_finsetSum Finset.univ (fun j _ => hm k j)
  have u := integrable_finsetSum Finset.univ (fun k _ => ms k)
  have v := (integrable_finsetSum Finset.univ (fun k _ => he k)).div_const 2
  have e : (t.active i).indicator (t.twice i) = t.twice i := by
    funext x
    by_cases hx : x ∈ t.active i
    · simp [hx]
    · simp [hx,(ht.off i x hx).1]
  rw [← integral_indicator (ht.active i),e]
  simp_rw [t.parseval b i]
  have w : Integrable (fun x => (∑ k, ∑ j, t.meter (b k) j i x) -
      (∑ k, t.energy (b k) i x) / 2) (μ i) := u.sub v
  rw [integral_sub w ((ht.twice.integrable i).div_const _), integral_sub u v,
    integral_div, integral_div,
    integral_finsetSum _ (fun k _ => ms k),integral_finsetSum _ (fun k _ => he k)]
  simp_rw [integral_finsetSum _ (fun j _ => hm _ j)]

end Valid
end Desk.Trade

end OAI.NumberTheory.Langlands.BlochKato.SW
