module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Points.PassageBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Warp

/-! Conjugating transport. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Points
open CategoryTheory

variable {k : Type} [Field k]
variable (P Q : Points k)

open Sites Standard Via
open scoped ComplexConjugate

variable {ι ν : Type} [Fintype ι]
variable {R S : CommAlgCat.{0} k} {d : Deco R} {d' : Deco S} {f : R ⟶ S}
abbrev warp (h : d.Hom d' f) (a : LeafMat S ν ι) := letI := P; Standard.warp h a

namespace Passage
variable {P Q} (e : P.Passage Q)

def chorus (x : Col ι (P.val d)) : Col ι (Q.val d) :=
  WithLp.toLp _ (fun i => e.hymn d (x i))

theorem warp_chorus (h : d.Hom d' f) {a b : LeafMat S ν ι}
    (hb : ∀ p i j, b p i j = conj (a p i j)) (x) :
    Q.warp h b (e.chorus x) = e.chorus (P.warp h a x) := by
  refine PiLp.ext fun i => ?_
  change (∑ j, Q.perform d' (layersOf b i j) (Q.send h (e.hymn d (x j)))) =
    e.hymn d' (∑ j, P.perform d' (layersOf a i j) (P.send h (x j)))
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [e.send_hymn]
  exact (e.hymn_act (fun p => hb p i j) _).symm

end Passage
end OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Points
