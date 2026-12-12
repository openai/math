module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Distance

/-!
# Copy cost for ordinary prices

Transfer `LabelCopyBound` from infinite-field prices.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor
open Schanuel TensorPrice
open scoped Classical


variable {K S I J A B X : Type} [Field K]

lemma Rates.copy_cost [LabelCopyBound] [Finite X] [Fintype J] [Nonempty J]
    [Finite A] [Finite B] [Nonempty A]
    (p : Rates K S) (L : Layout S X) (t : J → X → K)
    (a : A → S) (b : B → S) (h : ∀ i, Reads L t (a i)) :
    p (stamp L t b).obj ≤ p (Raw.of L (∑ j, t j)).obj +
      (p.width (Sum.elim a b) - p.width a) * bits J := by
  obtain ⟨E,_,σ,_,_,q,g⟩ := p.big
  have stamp' : Obj.base σ (stamp L t b).obj = (stamp L (fun j => σ ∘ t j) b).obj := by
    rw [stamp,stamp,base_sum]
    apply congrArg (fun z => (Raw.of _ z).obj)
    apply Finset.sum_congr rfl
    intro j _
    funext xy
    simp only [Function.comp_apply, tmul_apply, map_mul, apply_ite σ, map_one, map_zero]
  rw [← g, ← g, stamp', base_sum, Rates.width, ← g.width, Rates.width, ← g.width]
  exact LabelCopyBound.copy q L _ a b fun i => (h i).field σ

/-! More width API. -/

lemma Rates.width_congr (p : Rates K S) [Finite I] [Finite J]
    {f : I → S} {g : J → S} (h : Set.range f = Set.range g) :
    p.width f = p.width g :=
  le_antisymm ((rates_rules p).width_mono _ _ h.le) ((rates_rules p).width_mono _ _ h.ge)

lemma Rates.width_empty (p : Rates K S) [Finite I] [IsEmpty I] (f : I → S) :
    p.width f = 0 := by
  obtain ⟨E,_,σ,_,_,q,g⟩ := p.big
  rw [Rates.width, ← g.width]
  have e : (q.pull f).width id = 0 := (q.pull f).empty_sites _
  rw [q.width_pull, Function.comp_id] at e
  exact e

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
