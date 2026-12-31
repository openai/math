module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Sector
import OAI.CategoryTheory.Langlands.TensorBiadditivity

/-!
# Powered product sectors for tensor and composition
-/

public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open scoped Ac IsoA
open Tensor (Format)

variable {C : Ac.{0}} [Tensor C]

open Envelope

variable {H : Type} [Zero H] {p : Price C H} {good : C → Prop}
  {A B X Y : Ports C} {x : Job H A B} {y : Job H X Y}


namespace Price.Raw

open CategoryTheory.Langlands

variable (hp : p.Raw good)
include hp

lemma mask_le (hx : x.Ok good) {P Q} (hP : x.F.IsBox P) (h : P ⊆ Q) :
    (x.mask P).val p.stripped ≤ (x.mask Q).val p.stripped := by
  simpa [Job.val, Job.mask, Set.indicator_indicator, Set.inter_eq_self_of_subset_left h]
    using hp.base.indicator (Job.mask_ok hx Q) hP

/-- The sector of a product is finer than the product of sectors.
Bound a product mask by a product of sector bounds. -/
private lemma sector_product
    (hx : x.Ok good) (hy : y.Ok good)
    (r : Shape) [Nonempty r.pos]
    {A' B' : Ports C} (f : (r.pos → x.L × y.L) → Mor A'.obj B'.obj)
    (j : r.pos → x.L × y.L) :
    let z : Job H A' B' :=
      ⟨_, .pi (fun _ => x.F.prod y.F), fun j => ∑ᶠ i, (x.s (j i).1 + y.s (j i).2), f⟩
    z.Ok good →
    (∀ P Q,
      (z.mask {k | Prod.fst ∘ k ∈ P ∧ Prod.snd ∘ k ∈ Q}).val p.stripped ≤
      ((x.pow r).mask P).val p.stripped + ((y.pow r).mask Q).val p.stripped) →
    (z.mask ((x.F.prod y.F).sector j)).val p.stripped + ↑(z.s j) ≤
      Nat.card r.pos • (x.val p.score + y.val p.score) := by
  intro z hz h
  let k := Prod.fst ∘ j
  let l := Prod.snd ∘ j
  rw [smul_add]
  refine le_trans ?_ (add_le_add (hp.sector_lower hx k) (hp.sector_lower hy l))
  have e : z.s j = (x.pow r).s k + (y.pow r).s l :=
    finsum_add_distrib (Set.toFinite _) (Set.toFinite _)
  rw [add_add_add_comm, e, WithBot.coe_add]
  refine add_le_add (le_trans ?_ (h _ _)) le_rfl
  refine hp.mask_le hz ((x.F.prod y.F).sector_isBox j) ?_
  intro j' hj
  constructor
  · intro w
    obtain ⟨g, hg⟩ := hj w
    exact ⟨g, fun i => (hg i).1⟩
  · intro w
    obtain ⟨g, hg⟩ := hj w
    exact ⟨g, fun i => (hg i).2⟩

lemma score_tensor (hx : x.Ok good) (hy : y.Ok good) :
    (x.tensor y).val p.score = x.val p.score + y.val p.score := by
  refine le_antisymm ?_ (hp.tensor_lower hx hy)
  have hz : (x.tensor y).Ok good := hx.tensor hy
  apply (hp.sector hz _).mpr
  intro r _ j
  let z := (x.tensor y).pow r
  refine hp.sector_product hx hy r z.f j (hp.base.pow_ok hz r) ?_
  intro P Q
  refine ((hp.base.mirror_tensor hx hy r).masked (P ×ˢ Q) _ (fun _ => Iff.rfl)).trans_le ?_
  rw [Job.mask_tensor]
  exact (hp.base.tensor (Job.mask_ok (hp.base.pow_ok hx _) _)
    (Job.mask_ok (hp.base.pow_ok hy _) _)).le

lemma score_seq {y : Job H B Y} (hx : x.Ok good) (hy : y.Ok good) :
    (x.seq y).val p.score ≤ x.val p.score + y.val p.score := by
  have hz : (x.seq y).Ok good := hx.seq hy
  apply (hp.sector hz _).mpr
  intro r _ j
  let z := (x.seq y).pow r
  refine hp.sector_product hx hy r z.f j (hp.base.pow_ok hz r) ?_
  intro P Q
  refine ((hp.base.mirror_seq hx hy r).masked (P ×ˢ Q) _ (fun _ => Iff.rfl)).trans_le ?_
  rw [Job.mask_seq]
  exact hp.base.seq (Job.mask_ok (hp.base.pow_ok hx _) _)
    (Job.mask_ok (hp.base.pow_ok hy _) _)

lemma score_neg (hx : x.Ok good) :
    p.score.val A B x.F x.s (-x.f) = x.val p.score := by
  let z := { x with f := -x.f }
  have hz : z.Ok good := ⟨hx.source, hx.target, hx.scores, fun i => (hx.runs i).neg⟩
  have eq : z.tensor z = x.tensor x := by simp [Job.tensor, z, neg_tMap, tMap_neg]
  have dbl : 2 • z.val p.score = 2 • x.val p.score := by
    rw [two_smul, two_smul, ← hp.score_tensor hz hz, ← hp.score_tensor hx hx, eq]
  exact le_antisymm ((cancel_n (by decide)).mp dbl.le) ((cancel_n (by decide)).mp dbl.ge)

end Price.Raw

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
