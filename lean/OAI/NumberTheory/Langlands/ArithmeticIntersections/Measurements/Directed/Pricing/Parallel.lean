module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Agent
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Offer.Gather
import OAI.CategoryTheory.Langlands.TensorBiadditivity

/-!
# Easy half of the product lemma, and preparation for the harder half.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open Filter Real
open scoped Ac Topology

variable {I : Type} {C : Ac.{0}} [Tensor C] [QLinear C] {H : Type} [Zero H]
variable {L K S T : Label I}

namespace Offer

open CategoryTheory.Langlands

/-- Parallel offer, with independent tickets and shared slack. -/
abbrev par (x : Offer C H (S ×ₗ L)) (y : Offer C H (S ×ₗ K)) :
    Offer C H (S ×ₗ L ×ₗ K) :=
  (x.pull (K := S ×ₗ L ×ₗ K) (fun _ k => (k.1,k.2.1))).pair
    (y.pull (fun _ k => (k.1,k.2.2)))

omit [Zero H] [QLinear C] in
lemma par_sum (x : Offer C H (S ×ₗ L)) (y : Offer C H (S ×ₗ K)) :
    (x.par y).sum = x.sum.pair y.sum := by
  refine congrArg (Offer.mk _) (funext fun i => funext fun s => ?_)
  change (∑ᶠ l : L i × K i, x.run i (s,l.1) ⊗ₐ y.run i (s,l.2)) =
    (∑ᶠ a, x.run i (s,a)) ⊗ₐ (∑ᶠ b, y.run i (s,b))
  rw [finsum_prod, finsum_tMap]
  simp only [tMap_finsum]

lemma Win.prod {w : World I C H} {x : Offer C H S} {y : Offer C H T}
    {z u} (hx : x.Win w z) (hy : y.Win w u) (a : x.Legal w.t w.k) (b : y.Legal w.t w.k) :
    ((x.pull (K := S ×ₗ T) fun _ => Prod.fst).pair
      (y.pull fun _ => Prod.snd)).Win w (z+u) := by
  refine ⟨hx.balance.pair hy.balance,?_⟩
  change 0 < w.b.call (x.src.pair y.src) (x.tgt.pair y.tgt)
    (fun i => ∑ᶠ s : S i × T i, x.run i s.1 ⊗ₐ y.run i s.2)
    (z+u-(x.bill+y.bill))
  have he : (fun i => ∑ᶠ s : S i × T i, x.run i s.1 ⊗ₐ y.run i s.2) =
      fun i => x.total i ⊗ₐ y.total i := by
    funext i
    rw [finsum_prod,total,total,finsum_tMap]
    simp only [tMap_finsum]
  rw [he, add_sub_add_comm]
  exact w.law.tensor (a.safe hx.balance) (b.safe hy.balance) hx.pos hy.pos

end Offer

namespace Player

variable {w : World I C H} {P : Player w L} {Q : Player w K} {ε δ z u : ℝ}

lemma permits_par {e : Offer C H (S ×ₗ L ×ₗ K)} :
    (P.par Q).permits e ↔
      ∃ x y, P.permits x ∧ Q.permits y ∧ e = Offer.par x y := by
  constructor
  · rintro ⟨_,_,⟨_,h,rfl⟩,⟨_,k,rfl⟩,rfl⟩
    exact ⟨_,_,h,k,rfl⟩
  · rintro ⟨_,_,h,k,rfl⟩
    exact ⟨_,_,⟨_,h,rfl⟩,⟨_,k,rfl⟩,rfl⟩

lemma Click.par (h : P.Click ε z) (k : Q.Click δ u) :
    (P.par Q).Click (ε+δ) (z+u) := by
  obtain ⟨S,hs,x,hx,a⟩ := h
  obtain ⟨T,ht,y,hy,b⟩ := k
  refine ⟨_,hs.prod ht,_,permits_par.mpr ⟨_,_,
    P.adapt hx (T := S ×ₗ T) (fun _ => Prod.fst),
    Q.adapt hy (fun _ => Prod.snd),rfl⟩,?_⟩
  rw [← Offer.win_sum_iff, Offer.par_sum]
  exact ((x.win_sum_iff ..).mpr a).prod ((y.win_sum_iff ..).mpr b)
    (P.legal hx).sum (Q.legal hy).sum

lemma hit_par_iff :
    (P.par Q).Hit ε z ↔ ((P*poker w L).par Q).Click ε z := by
  unfold Hit par
  rw [pull_mul,poker_pull]
  exact ⟨(Sim.right_comm ..).click,(Sim.right_comm ..).click⟩

lemma par_lo (h : P.Hit ε z) (k : Q.Hit δ u) :
    (P.par Q).Hit (ε+δ) (z+u) := by
  have c := Click.par h k
  unfold par at c
  rw [pull_mul,pull_mul,poker_pull,poker_pull] at c
  exact ((Sim.shuffle ..).trans ((poker_mul ..).left _)).click c

end Player

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing
