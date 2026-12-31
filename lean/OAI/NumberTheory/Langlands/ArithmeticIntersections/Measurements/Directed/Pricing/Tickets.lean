module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Agent

/-!
# Player tickets under equivalence
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open Filter Real
open scoped Ac Topology

variable {I : Type} {C : Ac.{0}} [Tensor C] [QLinear C] {H : Type} [Zero H]
variable {w : World I C H} {L K : Label I} {ε z : ℝ}

lemma Offer.win_equiv (x : Offer C H L) (e : ∀ i, K i ≃ L i) :
    (x.pull (K := K) fun i => e i).Win w z ↔ x.Win w z := by
  have h : (x.pull (K := K) fun i => e i).total = x.total := by
    funext i
    exact finsum_comp_equiv (e i) (f := x.run i)
  constructor
  · rintro ⟨a,b⟩
    rw [h] at b
    exact ⟨a,b⟩
  · rintro ⟨a,b⟩
    exact ⟨a,by rw [h]; exact b⟩

namespace Player

variable (P : Player w L) (e : ∀ i, K i ≃ L i)

lemma click_equiv :
    (P.pull (K := K) fun i => e i).Click ε z ↔ P.Click ε z := by
  let f (S : Label I) (i) : (S ×ₗ K) i ≃ (S ×ₗ L) i :=
    Equiv.prodCongr (.refl _) (e i)
  constructor
  · rintro ⟨S,hs,_,⟨x,hx,rfl⟩,h⟩
    exact ⟨_,hs,_,hx,(Offer.win_equiv (K := S ×ₗ K) x (f S)).mp h⟩
  · rintro ⟨S,hs,x,hx,h⟩
    exact ⟨_,hs,_,hx.pull _,(Offer.win_equiv (K := S ×ₗ K) x (f S)).mpr h⟩

lemma hit_equiv :
    (P.pull (K := K) fun i => e i).Hit ε z ↔ P.Hit ε z := by
  simpa only [Hit,pull_mul,poker_pull] using
    click_equiv (K := K) (ε := ε) (z := z) (P*poker w L) e

lemma attain_equiv :
    (P.pull (K := K) fun i => e i).Attain z ↔ P.Attain z := by
  simp only [Attain, hit_equiv]

end Player

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing
