module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Player.Trace
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Erase
import OAI.CategoryTheory.Langlands.TensorBiadditivity

/-!
# Testing a diagonal via a desk
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open CategoryTheory.Langlands

open Filter Real
open scoped Ac Topology

open Player
variable {I : Type} {C : Ac.{0}} [Tensor C] [QLinear C] {H : Type} [Zero H] {w : World I C H}
variable {L K : Label I}

/-- If duplicate ticket coordinates can be tested by a desk,
we may demand particular values. -/
lemma Desk.test (q : L.Arr K) (E : Desk (H × ℝ) (L ×ₗ K))
    (test : ∀ i l k, k ≠ q i l → ∃ j, ∀ m : L i,
      ¬ (E.see j i).r (l,k) (m,q i m))
    {P : Player w (L ×ₗ K)} {x : Offer C H (Label.one ×ₗ L ×ₗ K)} {z}
    (px : P.permits x)
    (win : (x.pull (K := L) fun i l => ((),l,q i l)).Win w z) :
    (P * E.play w).Attain z := by
  let diag : L.Arr (Label.one ×ₗ L ×ₗ K) := fun i l => ((),l,q i l)
  obtain ⟨_,⟨y,g,py,pg,rfl⟩,t⟩ := ((Sim.pad P).trans ((E.pad w).left _)) px
  have won := (t.pull diag).win ((P.legal px).pull _) (((P * E.play w).legal (py.mul pg)).pull _)
    win
  let B := Label.one ×ₗ L ×ₗ K
  let R (i) (a b : B i) := b = a ∧ ∃ l, a = diag i l
  obtain ⟨r,pr,eq,no⟩ := E.permits_rel R E.see
    (by rintro _ _ _ _ _ _ ⟨rfl,_⟩ ⟨rfl,_⟩ h; exact h) pg
  let v := y.pair ⟨g.toTray,r⟩
  have tot : v.total = ((y.pair g).pull diag).total := by
    funext i
    rw [Offer.total,Offer.total,finsum_prod,finsum_eq_single _ (),
      finsum_prod]
    · refine finsum_congr fun l => ?_
      rw [finsum_eq_single _ (q i l)]
      · exact congrArg (tMap _) (eq i (diag i l) _ ⟨rfl,l,rfl⟩)
      · intro k ne
        obtain ⟨j,h⟩ := test i l k ne
        change _ ⊗ₐ r i ((),l,k) = 0
        rw [no i _ j, tMap_zero]
        rintro _ _ he ⟨_,m,rfl⟩
        exact h m he.2
    · exact fun _ e => False.elim (e rfl)
  apply attain_day (x := v) (py.mul pr)
  exact ⟨won.balance, by rw [tot]; exact won.pos⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing
