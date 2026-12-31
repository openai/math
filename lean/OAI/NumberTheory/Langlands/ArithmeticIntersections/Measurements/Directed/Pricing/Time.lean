module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Player.Rules
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.DeskBasic

/-!
# Time translation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open Filter Real
open scoped Ac Topology

abbrev later {H : Type} (t : ℝ) (x : H × ℝ) : H × ℝ := (x.1, x.2+t)

variable {I V H : Type} {L : Label I}

abbrev Tray.later (x : Tray I V H) (t : ℝ) : Tray I V H :=
  { x with bill := x.bill + t*x.rate }

variable {C : Ac.{0}} [Tensor C]

namespace Offer

abbrev later (x : Offer C H L) (t : ℝ) : Offer C H L :=
  ⟨x.toTray.later t,x.run⟩

theorem later_pair (x y : Offer C H L) (t) :
    (x.pair y).later t = (x.later t).pair (y.later t) := by
  refine congrArg (fun b => { x.pair y with bill := b }) ?_
  change x.bill + y.bill + t*(x.rate+y.rate) = _
  rw [mul_add]
  exact add_add_add_comm ..

theorem later_eq {x : Offer C H L} (h : x.rate = 0) (t) :
    x.later t = x := by
  exact congrArg (fun b => { x with bill := b })
    (show x.bill + t*x.rate = x.bill by rw [h,mul_zero,add_zero])

end Offer

variable [QLinear C] [Zero H]
variable {w : World I C H}

namespace Player

def Later (P Q : Player w L) (t : ℝ) :=
  ∀ ⦃S⦄ ⦃x : Offer C H (S ×ₗ L)⦄, P.permits x → Q.permits (x.later t)

variable {P Q R T : Player w L} {t z : ℝ}

theorem Later.mul (h : P.Later Q t) (k : R.Later T t) :
    (P*R).Later (Q*T) t := by
  rintro _ _ ⟨_,_,a,b,rfl⟩
  rw [Offer.later_pair]
  exact (h a).mul (k b)

theorem Later.bid (h : P.Later Q t) (a : P.Bid z) : Q.Bid z := by
  intro ε u he hu
  obtain ⟨_,hs,_,hx,g⟩ := a he hu
  have k := h hx
  rw [Offer.later_eq ((P.legal hx).toValid.rate_zero g.balance)] at k
  exact ⟨_,hs,_,k,g⟩

theorem later_agent (t) (x) (p : Info L) :
    (agent w x p).Later (agent w (later t x) p) t := by
  rintro _ _ ⟨g,a,b,rfl⟩
  exact ⟨_,a,b,congrArg (fun b => { g.offer C x with bill := b }) (add_mul x.2 t g.rate).symm⟩

theorem Later.attain [TableLaw w] (h : P.Later Q t) (a : P.Attain z) :
    Q.Attain z :=
  (blind_unpad _ _).attain ((h.mul (later_agent t (0,0) ⊤)).bid a.bid).attain

end Player

theorem Desk.later_play (t) (D : Desk (H × ℝ) L) :
    (D.play w).Later ((D.place (later t)).play w) t := by
  induction D using Desk.induction with
  | one =>
    intro _ _ h
    cases h
    exact Offer.later_eq rfl t
  | leaf => exact Player.later_agent _ _ _
  | pair _ _ a b => exact a.mul b

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing
