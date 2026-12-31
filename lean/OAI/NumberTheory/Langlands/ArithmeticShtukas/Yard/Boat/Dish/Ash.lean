module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Boat.Dish
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Clearance

/-!
# Prices on matched dishes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard

open scoped Ac
open LatticeModifications Coat Cloud

variable [Wires.ExtensionKit.{0,0}]


namespace Boat

variable (q : Boat) (w : Height)

variable {q w}

namespace Dish

open Filter

variable (x : q.Dish w)

abbrev aCuts := ∀ i, Sb (x.a i)

def feeD (p : Sb x.d) : Sb x.ep :=
  q.wash w _ (x.chartD.pull p)

def feeA (p : x.aCuts) : Sb x.ep :=
  q.ship w _ (fun i => (x.chartA i).pull (p i))

abbrev lowD := x.feeD ⊥
abbrev lowA := x.feeA (fun _ => ⊥)
abbrev highD := x.feeD ⊤
abbrev highA := x.feeA (fun _ => ⊤)

/-- Clearance cut. -/
def ash := x.lowD ⊔ x.lowA

lemma D_le : x.lowD ≤ x.ash := le_sup_left
lemma A_le : x.lowA ≤ x.ash := le_sup_right

lemma feeD_mono : Monotone x.feeD :=
  fun _ _ h => (q.wash w _).monotone (x.chartD.pull_mono h)

lemma feeA_mono {p p' : x.aCuts} (h : ∀ᶠ i in q.U.f, p i ≤ p' i) :
    x.feeA p ≤ x.feeA p' :=
  (q.ferry w).mono _ (h.mono fun i e => (x.chartA i).pull_mono e)

variable {x} {y : q.Dish w} {u : x.EH y}

lemma ReadsD.inc {f} (h : x.ReadsD y f u) {p p'} (r : f.push p ≤ p') :
    u.push (x.feeD p) ≤ y.feeD p' := by
  obtain ⟨_,h,a⟩ := h
  exact h.inc ((Sq.Square.push_le_iff a).mp r)

lemma ReadsA.inc {f} (h : x.ReadsA y f u) {p : x.aCuts} {p' : y.aCuts}
    (r : ∀ᶠ i in q.U.f, (f i).push (p i) ≤ p' i) :
    u.push (x.feeA p) ≤ y.feeA p' := by
  obtain ⟨_,h,a⟩ := h
  exact h.inc (r.mono fun i e => (Sq.Square.push_le_iff (a i)).mp e)

lemma ReadsD.low {f} (h : x.ReadsD y f u) : u.push x.lowD ≤ y.lowD :=
  h.inc (by rw [Mor.push_bot])

lemma ReadsD.high {f} (h : x.ReadsD y f u) : u.push x.highD ≤ y.highD :=
  h.inc le_top

lemma ReadsA.low {f} (h : x.ReadsA y f u) : u.push x.lowA ≤ y.lowA :=
  h.inc (.of_forall fun _ => by rw [Mor.push_bot])

lemma ReadsA.high {f} (h : x.ReadsA y f u) : u.push x.highA ≤ y.highA :=
  h.inc (.of_forall fun _ => le_top)

lemma reads_ash {f g} (d : x.ReadsD y f u) (a : x.ReadsA y g u) :
    u.push x.ash ≤ y.ash := by
  rw [ash, ash, Mor.push_sup]
  exact sup_le_sup d.low a.low

end Dish

end Boat
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard
