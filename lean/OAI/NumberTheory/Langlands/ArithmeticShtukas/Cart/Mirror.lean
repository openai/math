module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Enamel

/-!
# A mirror enamel: right chamber identical
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
open Filter LatticeModifications
open scoped Ac

open PIT
variable {b : Bench}

def mirror (R : Graded b.N Grade) : Enamel R (fun _ : Unit => R) where
  Cross X X' := X' = fun _ => X
  unit := rfl
  tensor := by rintro _ _ _ _ rfl rfl; rfl
  Mate {g X X' Y Y'} x y f f' := f' = (x ▸ y ▸ fun _ => f)
  id := by rintro _ _ rfl; rfl
  zero := by rintro _ _ _ _ rfl rfl _; rfl
  add := by rintro _ _ _ _ _ rfl rfl _ _ _ _ rfl rfl; rfl
  smul := by rintro _ _ _ _ _ rfl rfl _ _ _ rfl; rfl
  thenTo := by rintro _ _ _ _ _ _ _ _ _ rfl rfl rfl _ _ _ _ _ rfl rfl; rfl
  whiskL := by rintro _ _ _ _ _ _ _ rfl rfl rfl _ _ rfl; rfl
  whiskR := by rintro _ _ _ _ _ _ _ rfl rfl rfl _ _ rfl; rfl

namespace mirror

variable (R : Graded b.N Grade)

def pkt (p : Pkt b.N Grade) : (mirror R).Pkt :=
  ⟨p.idx, fun j => ⟨(p.term j).g, (p.term j).aux, fun _ => (p.term j).aux, rfl⟩⟩

theorem wrapped (p : Pkt b.N Grade) :
    (mirror R).Wrapped p (fun _ => p) := .mk (pkt R p)

variable {R}

lemma eq {p : Pkt b.N Grade} {p'} (h : (mirror R).Wrapped p p') :
    p' () = p := by
  rcases h with ⟨p⟩
  unfold Enamel.Pkt.left Enamel.Pkt.right
  congr 1
  funext j
  unfold Enamel.Atom.left Enamel.Atom.right
  exact congrArg _ (congrFun (p.term j).cross ())

theorem matched_iff {p q : Pkt b.N Grade} {f f' : Mat R b.A p q} :
    (mirror R).Matched (p' := fun _ => p) (q' := fun _ => q) f (fun _ => f') ↔ f' = f := by
  apply (Enamel.matched_iff (pkt R p) (pkt R q)).trans
  constructor
  · intro h; funext j k; exact congrFun (h j k) ()
  · rintro rfl _ _; rfl

end mirror
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
