module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle.Dealt.Deck
public import OAI.NumberTheory.Langlands.IsCharge
import OAI.NumberTheory.Langlands.BiproSum

/-!
# Paying for hands
-/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle
open CategoryTheory

variable {C : TriCat.{0}} {A : Type*} [AddCommGroup A]

lemma Dealt.pay {ι : Type*} [Fintype ι] {x : C} {f : ι → C} (h : Dealt x f)
    {q : C → A} (charge : IsCharge q) :
    q x = ∑ i, q (f i) := by
  obtain ⟨p,j,d,o,s⟩ := h
  refine charge.biproData (X := fun i => C.pack (f i))
    ⟨C.pack x, fun i => C.packMor (j i), fun i => C.packMor (p i), d, fun {i k} => o i k, ?_⟩
  intro Y g h r
  let G : x ⟶ _ := g.untri
  let H : x ⟶ _ := h.untri
  have w i : j i ≫ G = j i ≫ H := r i
  change G = H
  rw [← Category.id_comp G, ← Category.id_comp H, ← s,
    Preadditive.sum_comp, Preadditive.sum_comp]
  simp_rw [Category.assoc,w]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle
