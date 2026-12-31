module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Sprig
import OAI.NumberTheory.Langlands.Fock.Shaft

/-!
# Brightness transport
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open CategoryTheory DG
open LatticeModifications

variable {A B C : DGCat.{0}} [Stable A] [Stable B] [Stable C]
variable {G : Graph} {J : Type} {m : Seal.Mode} {p : J → Price A.triCat}
  {q : J → Price B.triCat} {r : J → Price C.triCat} {v : G.Rep A.Obj} {k l : ℝ}

namespace Bright

variable {I : Type} {z : I → A.Obj}

lemma reindex (b : Bright p z) {I' : Type} (e : I' → I) : Bright p (z ∘ e) :=
  fun x y => b (e x) (e y)

lemma iso (b : Bright p z) {z' : I → A.Obj} (e : ∀ i, z i ≅ z' i) : Bright p z' := by
  intro x y ε h
  obtain ⟨i,t,a,c⟩ := b x y ε h
  exact ⟨i,t,⟨(p i).high_iso a.1 (e x),(p i).low_iso a.2 (e x)⟩,
      (p i).high_iso c.1 (e y),(p i).low_iso c.2 (e y)⟩

lemma map (b : Bright p z) {F : Enh A B} (a : Speed p q k F) : Bright q (F.ob ∘ z) := by
  intro x y ε h
  obtain ⟨i,t,hx,hy⟩ := b x y ε h
  exact ⟨i,t,⟨(a i).high hx.1,(a i).low hx.2⟩,(a i).high hy.1,(a i).low hy.2⟩

lemma faithful (b : Bright p z) {F : Enh A B} (a : Speed p q 1 F)
    (x y) {f g : z x ⟶ z y} : F.h.map f = F.h.map g → f = g := by
  obtain ⟨i,t,hx,hy⟩ := b x y 1 one_pos
  exact Fock.faithful_heart (Pace.one.mp (a i)) hx hy f g

end Bright

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
