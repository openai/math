module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Sprig
public import OAI.NumberTheory.Langlands.DG.Brand.BrandAcross
public import OAI.NumberTheory.Langlands.Price.Distance

/-!
# Groups of close prices; upgrading to full seal
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open CategoryTheory DG
open LatticeModifications

variable {A B C : DGCat.{0}} [Stable A] [Stable B] [Stable C]
variable {G : Graph} {J : Type} {m : Seal.Mode} {p : J → Price A.triCat}
  {q : J → Price B.triCat} {r : J → Price C.triCat} {v : G.Rep A.Obj} {k l : ℝ}

structure Choir (p : J → Price A.triCat) : Prop where
  complete (i) : (p i).Complete
  close (i i') : ∃ k, (p i).Close (p i') k

lemma Choir.rich (h : Choir p) : Rich m p :=
  fun i => ⟨fun _ => (h.complete i).direct, fun _ => (h.complete i).inverse⟩

lemma Choir.reindex (h : Choir p) {I : Type} (f : I → J) : Choir (p ∘ f) :=
  ⟨fun _ => h.complete _,fun _ _ => h.close _ _⟩

structure Stair (p : J → Price A.triCat) (q : J → Price B.triCat) (d : Enh A B) : Prop where
  speed : Speed p q 1 d
  rise {C : DGCat.{0}} [Stable C] {r : J → Price C.triCat}
    (h : Choir r) {F : Enh A C} {k : ℝ} (f : Speed p r k F) :
    ∃ G : Enh B C, ∃ m, Speed q r k G ∧ Brand.Fits m F (G.comp d)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
