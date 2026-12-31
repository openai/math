module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle.Spotlit
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Nick

/-!
# Enhanced markedness
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle

open CategoryTheory LatticeModifications Cache DG

variable {M : Type} [GeneralizedBooleanAlgebra M] {P : M → Prop}
 {X Y Z : DGCat.{0}} {r : M → Nick M X Y}

namespace Spotlit

lemma pre (h : Spotlit P r) (f : Enh Z X) :
    Spotlit P (fun m => (r m).pre f) :=
  h.map (f.pre Y).h

lemma post (h : Spotlit P r) (f : Enh Y Z) :
    Spotlit P (fun m => (r m).post f) :=
  h.map (f.post _).h

lemma eval (h : Spotlit P r) (x : X.Obj) :
    Spotlit P (fun m => (r m).eval x) :=
  h.map (vert Y x).h

end Spotlit

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle
