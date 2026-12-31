module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Rod
public import OAI.NumberTheory.Langlands.LatticeModifications.Aglet

/-! # Detection and echo notation -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel

open scoped Ac

open _root_.CategoryTheory LatticeModifications DG Emission Supply PIT

abbrev echoMoon {I J : Type} (f : J → I) (a : Aglet I) : Aglet J :=
  ⟨a.w ∘ f, a.width⟩

abbrev echoGrain {I J : Type} (f : J → I) {A : I → Ac.{0}}
    (w : Grain A) : Grain (A ∘ f) :=
  ⟨w.w ∘ f, w.width, fun j => w.aux (f j)⟩

namespace Rod

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
  {I : Type} {S : Theme I} {U : UFrame I} {x : Years K S}
  {F : Face} {m : S.Records}

def Detects {Z : DGCat.{0}} (θ : hall U x F m ⟶ Z) :=
  ∀ {X Y} (f : X ⟶ Y), IsIso (θ.h.map f) → IsIso f

end Rod
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel
