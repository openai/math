module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.AGp
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Motive

/-! # Exactness for point-surjective extensions -/

public section

open OAI.AlgebraicGeometry.FunctionFieldBSD La Sel
open _root_.AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.AGp

lemma Extension.et {X S : Scheme} [IsLocallyNoetherian S]
    {A B D : AGp S} {f : A ⟶ B} {g : B ⟶ D}
    (h : Extension f g) (s : X ⟶ S) :
    AbSh.ShortExact (f.et s) (g.et s) :=
  ⟨fun _ => h.inj _, fun _ => h.exact _, fun _ => h.surj _⟩

variable {p : ℕ} [Fact p.Prime]
variable {A B D : AGp (Sp (G p))} {f : A ⟶ B} {g : B ⟶ D}

lemma Extension.pocket (h : Extension f g) :
    Pocket.ShortExact f.pocket g.pocket :=
  ⟨h.et _, fun _ => h.et _⟩

lemma Extension.pocketG (h : Extension f g) :
    Pocket.ShortExact f.pocketG g.pocketG :=
  ⟨h.et _, fun _ => h.et _⟩

end OAI.NumberTheory.Transcendence.AGp
