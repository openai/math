module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Statement
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SharpDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Geo


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

structure Joint.Full {u : Factorial} (J : Joint u) : Prop where
  geom (P : Pencil) : P.IsGeom → J.admits P
  sharp : J.W.square.IsSharp 1
  dummy (p) (x : JetIndex) : ¬ x.1.P.IsGeom → J.j p x = 0

section

variable {κ : Type*} (P : κ → Pencil) (a : κ → ℚ)
variable (hg : ∀ k, (P k).IsGeom) (ha : ∀ k, 0 < a k) (tag : κ ↪ ℕ)
include hg ha

/-- Assign inputs at distinct slots using tags (even when inputs repeat). -/
def PencilSlot.tagged : κ ↪ PencilSlot where
  toFun k := ⟨P k, (hg k).coded, a k, ha k, tag k⟩
  inj' _ _ he := tag.injective (congrArg PencilSlot.tag he)


lemma Joint.Full.tagged {u : Factorial} {J : Joint u} (h : J.Full)
    {ι : Type} [Finite ι] (f : ι ↪ κ) (p : Pole) :
    J.W.Displays (P ∘ f) p (fun i x => J.j p ⟨PencilSlot.tagged P a hg ha tag (f i), x⟩)
      u (a ∘ f) 1 :=
  J.displays (f.trans (PencilSlot.tagged P a hg ha tag)) (fun i => h.geom _ (hg (f i))) p

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
