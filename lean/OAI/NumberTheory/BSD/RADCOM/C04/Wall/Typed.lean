module
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Mark

/-!
# Well-typedness on the domain

It can be useful to know well-typedness of wall (or marker)
arrows separately from all other properties, e.g., to derive properties
by transport through isomorphisms. Note that `Iso` does not itself
express typedness of wall arrows.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.WallRep

open Sheet
variable {C : Sheet} {J : Type}

structure Typed (W : WallRep C J) (D : WallDom) : Prop where
  on {A} {p : Wall J} : D.Valid A → D.Step p →
    W.d p A :ₒ W.X A ⟶ W.X (A + p.wt)

variable {T : Tower}

structure MarkTyped (W : WallRep C J) (D : WallDom) (P : HMat ℕ → Prop)
    (m : MarkMap T C) : Prop where
  on {A H s} : D.Valid A → P H → s ∈ T.H H →
    m H A s :ₒ W.X A ⟶ W.X (A + H)

variable {W : WallRep C J} {D : WallDom} {P : HMat ℕ → Prop} {m : MarkMap T C}

theorem Laws.typed (h : W.Laws D) : W.Typed D := ⟨h.on⟩

theorem MarkLaws.typed (h : W.MarkLaws D P m) : W.MarkTyped D P m := ⟨h.on⟩

end OAI.NumberTheory.BSD.RADCOM.WallRep
