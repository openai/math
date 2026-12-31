module

public import OAI.NumberTheory.Langlands.AG.GD.Cart
public import OAI.NumberTheory.Langlands.AG.QIdeal.Zeros
public import OAI.NumberTheory.Langlands.AG.GD.Invariance

/-! # Invariant ideals -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {X Y : Space k} {G : GD X} {H : GD Y}


/-- Every invariant closed subset is cut by an invariant ideal of finite type. -/
def GD.Trim (G : GD X) : Prop :=
  ∀ ⦃s⦄, IsClosed s → G.Stable s → ∃ I : QIdeal X, G.KeepsIdeal I ∧ I.FG ∧ I.vanishing = s

namespace GD.KeepsIdeal
open QIdeal
variable {I : QIdeal X} (h : G.KeepsIdeal I)
include h

lemma edge {A} {x y : X A} {a} (e : G.Edge a x y) :
    I.val x = I.val y := by
  rw [← e.src, ← e.tgt]
  exact congrArg (fun J : QIdeal G.arr => J.val a) h

lemma stable : G.Stable I.vanishing := by
  intro p
  rw [← Set.mem_preimage,← Set.mem_preimage (f := ptMap G.tgt)]
  rw [← vanishing_pull,← vanishing_pull,h]

lemma cart : (G.restrictMap I.zeros.ι).Cart := by
  refine GD.restrict_cart_of_point (fun {A} a x e =>
    ⟨⟨G.tgt.app a,(h.edge (a := a) ⟨e,rfl⟩).symm.trans x.2⟩, rfl⟩)

end GD.KeepsIdeal
end OAI.NumberTheory.Langlands.AG
