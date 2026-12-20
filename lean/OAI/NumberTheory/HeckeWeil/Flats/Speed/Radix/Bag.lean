module
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Radix.Coin

/-!
# Permutation of records
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Speed.Radix

open scoped Classical

variable {I J K α β : Type}

lemma pop_congr (e : I ≃ J) {a : I → Prop} {b : J → Prop}
    (h : ∀ i, a i ↔ b (e i)) : pop a = pop b :=
  Nat.card_congr (e.subtypeEquiv h)

/-- Same bag of records. -/
def Same (x : I → α) (y : J → α) : Prop :=
  ∃ e : I ≃ J, ∀ i, x i = y (e i)

variable {x : I → α} {y : J → α} {z : K → α}

lemma Same.refl (x : I → α) : Same x x :=
  ⟨.refl _, fun _ => rfl⟩

lemma Same.pull (x : I → α) (e : J ≃ I) : Same (fun j => x (e j)) x :=
  ⟨e, fun _ => rfl⟩

lemma Same.map (h : Same x y) (f : α → β) :
    Same (fun i => f (x i)) (fun j => f (y j)) :=
  let ⟨e, p⟩ := h
  ⟨e, fun i => congrArg f (p i)⟩

lemma Same.symm (h : Same x y) : Same y x :=
  let ⟨e, p⟩ := h
  ⟨e.symm, fun j => by rw [p, e.apply_symm_apply]⟩

lemma Same.trans (h : Same x y) (g : Same y z) : Same x z :=
  let ⟨e, p⟩ := h
  let ⟨f, q⟩ := g
  ⟨e.trans f, fun i => (p i).trans (q _)⟩

lemma Same.pop (h : Same x y) (p : α → Prop) :
    pop (fun i => p (x i)) = pop (fun j => p (y j)) :=
  let ⟨e, q⟩ := h
  pop_congr e (fun i => by rw [q])

lemma Same.row {x : I × J → α} {y : I × K → α}
    (h : ∀ i, Same (fun j => x (i, j)) (fun k => y (i, k))) :
    Same x y := by
  choose e p using h
  exact ⟨Equiv.prodShear (.refl _) e, fun ij => p ij.1 ij.2⟩

end OAI.NumberTheory.HeckeWeil.Flats.Speed.Radix
