module

public import OAI.NumberTheory.Langlands.PagesDefs

/-!
# Equiprobable outcomes

`Equip f` says fibers all have equal cardinality (including outside the image).
Equivalently `f` literally reads a block of digits in a bijective encoding.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands

open Function

variable {α β γ δ : Type}

/-- A map out of a finite set is uniform: it projects away independent data. -/
def Equip (f : α → β) : Prop :=
  ∃ (S : Type) (e : α ≃ β × S), ∀ x, f x = (e x).1

namespace Equip

variable {f : α → β} {g : β → γ}

theorem prod_fst : Equip (@Prod.fst α β) := ⟨β, .refl _, fun _ ↦ rfl⟩

theorem prod_snd : Equip (@Prod.snd α β) := ⟨α, .prodComm .., fun _ ↦ rfl⟩

theorem equiv (e : α ≃ β) : Equip e :=
  ⟨Unit, e.trans (Equiv.prodPUnit β).symm, fun _ ↦ rfl⟩

theorem of_bijective {f : α → β} (h : Bijective f) : Equip f :=
  equiv (.ofBijective _ h)

theorem surjective [Nonempty α] (hf : Equip f) : Surjective f := by
  obtain ⟨S, e, h⟩ := hf
  intro b
  exact ⟨e.symm (b, (e (Classical.ofNonempty)).2), by rw [h, e.apply_symm_apply]⟩

theorem comp (hg : Equip g) (hf : Equip f) : Equip (g ∘ f) := by
  obtain ⟨R, e, he⟩ := hf
  obtain ⟨S, u, hu⟩ := hg
  refine ⟨S × R, e.trans ((u.prodCongr (.refl _)).trans (.prodAssoc ..)), fun x ↦ ?_⟩
  rw [comp_apply, he, hu]
  rfl

theorem prodMap {f : α → γ} {g : β → δ} (hf : Equip f) (hg : Equip g) :
    Equip (Prod.map f g) := by
  obtain ⟨R, e, he⟩ := hf
  obtain ⟨S, u, hu⟩ := hg
  refine ⟨R × S, (e.prodCongr u).trans (.prodProdProdComm ..), fun (x, y) ↦ ?_⟩
  rw [Prod.map_apply, he, hu]
  rfl

private def fiberEquiv {S : Type} (e : α ≃ β × S) (h : ∀ x, f x = (e x).1) (b : β) :
    {x // f x = b} ≃ S where
  toFun x := (e x).2
  invFun s := ⟨e.symm (b, s), by rw [h, e.apply_symm_apply]⟩
  left_inv x := Subtype.ext <| e.injective <| by
    rw [e.apply_symm_apply]
    exact Prod.ext (x.2.symm.trans (h x)) rfl
  right_inv s := congrArg Prod.snd (e.apply_symm_apply (b, s))

theorem card_preimage (hf : Equip f) (b b' : β) :
    Nat.card {x // f x = b} = Nat.card {x // f x = b'} := by
  obtain ⟨S, e, he⟩ := hf
  exact Nat.card_congr ((fiberEquiv e he b).trans (fiberEquiv e he b').symm)

theorem of_card_preimage [Finite α]
    (h : ∀ b b', Nat.card {x // f x = b} = Nat.card {x // f x = b'}) : Equip f := by
  cases isEmpty_or_nonempty β
  · exact of_bijective ⟨fun {x} ↦ isEmptyElim (f x), isEmptyElim⟩
  let S := {x // f x = Classical.ofNonempty}
  let e (b : β) : {x // f x = b} ≃ S := (Finite.card_eq.mp (h b _)).some
  exact ⟨S, (Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight e).trans (.sigmaEquivProd ..)), fun _ ↦ rfl⟩

theorem balanced (hf : Equip f) : (Partn.ofFun f).Balanced := by
  intro x y
  have eq a : ((Partn.ofFun f).cell a).ncard = Nat.card {z // f z = f a} := by
    rw [show ((Partn.ofFun f).cell a) = {z | f z = f a} from Set.ext fun _ ↦ eq_comm]
    exact (Nat.card_coe_set_eq _).symm
  rw [eq, eq]
  exact hf.card_preimage ..

/-- Read an equiprobable output. -/
def read (hf : Equip f) : Reading α := ⟨.ofFun f, hf.balanced⟩

theorem read_same (hf : Equip f) (x y : α) : hf.read.part.same x y ↔ f x = f y := Iff.rfl

end Equip

/-- Reading labels are uniform. -/
theorem Reading.equip [Finite α] (p : Reading α) : Equip p.part.label := by
  have eq x : Nat.card {z // p.part.label z = p.part.label x} = (p.part.cell x).ncard := by
    have : p.part.cell x = {z | p.part.label z = p.part.label x} :=
      Set.ext fun _ ↦ Quotient.eq.symm.trans eq_comm
    rw [this]
    exact Nat.card_coe_set_eq _
  apply Equip.of_card_preimage
  intro b b'
  refine Quotient.inductionOn₂ b b' (fun x y ↦ ?_)
  change Nat.card {z // p.part.label z = p.part.label x} =
    Nat.card {z // p.part.label z = p.part.label y}
  rw [eq, eq]
  exact p.balanced ..

end OAI.NumberTheory.Langlands
