module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Txn.Rel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.Snip

/-!
# Carrying slide operations by transactions
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Txn
open CategoryTheory Limits SharedCat

variable {I J : Type*} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable {C D : Type*} [Category* C] [Category* D]
variable [Abelian C] [Abelian D]

variable {F : C ⥤ D} {τ σ : TMap T U}
variable {X X' : Sh I T C} {Y Y' : Sh J U D}
variable {S : Txn F τ X Y} {R : Txn F σ X' Y'}
variable {d d' : T} {e e' : U}
variable {f : Sat X X' d} {g : Sat Y Y' e}

lemma Rel.advance_of_mono (h : S.Rel R f g)
    (hx : Sat.Credit X' (d'-d)) (hy : Sat.Credit Y' (e'-e))
    (fee : Fee τ σ d' e')
    (mono : ∀ y : T, ∃ z, ∃ (le : y ≤ z), y - d' + d ≤ z ∧
      Mono ((Γ Y').map (homOfLE (σ.monotone le)))) :
    S.Rel R (f.advance d') (g.advance e') := by
  have ax : (f.advance d').Γ.Agrees f.Γ := (hx.agrees f).map _
  have ay : (g.advance e').Γ.Agrees g.Γ := (hy.agrees g).map _
  refine Rel.mk' fee fun x => ?_
  obtain ⟨z,le,hz,m⟩ := mono (x+d')
  rw [add_sub_cancel_right] at hz
  rw [← cancel_mono ((Γ Y').map (homOfLE (σ.monotone le))),Category.assoc,Category.assoc,
    ← R.naturality le,← F.map_comp_assoc,Sat.post,Sat.post,ax _ _ _ hz,ay _ _ _ (h.fee hz)]
  exact h.comm ..

lemma Rel.advance [F.PreservesMonomorphisms] (h : S.Rel R f g)
    (hx : Sat.Credit X' (d'-d)) (hy : Sat.Credit Y' (e'-e))
    (fee : Fee τ σ d' e') :
    S.Rel R (f.advance d') (g.advance e') := by
  apply h.advance_of_mono hx hy fee
  intro y
  obtain ⟨p,hp,le⟩ := hx.exists_regular
  refine ⟨_,le_add_of_nonneg_right p.2,(add_le_add_right le _).trans (by rw [←add_assoc,sub_add_cancel]),?_⟩
  have i : y ≤ y + p.val := le_add_of_nonneg_right p.2
  have := hp.mono_map (homOfLE i) le_rfl
  have : Mono ((Γ X').map (homOfLE i)) := by
    change Mono ((sections I C).map (X'.map (homOfLE i)))
    unfold sections
    infer_instance
  have e := R.naturality i
  have := congrArg (fun f => (R.app y).inv ≫ f) e
  simp only [Iso.inv_hom_id_assoc] at this
  rw [← this]
  infer_instance

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Txn
