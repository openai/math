module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.RowSES
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Retract.RetractMore

/-!
Transfer of exact rows to retracts.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat

open _root_.OAI.NumberTheory.BirchSwinnertonDyer


open _root_.CategoryTheory CategoryTheory Limits

variable {I : Type*} {C : Type*} [Category* C] [Abelian C]

lemma RowSES.of_retract [Finite I]
    {X X' Y Y' : C} {W W' : I → C}
    {f : ∀ i, X ⟶ W i} {g : ∀ i, W i ⟶ Y} {f' : ∀ i, X' ⟶ W' i} {g' : ∀ i, W' i ⟶ Y'}
    (u : Retract X X') (r : ∀ i, Retract (W i) (W' i)) (v : Retract Y Y')
    (h : RowSES f' g')
    (hf : ∀ i, u.Comm (r i) (f i) (f' i))
    (hg : ∀ i, (r i).Comm v (g i) (g' i)) :
    RowSES f g := by
  intro _ p
  let q := Parts.pi W'
  let t : Retract _ _ := {
    i := p.diag q (fun i => (r i).i)
    r := q.diag p (fun i => (r i).r)
    retract := p.ι_ext fun i => by rw [Parts.ι_diag_assoc, Parts.ι_diag]; simp
  }
  refine Retract.Comm.isSES (p:=u) (q:=t) (r:=v) ⟨?_,?_⟩ ⟨?_,?_⟩ (h q)
  · refine q.π_ext fun i => ?_
    dsimp only [t]
    rw [Category.assoc, Category.assoc, q.lift_π, p.diag_π, p.lift_π_assoc, (hf i).i]
  · refine p.π_ext fun i => ?_
    dsimp only [t]
    rw [Category.assoc, Category.assoc, p.lift_π, q.diag_π, q.lift_π_assoc, (hf i).r]
  · refine p.ι_ext fun i => ?_
    dsimp only [t]
    rw [p.ι_diag_assoc, p.ι_desc_assoc, q.ι_desc, (hg i).i]
  · refine q.ι_ext fun i => ?_
    dsimp only [t]
    rw [q.ι_desc_assoc, q.ι_diag_assoc, p.ι_desc, (hg i).r]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat
