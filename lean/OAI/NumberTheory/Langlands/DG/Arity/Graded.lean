module

public import OAI.NumberTheory.Langlands.DG.DGCat.Shift.ExtShift
public import OAI.NumberTheory.Langlands.DG.Arity.Diag
public import OAI.NumberTheory.Langlands.DG.StableDiag

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Arity

open CategoryTheory Limits

variable {I : Type}

open DGCat

variable {C : DGCat} {n : I → ℤ} {X : I → C.Obj} {Y : C.Obj}

/-- Graded coproduct. -/
def GSums (j : ∀ i, C.Ext (X i) Y (n i)) : Prop :=
  ∀ Z, Function.Bijective (fun f : Y ⟶ Z => fun i => (j i).post f)

/-- Graded product. -/
def GProds (p : ∀ i, C.Ext Y (X i) (n i)) : Prop :=
  ∀ Z, Function.Bijective (fun f : Z ⟶ Y => fun i => (p i).pre f)

theorem gsums_iff (j : ∀ i, C.Ext (X i) Y (n i)) (s : ∀ i, C.Shift (X i) (-n i)) :
    GSums j ↔ Sums (fun i => (s i).source Y (j i)) := by
  apply forall_congr'
  intro Z
  let e := Equiv.piCongrRight (fun i => ((s i).source Z).toEquiv)
  have h : (fun f : Y ⟶ Z => fun i => (s i).source Y (j i) ≫ f) =
      e ∘ (fun f : Y ⟶ Z => fun i => (j i).post f) :=
    funext fun _ => funext fun _ => (Shift.source_post ..).symm
  rw [h,e.bijective.of_comp_iff']

theorem gprods_iff (p : ∀ i, C.Ext Y (X i) (n i)) (s : ∀ i, C.Shift (X i) (n i)) :
    GProds p ↔ Prods (fun i => (s i).target Y (p i)) := by
  apply forall_congr'
  intro Z
  let e := Equiv.piCongrRight (fun i => ((s i).target Z).toEquiv)
  have h : (fun f : Z ⟶ Y => fun i => f ≫ (s i).target Y (p i)) =
      e ∘ (fun f : Z ⟶ Y => fun i => (p i).pre f) :=
    funext fun _ => funext fun _ => (Shift.target_pre ..).symm
  rw [h,e.bijective.of_comp_iff']

theorem gprods_vertex {K : Shape} [Stable C] [HasProducts.{0} C.Obj]
    {X : I → Diag K C} {Y} (p : ∀ i, (K ⤇ C).Ext Y (X i) (n i)) :
    GProds p ↔ ∀ k : K.Obj, GProds (fun i => (vert C k).extMap (p i)) := by
  let s i := (K ⤇ C).shift (X i) (n i)
  rw [gprods_iff p s,prods_atV]
  apply forall_congr'
  intro k
  rw [gprods_iff _ (fun i => (s i).map (vert C k))]
  apply iff_of_eq
  apply congrArg Prods
  exact funext (fun i => ((s i).map_target Y (vert C k) (p i)).symm)

end Arity
end OAI.NumberTheory.Langlands.DG
