module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Descend

/-! # Additivity of passing a Sat arrow to a QSlot -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat
open CategoryTheory Limits QSlot

variable {T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable [Category* C] [Preadditive C] [HasCokernels C]
variable {F G : T ⥤ C} {d : T} (f g : Sat F G d) (ps : List (Cut T))

lemma qslot_nil : f.qslot [] = f := by
  ext x y h
  have he := f.π_qslot [] x y h
  exact (Category.id_comp _).symm.trans (he.trans (Category.comp_id _))

lemma descend_nil (hF : Restr F [] ps) (hG : Restr G [] ps) :
    descend (F:=F) (G:=G) (ps:=[]) f hF hG = f.qslot ps := by
  simpa only [qslot_nil] using descend_qslot f hF hG

@[simp]
lemma add_qslot : (f+g).qslot ps = f.qslot ps + g.qslot ps := by
  ext x y h
  rw [← cancel_epi ((π F ps).app x), π_qslot, add_app, add_app,
    Preadditive.comp_add, π_qslot, π_qslot, Preadditive.add_comp]

@[simps]
def qslotHom (ps : List (Cut T)) : Sat F G d →+ Sat (QSlot F ps) (QSlot G ps) d :=
  ⟨⟨fun f => f.qslot ps, zero_qslot ps⟩, fun _ _ => add_qslot ..⟩

@[simp] lemma neg_qslot : (-f).qslot ps = -(f.qslot ps) :=
  map_neg (qslotHom ps) f

@[simp] lemma sub_qslot : (f-g).qslot ps = f.qslot ps - g.qslot ps :=
  map_sub (qslotHom ps) f g

@[simp] lemma nsmul_qslot (n : ℕ) : (n • f).qslot ps = n • f.qslot ps :=
  map_nsmul (qslotHom ps) _ _

@[simp] lemma zsmul_qslot (n : ℤ) : (n • f).qslot ps = n • f.qslot ps :=
  map_zsmul (qslotHom ps) _ _

@[simp] lemma sum_qslot {ι : Type*} (s : Finset ι) (f : ι → Sat F G d) :
    (∑ i ∈ s, f i).qslot ps = ∑ i ∈ s, (f i).qslot ps :=
  map_sum (qslotHom ps) f s

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat
