module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DiagramBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DMat.Biprod
public import Mathlib.Basic.Finite.Sum

/-!
# Binary coproduct / product of diagrams

A biproduct via disjoint union on vertices and block diagonal differential.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia

open CategoryTheory

universe v u

variable {C : Type u} [Category.{v} C]
variable (D E : Dia C)

abbrev plusBi := DMat.sumBiprod D.X E.X


@[instance_reducible]
def plusShape : Index :=
  .many (D.I ⊕ E.I) (Sum.rec D.deg E.deg)

lemma plus_inl_deg :
    (D.plusBi E).inl.Deg D.deg (D.plusShape E).deg 0 :=
  .inl (fun _ => (add_zero _).symm)

lemma plus_inr_deg :
    (D.plusBi E).inr.Deg E.deg (D.plusShape E).deg 0 :=
  .inr (fun _ => (add_zero _).symm)

lemma plus_fst_deg :
    (D.plusBi E).fst.Deg (D.plusShape E).deg D.deg 0 :=
  .fst (fun _ => (add_zero _).symm)

lemma plus_snd_deg :
    (D.plusBi E).snd.Deg (D.plusShape E).deg E.deg 0 :=
  .snd (fun _ => (add_zero _).symm)

/-- Binary biproduct. -/
@[instance_reducible]
def plus : Dia C where
  shape := D.plusShape E
  X := DMat.join D.X E.X
  δ := (D.plusBi E).block (D.plusBi E) D.δ E.δ
  δ_deg := (D.plusBi E).deg_descend (plus_fst_deg D E) (plus_snd_deg D E)
    (D.δ_deg.seq (plus_inl_deg D E)) (E.δ_deg.seq (plus_inr_deg D E))
  δδ := by
    apply (D.plusBi E).ext
    · rw [DMat.after ((D.plusBi E).inl_block ..),DMat.seq_assoc,DMat.Biprod.inl_block,
          DMat.after D.δδ]
      simp
    · rw [DMat.after ((D.plusBi E).inr_block ..),DMat.seq_assoc,DMat.Biprod.inr_block,
          DMat.after E.δδ]
      simp

@[instance_reducible]
def inl : D ⟶ᵈ D.plus E :=
  Hom.mk₀ _ (plus_inl_deg D E) (((D.plusBi E).inl_block ..).symm)

@[instance_reducible]
def inr : E ⟶ᵈ D.plus E :=
  Hom.mk₀ _ (plus_inr_deg D E) (((D.plusBi E).inr_block ..).symm)

@[instance_reducible]
def plusFst : D.plus E ⟶ᵈ D :=
  Hom.mk₀ _ (plus_fst_deg D E) ((D.plusBi E).block_fst ..)

@[instance_reducible]
def plusSnd : D.plus E ⟶ᵈ E :=
  Hom.mk₀ _ (plus_snd_deg D E) ((D.plusBi E).block_snd ..)

@[simp] lemma inl_fst : D.inl E ≫ᵈ D.plusFst E = D.id :=
  Hom.ext (D.plusBi E).inl_fst

@[simp] lemma inl_snd : D.inl E ≫ᵈ D.plusSnd E = 0 :=
  Hom.ext (D.plusBi E).inl_snd

@[simp] lemma inr_fst : D.inr E ≫ᵈ D.plusFst E = 0 :=
  Hom.ext (D.plusBi E).inr_fst

@[simp] lemma inr_snd : D.inr E ≫ᵈ D.plusSnd E = E.id :=
  Hom.ext (D.plusBi E).inr_snd

lemma plus_total : D.plusFst E ≫ᵈ D.inl E + D.plusSnd E ≫ᵈ D.inr E = (D.plus E).id :=
  Hom.ext (D.plusBi E).total

variable {D E} {A : Dia C}

@[instance_reducible]
def plusDesc (f : D ⟶ᵈ A) (g : E ⟶ᵈ A) : D.plus E ⟶ᵈ A :=
  D.plusFst E ≫ᵈ f + D.plusSnd E ≫ᵈ g

@[instance_reducible]
def plusLift (f : A ⟶ᵈ D) (g : A ⟶ᵈ E) : A ⟶ᵈ D.plus E :=
  f ≫ᵈ D.inl E + g ≫ᵈ D.inr E

@[simp] lemma inl_desc (f : D ⟶ᵈ A) (g : E ⟶ᵈ A) : D.inl E ≫ᵈ plusDesc f g = f :=
  Hom.ext ((D.plusBi E).inl_descend ..)

@[simp] lemma inr_desc (f : D ⟶ᵈ A) (g : E ⟶ᵈ A) : D.inr E ≫ᵈ plusDesc f g = g :=
  Hom.ext ((D.plusBi E).inr_descend ..)

@[simp] lemma lift_fst (f : A ⟶ᵈ D) (g : A ⟶ᵈ E) : plusLift f g ≫ᵈ D.plusFst E = f :=
  Hom.ext ((D.plusBi E).lift_fst ..)

@[simp] lemma lift_snd (f : A ⟶ᵈ D) (g : A ⟶ᵈ E) : plusLift f g ≫ᵈ D.plusSnd E = g :=
  Hom.ext ((D.plusBi E).lift_snd ..)

lemma plus_ext {f g : D.plus E ⟶ᵈ A}
    (l : D.inl E ≫ᵈ f = D.inl E ≫ᵈ g)
    (r : D.inr E ≫ᵈ f = D.inr E ≫ᵈ g) :
    f = g :=
  Hom.ext ((D.plusBi E).ext (congrArg Hom.mat l) (congrArg Hom.mat r))

lemma plus_coext {f g : A ⟶ᵈ D.plus E}
    (l : f ≫ᵈ D.plusFst E = g ≫ᵈ D.plusFst E)
    (r : f ≫ᵈ D.plusSnd E = g ≫ᵈ D.plusSnd E) :
    f = g :=
  Hom.ext ((D.plusBi E).ext' (congrArg Hom.mat l) (congrArg Hom.mat r))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia
