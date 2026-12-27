module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.SatDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cut
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import Mathlib.Data.List.Perm.Subperm

/-! # Ordinary quotient slots

Given a diagram `F` over an ordered group `T`, `QSlot F ps` is its ordinary quotient
diagram, killing all increases listed in `ps`. This is the underived operation:
pointwise, it just checks which arrows are killed; it makes sense even for non-regular
sequences, and even with only cokernels (no finite sums).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory CategoryTheory.Limits

namespace BSD.SharedCat

variable {T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T] [Category* C]
variable {F G H K : T ⥤ C} {d e : T}
variable {x y z : T} {ps qs : List (Cut T)} {p q : Cut T} {A B : C}

namespace QSlot

/-- Increase by `p`, ending at `x`. -/
abbrev inc (F : T ⥤ C) (p : Cut T) (x : T) : F.obj (x - p) ⟶ F.obj x :=
  F.map (homOfLE <| sub_le_self _ p.2)

/-- Increase by `p` is injective. -/
def Reg (F : T ⥤ C) (p : Cut T) : Prop :=
  ∀ x, Mono (inc F p x)

variable [HasZeroMorphisms C]

/-- Increase by `p` is zero. -/
def Killed (F : T ⥤ C) (p : Cut T) : Prop :=
  ∀ x, inc F p x = 0

/-- A map annihilates the increases in `ps`. -/
def Kills (F : T ⥤ C) (ps : List (Cut T)) {x : T} (f : F.obj x ⟶ B) : Prop :=
  ∀ p ∈ ps, inc F p x ≫ f = 0

/-- The universal property at one grade. -/
structure IsProjection (F : T ⥤ C) (ps : List (Cut T)) {x : T} (f : F.obj x ⟶ A) :
    Prop where
  kills : Kills F ps f
  epi : Epi f
  factors {B : C} (g : F.obj x ⟶ B) (hg : Kills F ps g) : ∃ h : A ⟶ B, f ≫ h = g

/-- A natural projection `f` presenting an ordinary quotient slot. -/
def IsQuotient (F : T ⥤ C) (ps : List (Cut T)) {G : T ⥤ C} (f : F ⟶ G) : Prop :=
  ∀ x, IsProjection F ps (f.app x)

lemma IsQuotient.kills {f : F ⟶ G} (h : IsQuotient F ps f) (x : T) :
    Kills F ps (f.app x) :=
  (h x).kills

lemma IsQuotient.epi {f : F ⟶ G} (h : IsQuotient F ps f) : Epi f := by
  have := fun x => (h x).epi
  exact NatTrans.epi_of_epi_app f

lemma IsQuotient.killed {f : F ⟶ G} (h : IsQuotient F ps f) (hp : p ∈ ps) :
    Killed G p := by
  intro x
  have := (h (x - p)).epi
  rw [← cancel_epi (f.app (x - p)), comp_zero, ← f.naturality]
  exact h.kills x p hp

lemma isQuotient_nil (F : T ⥤ C) : IsQuotient F [] (𝟙 F) :=
  fun _ =>
    { kills := by simp [Kills]
      epi := by simp; infer_instance
      factors := fun g _ => ⟨g, Category.id_comp _⟩ }

/-- Compose quotient projections (new cuts first). -/
lemma IsQuotient.comp {f : F ⟶ G} {g : G ⟶ H} (hf : IsQuotient F ps f)
    (hg : IsQuotient G qs g) : IsQuotient F (qs ++ ps) (f ≫ g) := by
  intro x
  simp only [NatTrans.comp_app]
  constructor
  · intro p hp
    rcases List.mem_append.mp hp with hp|hp
    · rw [f.naturality_assoc, hg.kills x p hp, comp_zero]
    · rw [← Category.assoc, hf.kills x p hp, zero_comp]
  · have := (hf x).epi
    have := (hg x).epi
    infer_instance
  · intro B u hu
    obtain ⟨v, hv⟩ := (hf x).factors u (fun p hp => hu p (List.mem_append_right _ hp))
    have hv' : Kills G qs v := by
      intro p hp
      have := (hf (x - p)).epi
      rw [← cancel_epi (f.app (x - p)), comp_zero, ← f.naturality_assoc, hv]
      exact hu p (List.mem_append_left _ hp)
    obtain ⟨w, hw⟩ := (hg x).factors v hv'
    exact ⟨w, by rw [Category.assoc, hw, hv]⟩

variable [HasCokernels C]

/-- Single-cut slot, by pointwise cokernels. -/
def single (F : T ⥤ C) (p : Cut T) : T ⥤ C where
  obj x := cokernel (inc F p x)
  map a :=
    cokernel.map _ _ (F.map (homOfLE (sub_le_sub_right a.le _))) (F.map a)
      (by rw [← F.map_comp, ← F.map_comp]; rfl)
  map_id x := by
    rw [← cancel_epi (cokernel.π _)]
    rw [cokernel.π_desc, F.map_id, Category.id_comp, Category.comp_id]
  map_comp a b := by
    rw [← cancel_epi (cokernel.π _)]
    rw [cokernel.π_desc, F.map_comp_assoc, cokernel.π_desc_assoc, Category.assoc, cokernel.π_desc]

def singleπ (F : T ⥤ C) (p : Cut T) : F ⟶ single F p where
  app x := cokernel.π (inc F p x)
  naturality _ _ _ := (cokernel.π_desc ..).symm

lemma single_isQuotient (F : T ⥤ C) (p : Cut T) :
    IsQuotient F [p] (singleπ F p) := by
  intro x
  constructor
  · rintro q h
    obtain rfl := List.mem_singleton.mp h
    exact cokernel.condition _
  · exact inferInstanceAs (Epi (cokernel.π _))
  · exact fun g hg => ⟨cokernel.desc _ _ (hg p (by simp)), cokernel.π_desc ..⟩

end QSlot

variable [HasZeroMorphisms C] [HasCokernels C]

/-- The ordinary quotient slot. -/
def QSlot (F : T ⥤ C) : List (Cut T) → (T ⥤ C) :=
  List.rec F (fun p _ G => QSlot.single G p)

namespace QSlot

/-- Quotient projection. -/
def π (F : T ⥤ C) : (ps : List (Cut T)) → F ⟶ QSlot F ps :=
  List.rec (show F ⟶ QSlot F [] from 𝟙 F)
    (fun p ps prev => prev ≫ singleπ (QSlot F ps) p)

lemma π_isQuotient (F : T ⥤ C) (ps : List (Cut T)) :
    IsQuotient F ps (π F ps) := by
  induction ps with
  | nil => exact isQuotient_nil F
  | cons p ps ih => exact ih.comp (single_isQuotient _ p)

lemma π_isProjection (F : T ⥤ C) (ps : List (Cut T)) (x : T) :
    IsProjection F ps ((π F ps).app x) :=
  π_isQuotient F ps x

instance epi_π (F : T ⥤ C) (ps : List (Cut T)) : Epi (π F ps) :=
  (π_isQuotient F ps).epi

instance epi_π_app (F : T ⥤ C) (ps : List (Cut T)) (x : T) :
    Epi ((π F ps).app x) :=
  (π_isProjection F ps x).epi

lemma π_kills (F : T ⥤ C) (ps : List (Cut T)) (x : T) :
    Kills F ps ((π F ps).app x) :=
  (π_isProjection F ps x).kills

lemma killed (F : T ⥤ C) (hp : p ∈ ps) : Killed (QSlot F ps) p :=
  (π_isQuotient F ps).killed hp

open List in
/-- Regularity, required for every ordering (and hence on every subsequence). -/
def Regular (F : T ⥤ C) (ps : List (Cut T)) : Prop :=
  ∀ p qs, p :: qs <+~ ps → Reg (QSlot F qs) p

lemma nil (F : T ⥤ C) : QSlot F [] = F := rfl

lemma cons (F : T ⥤ C) (p : Cut T) (ps : List (Cut T)) :
    QSlot F (p :: ps) = single (QSlot F ps) p := rfl

lemma π_nil (F : T ⥤ C) : π F [] = 𝟙 F := rfl

lemma π_cons (F : T ⥤ C) (p : Cut T) (ps : List (Cut T)) :
    π F (p :: ps) = π F ps ≫ singleπ (QSlot F ps) p := rfl

end QSlot

end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
