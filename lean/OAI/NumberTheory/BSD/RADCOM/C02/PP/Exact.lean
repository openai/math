module
public import OAI.NumberTheory.BSD.RADCOM.C02.PP.TileBasic

/-! # Balanced grading calculus -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.PP

open Mat

variable {ι : Type 1} {A B C D S T Z : Rows ι}

/-! ## Block isomorphisms -/

namespace Iso

def sumAssoc (A B C : Rows ι) : Iso ((A.sum B).sum C) (A.sum (B.sum C)) where
  hom := pair (fst ⋄ fst) (pair (snd ⋄ fst) snd)
  inv := pair (pair fst (fst ⋄ snd)) (snd ⋄ snd)
  inv_hom := by repeat' apply ext_into
                all_goals simp
  hom_inv := by repeat' apply ext_into
                all_goals simp

def sumSwap (A B : Rows ι) : Iso (A.sum B) (B.sum A) where
  hom := pair snd fst
  inv := pair snd fst
  inv_hom := by apply ext_into <;> simp
  hom_inv := by apply ext_into <;> simp

def shuffle (A B C D : Rows ι) :
    Iso ((A.sum B).sum (C.sum D)) ((A.sum C).sum (B.sum D)) where
  hom := pair (pair (fst ⋄ fst) (fst ⋄ snd)) (pair (snd ⋄ fst) (snd ⋄ snd))
  inv := pair (pair (fst ⋄ fst) (fst ⋄ snd)) (pair (snd ⋄ fst) (snd ⋄ snd))
  inv_hom := by
    repeat' apply ext_into
    all_goals simp
  hom_inv := by
    repeat' apply ext_into
    all_goals simp

/-- Shear first row by a multiple of the second. -/
def shear (g : Mat B A) : Iso (A.sum B) (A.sum B) where
  hom := pair (fst + g ⋄ snd) snd
  inv := pair (fst - g ⋄ snd) snd
  inv_hom := by apply ext_into <;> simp
  hom_inv := by apply ext_into <;> simp

/-- Tensor distributivity. -/
def addProd (A B Z : Rows ι) :
    Iso ((A.sum B).prod Z) ((A.prod Z).sum (B.prod Z)) where
  hom := pair (fst ⊡ Mat.id) (snd ⊡ Mat.id)
  inv := inl ⊡ Mat.id ⋄ fst + inr ⊡ Mat.id ⋄ snd
  inv_hom := by
    simp only [add_comp, assoc, fst_pair, snd_pair, prod_comp_prod, id_comp]
    rw [← add_prod, biprod, id_prod_id]
  hom_inv := by
    apply ext_into
    · rw [fst_pair_assoc]
      simp
    · rw [snd_pair_assoc]
      simp

def prodAdd (Z A B : Rows ι) :
    Iso (Z.prod (A.sum B)) ((Z.prod A).sum (Z.prod B)) where
  hom := pair (Mat.id ⊡ fst) (Mat.id ⊡ snd)
  inv := Mat.id ⊡ inl ⋄ fst + Mat.id ⊡ inr ⋄ snd
  inv_hom := by
    simp only [add_comp, assoc, fst_pair, snd_pair, prod_comp_prod, id_comp]
    rw [← prod_add, biprod, id_prod_id]
  hom_inv := by
    apply ext_into
    · rw [fst_pair_assoc]
      simp
    · rw [snd_pair_assoc]
      simp

lemma addProd_pair (f : Mat S A) (g : Mat S B) (h : Mat T Z) :
    (addProd A B Z).hom ⋄ f.pair g ⊡ h = pair (f ⊡ h) (g ⊡ h) := by
  apply ext_into <;> simp [addProd]

lemma prodAdd_pair (h : Mat T Z) (f : Mat S A) (g : Mat S B) :
    (prodAdd Z A B).hom ⋄ h ⊡ f.pair g = pair (h ⊡ f) (h ⊡ g) := by
  apply ext_into <;> simp [prodAdd]

end Iso

variable [Nonempty ι]

/-- A balanced short exact sequence. -/
structure Grade (p : Mat S A) (i : Mat B S) : Prop where
  bal : Bal A B
  chart : ∃ e : Iso S (A.sum B), p = fst ⋄ e.hom ∧ i = e.inv ⋄ inr

/-- A projection with positive balanced complement. -/
def Proj (p : Mat S A) : Prop :=
  ∃ B, ∃ i : Mat B S, Grade p i

namespace Grade
variable {p : Mat S A} {i : Mat B S}

lemma proj (h : Grade p i) : Proj p := ⟨B, i, h⟩

lemma of_chart (bal : Bal A B) (e : Iso S (A.sum B)) :
    Grade (fst ⋄ e.hom) (e.inv ⋄ inr) :=
  ⟨bal, e, rfl, rfl⟩

lemma std (bal : Bal A B) : Grade (fst : Mat (A.sum B) A) inr := by
  simpa using of_chart bal (.refl _)

lemma mass_eq (h : Grade p i) : mass S = mass A + mass B := by
  obtain ⟨e, _⟩ := h.chart
  exact e.mass_eq.trans (mass_sum ..)

lemma left (h : Grade p i) : Bal S A := by
  obtain ⟨e, _⟩ := h.chart
  exact e.bal.trans h.bal.left

lemma right (h : Grade p i) : Bal S B := h.left.trans h.bal

lemma zero (h : Grade p i) : p ⋄ i = 0 := by
  obtain ⟨e, rfl, rfl⟩ := h.chart
  simp

lemma prod_right (h : Grade p i) (Z : Rows ι) :
    Grade (p ⊡ (Mat.id : Mat Z Z)) (i ⊡ (Mat.id : Mat Z Z)) := by
  obtain ⟨e, rfl, rfl⟩ := h.chart
  refine ⟨h.bal.prod .rfl, (e.prod (.refl _)).trans (.addProd ..), ?_, ?_⟩
  · simp [Iso.prod_hom, Iso.addProd]
  · simp [Iso.prod_inv, Iso.addProd]

lemma prod_left (h : Grade p i) (Z : Rows ι) :
    Grade ((Mat.id : Mat Z Z) ⊡ p) ((Mat.id : Mat Z Z) ⊡ i) := by
  obtain ⟨e, rfl, rfl⟩ := h.chart
  refine ⟨Bal.rfl.prod h.bal, ((Iso.refl _).prod e).trans (.prodAdd ..), ?_, ?_⟩
  · simp [Iso.prod_hom, Iso.prodAdd]
  · simp [Iso.prod_inv, Iso.prodAdd]

/-- Sum-kernel grade. -/
lemma shear (A : Rows ι) : Grade (fst + snd : Mat (A.sum A) A) (-inl + inr) := by
  refine ⟨.rfl, .shear .id, ?_, ?_⟩
  · simp [Iso.shear]
  · apply ext_into <;> simp [Iso.shear]

end Grade

namespace Proj

variable {p : Mat S A}

lemma of_chart (bal : Bal A B) (e : Iso S (A.sum B)) :
    Proj (fst ⋄ e.hom) := (Grade.of_chart bal e).proj

lemma chart (h : Proj p) :
    ∃ B, Bal A B ∧ ∃ e : Iso S (A.sum B), p = fst ⋄ e.hom := by
  obtain ⟨B,i,g⟩ := h
  obtain ⟨e,rfl,-⟩ := g.chart
  exact ⟨B,g.bal,e,rfl⟩

lemma bal (h : Proj p) : Bal S A := by
  obtain ⟨_,_,g⟩ := h
  exact g.left

lemma split (h : Proj p) : ∃ s : Mat A S, p ⋄ s = .id := by
  obtain ⟨_,_,e,rfl⟩ := h.chart
  exact ⟨e.inv ⋄ inl, by simp⟩

lemma std (bal : Bal A B) : Proj (fst : Mat (A.sum B) A) :=
  (Grade.std bal).proj

lemma std₂ (bal : Bal A B) : Proj (snd : Mat (A.sum B) B) := by
  simpa [Iso.sumSwap] using of_chart bal.symm (.sumSwap A B)

lemma add (A : Rows ι) : Proj (fst + snd : Mat (A.sum A) A) :=
  (Grade.shear A).proj

lemma pre (h : Proj p) (e : Iso T S) : Proj (p ⋄ e.hom) := by
  obtain ⟨B,b,f,rfl⟩ := h.chart
  rw [assoc]
  exact of_chart b (e.trans f)

lemma post (h : Proj p) (e : Iso A B) : Proj (e.hom ⋄ p) := by
  obtain ⟨C,b,f,rfl⟩ := h.chart
  simpa [Iso.diag_hom] using of_chart (e.bal.symm.trans b)
    (f.trans (e.diag (.refl _)))

lemma comp (h : Proj p) {q : Mat T S} (k : Proj q) : Proj (p ⋄ q) := by
  obtain ⟨B,b,e,rfl⟩ := h.chart
  obtain ⟨C,c,f,rfl⟩ := k.chart
  have ac := h.bal.symm.trans c
  simpa [Iso.sumAssoc, Iso.diag_hom] using of_chart (b.sum ac)
    ((f.trans (e.diag (.refl _))).trans (.sumAssoc ..))

lemma diag_right (h : Proj p) (b : Bal C A) :
    Proj ((Mat.id : Mat C C).diag p) := by
  obtain ⟨B,c,e,rfl⟩ := h.chart
  let f := ((Iso.refl C).diag e).trans (Iso.sumAssoc ..).symm
  have eq : (Mat.id : Mat C C).diag (fst ⋄ e.hom) = fst ⋄ f.hom := by
    apply ext_into <;> simp [f, Iso.diag_hom, Iso.sumAssoc]
  rw [eq]
  exact of_chart (b.right.trans c) f

lemma diag (h : Proj p) {q : Mat T C} (k : Proj q) (b : Bal A C) :
    Proj (p.diag q) := by
  obtain ⟨B,c,e,rfl⟩ := h.chart
  obtain ⟨D,d,f,rfl⟩ := k.chart
  let g := (e.diag f).trans (.shuffle ..)
  have eq : (fst ⋄ e.hom).diag (fst ⋄ f.hom) = fst ⋄ g.hom := by
    apply ext_into <;> simp [g, Iso.diag_hom, Iso.shuffle]
  rw [eq]
  exact of_chart ((b.left.trans c).sum (b.right.trans d)) g

lemma prod_right (h : Proj p) (Z : Rows ι) : Proj (p ⊡ (Mat.id : Mat Z Z)) := by
  obtain ⟨_,_,g⟩ := h
  exact (g.prod_right Z).proj

lemma prod_left (h : Proj p) (Z : Rows ι) : Proj ((Mat.id : Mat Z Z) ⊡ p) := by
  obtain ⟨_,_,g⟩ := h
  exact (g.prod_left Z).proj

lemma prod (h : Proj p) {q : Mat T B} (k : Proj q) : Proj (p ⊡ q) := by
  simpa using (h.prod_right B).comp (k.prod_left S)

end Proj
end OAI.NumberTheory.BSD.RADCOM.PP
