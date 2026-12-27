module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.Universal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.DualExists
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.DualAddHom

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open CategoryTheory Biext

namespace AV

variable {K : Type} [Field K] {A B C : AV K}

theorem poincare_isDuality (A : AV K) : A.poincare.IsDuality := by
  have h : ∃ P : Σ B : AV K, Biext A.toGS B.toGS, P.2.IsDuality :=
    let ⟨B,P,h⟩ := A.exists_dual
    ⟨⟨B,P⟩,h⟩
  change (chosenDual A).2.IsDuality
  rw [chosenDual, _root_.dite_eq_left h]
  exact h.choose_spec

theorem dualHom_isAdjoint (f : A.Hom B) :
    A.poincare.IsAdjoint B.poincare f (dualHom f) := by
  have h := (Universal.lift A.poincare_isDuality.1 B.poincare f).exists
  rw [dualHom, _root_.dite_eq_left h]; exact h.choose_spec

theorem dualHom_eq {f : A.Hom B} {g}
    (e : A.poincare.IsAdjoint B.poincare f g) : dualHom f = g :=
  Universal.unique A.poincare_isDuality.1 (dualHom_isAdjoint f) e

@[simp] theorem dualHom_id (A : AV K) : dualHom (𝟙 A.toGS) = 𝟙 _ :=
  dualHom_eq (.refl _)

@[simp] theorem dualHom_comp (f : A.Hom B) (g : B.Hom C) :
    dualHom (f ≫ g) = dualHom g ≫ dualHom f :=
  dualHom_eq ((dualHom_isAdjoint f).trans (dualHom_isAdjoint g))

theorem dualHom_injective (A B : AV K) :
    Function.Injective (dualHom (A:=A) (B:=B)) := by
  intro f g e
  apply Universal.unique B.poincare_isDuality.2 (dualHom_isAdjoint f).flip
  rw [e]
  exact (dualHom_isAdjoint g).flip

theorem dualHom_surjective (A B : AV K) :
    Function.Surjective (dualHom (A:=A) (B:=B)) := by
  intro f
  obtain ⟨g,e⟩ := (Universal.lift B.poincare_isDuality.2 A.poincare.flip f).exists
  exact ⟨g,dualHom_eq e.flip⟩

@[simp] theorem dualHom_zero (A B : AV K) : dualHom (0 : A.Hom B) = 0 := by
  obtain ⟨f,h⟩ := dualHom_surjective B B 0
  simpa [h] using dualHom_comp (0 : A.Hom B) f

/-! Preservation of addition follows formally because the category has
finite biproducts. We give the direct proof here. -/

section Plus

private theorem dualHom_add_aux (l r : B.Hom C) (p q : C.Hom B)
    (hl : l ≫ q = 0) (hr : r ≫ p = 0) (ht : p ≫ l + q ≫ r = 𝟙 _) :
    dualHom (p+q) = dualHom p + dualHom q := by
  obtain ⟨t,e⟩ := dualHom_surjective C B (dualHom p + dualHom q)
  suffices p + q = t from this ▸ e
  have h₁ : l ≫ (p+q) = l ≫ t := by
    apply dualHom_injective B B
    rw [Preadditive.comp_add, hl, add_zero, dualHom_comp l t, e, Preadditive.add_comp,
      ← dualHom_comp, ← dualHom_comp, hl, dualHom_zero, add_zero]
  have h₂ : r ≫ (p+q) = r ≫ t := by
    apply dualHom_injective B B
    rw [Preadditive.comp_add, hr, zero_add, dualHom_comp r t, e, Preadditive.add_comp,
      ← dualHom_comp, ← dualHom_comp, hr, dualHom_zero, zero_add]
  rw [← Category.id_comp (p+q), ← Category.id_comp t, ← ht, Preadditive.add_comp,
    Preadditive.add_comp, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
    h₁,h₂]

@[simp] theorem dualHom_add (f g : A.Hom B) :
    dualHom (f+g) = dualHom f + dualHom g := by
  let p : (B.prod B).Hom B := GS.prodFst _ _
  let q : (B.prod B).Hom B := GS.prodSnd _ _
  let m : A.Hom (B.prod B) := GS.prodLift f g
  change dualHom (m ≫ (p+q)) = dualHom (m ≫ p) + dualHom (m ≫ q)
  have h := dualHom_add_aux (B:=B) (C:=B.prod B)
    (GS.prodInl _ _) (GS.prodInr _ _) p q rfl rfl (GS.prod_total _ _)
  rw [dualHom_comp, dualHom_comp, dualHom_comp, h, Preadditive.add_comp]

end Plus

def dualEquiv (A B : AV K) : A.Hom B ≃+ B.dual.Hom A.dual where
  toEquiv := Equiv.ofBijective dualHom ⟨dualHom_injective A B,dualHom_surjective A B⟩
  map_add' := dualHom_add

@[simp] theorem dualAddHom_apply (f : A.Hom B) : A.dualAddHom B f = dualHom f := by
  rw [dualAddHom, _root_.dite_eq_left dualHom_add]
  rfl

@[simp] theorem dualHom_neg (f : A.Hom B) : dualHom (-f) = -dualHom f :=
  map_neg (dualEquiv A B) f

@[simp] theorem dualHom_sub (f g : A.Hom B) : dualHom (f-g) = dualHom f - dualHom g :=
  map_sub (dualEquiv A B) f g

@[simp] theorem dualHom_nsmul (f : A.Hom B) (n : ℕ) : dualHom (n • f) = n • dualHom f :=
  map_nsmul (dualEquiv A B) n f

@[simp] theorem dualHom_zsmul (f : A.Hom B) (n : ℤ) : dualHom (n • f) = n • dualHom f :=
  map_zsmul (dualEquiv A B) n f

@[simp] theorem dualHom_sum {ι : Type*} (s : Finset ι) (f : ι → A.Hom B) :
    dualHom (∑ i ∈ s, f i) = ∑ i ∈ s, dualHom (f i) := map_sum (dualEquiv A B) f s

theorem dualEquiv_apply (f : A.Hom B) : A.dualEquiv B f = dualHom f := rfl

def dualIso (e : A.toGS ≅ B.toGS) : B.dual.toGS ≅ A.dual.toGS where
  hom := dualHom e.hom
  inv := dualHom e.inv
  hom_inv_id := by rw [← dualHom_comp,e.inv_hom_id,dualHom_id]
  inv_hom_id := by rw [← dualHom_comp,e.hom_inv_id,dualHom_id]

instance dualHom_isIso (f : A.Hom B) [IsIso f] : IsIso (dualHom f) :=
  (dualIso (asIso f)).isIso_hom

@[simp] theorem dualHom_inv (f : A.Hom B) [IsIso f] :
    dualHom (inv f) = inv (dualHom f) := by
  symm; apply IsIso.inv_eq_of_hom_inv_id
  rw [← dualHom_comp]
  simp

/-- Canonical identification with the bidual. -/
def bidual (A : AV K) : A.toGS ≅ A.dual.dual.toGS :=
  Universal.compare A.poincare_isDuality.2 A.dual.poincare_isDuality.1

theorem bidual_isAdjoint (A : AV K) :
    A.dual.poincare.IsAdjoint A.poincare.flip (𝟙 _) A.bidual.hom :=
  Universal.compare_hom A.poincare_isDuality.2 A.dual.poincare_isDuality.1

theorem bidual_inv_isAdjoint (A : AV K) :
    A.poincare.flip.IsAdjoint A.dual.poincare (𝟙 _) A.bidual.inv :=
  Universal.compare_inv A.poincare_isDuality.2 A.dual.poincare_isDuality.1

@[reassoc] theorem bidual_naturality (f : A.Hom B) :
    A.bidual.hom ≫ dualHom (dualHom f) = f ≫ B.bidual.hom :=
  Universal.unique B.dual.poincare_isDuality.1
    ((dualHom_isAdjoint (dualHom f)).trans A.bidual_isAdjoint)
    (B.bidual_isAdjoint.trans (dualHom_isAdjoint f).flip)

@[reassoc] theorem bidual_inv_naturality (f : A.Hom B) :
    dualHom (dualHom f) ≫ B.bidual.inv = A.bidual.inv ≫ f := by
  rw [← cancel_epi A.bidual.hom, bidual_naturality_assoc]
  simp

@[simp] theorem dualHom_bidual (A : AV K) :
    dualHom A.bidual.hom = A.dual.bidual.inv :=
  dualHom_eq (A.bidual_isAdjoint.flip.trans A.dual.bidual_inv_isAdjoint)

@[simp] theorem dualHom_bidual_inv (A : AV K) :
    dualHom A.bidual.inv = A.dual.bidual.hom :=
  dualHom_eq (A.dual.bidual_isAdjoint.trans A.bidual_inv_isAdjoint.flip)

variable {L M : Type} [Field L] [Field M]

/-- Compatibility of dual abelian variety and scalar extension. -/
def dualBC (A : AV K) (i : K →+* L) : (A.dual.bc i).toGS ≅ (A.bc i).dual.toGS :=
  Universal.compare (A.poincare_isDuality.bc i).1 (A.bc i).poincare_isDuality.1

theorem dualBC_isAdjoint (A : AV K) (i : K →+* L) :
    (A.bc i).poincare.IsAdjoint (A.poincare.bc i) (𝟙 _) (A.dualBC i).hom :=
  Universal.compare_hom (A.poincare_isDuality.bc i).1 (A.bc i).poincare_isDuality.1

theorem dualBC_inv_isAdjoint (A : AV K) (i : K →+* L) :
    (A.poincare.bc i).IsAdjoint (A.bc i).poincare (𝟙 _) (A.dualBC i).inv :=
  Universal.compare_inv (A.poincare_isDuality.bc i).1 (A.bc i).poincare_isDuality.1

@[reassoc] theorem dualBC_naturality (f : A.Hom B) (i : K →+* L) :
    (B.dualBC i).hom ≫ dualHom (A:=A.bc i) (B:=B.bc i) (f.bc i) = (dualHom f).bc i ≫ (A.dualBC i).hom :=
  Universal.unique (C:=B.bc i) (D:=B.dual.bc i) (A.bc i).poincare_isDuality.1
    ((dualHom_isAdjoint (A:=A.bc i) (B:=B.bc i) (f.bc i)).trans (B.dualBC_isAdjoint i))
    ((A.dualBC_isAdjoint i).trans ((dualHom_isAdjoint f).bc i))

@[reassoc] theorem dualBC_inv_naturality (f : A.Hom B) (i : K →+* L) :
    dualHom (A:=A.bc i) (B:=B.bc i) (f.bc i) ≫ (A.dualBC i).inv =
      (B.dualBC i).inv ≫ (dualHom f).bc i := by
  rw [← cancel_epi (B.dualBC i).hom, dualBC_naturality_assoc]
  simp

theorem dualBC_id (A : AV K) :
    A.dualBC (.id K) = Iso.refl A.dual.toGS :=
  Iso.ext (Universal.unique A.poincare_isDuality.1
    (A.dualBC_isAdjoint (.id K)) (.refl A.poincare))

theorem dualBC_comp (A : AV K) (i : K →+* L) (j : L →+* M) :
    ((A.dualBC i).hom.bc j) ≫ ((A.bc i).dualBC j).hom = (A.dualBC (j.comp i)).hom :=
  Universal.unique (C:=A.bc (j.comp i)) (D:=A.dual.bc (j.comp i)) (A.bc (j.comp i)).poincare_isDuality.1
    (((A.bc i).dualBC_isAdjoint j).trans ((A.dualBC_isAdjoint i).bc j))
    (A.dualBC_isAdjoint (j.comp i))

theorem dualBC_inv_comp (A : AV K) (i : K →+* L) (j : L →+* M) :
    ((A.bc i).dualBC j).inv ≫ ((A.dualBC i).inv.bc j) = (A.dualBC (j.comp i)).inv :=
  Universal.unique (A.poincare_isDuality.bc (j.comp i)).1
    (((A.dualBC_inv_isAdjoint i).bc j).trans ((A.bc i).dualBC_inv_isAdjoint j))
    (A.dualBC_inv_isAdjoint (j.comp i))

theorem dualBC_bidual (A : AV K) (i : K →+* L) :
    (A.bidual.hom.bc i) ≫ (A.dual.dualBC i).hom =
      (A.bc i).bidual.hom ≫ dualHom (A.dualBC i).hom := by
  refine Universal.unique (C:=A.dual.bc i) (D:=A.bc i) (A.dual.bc i).poincare_isDuality.1
    ((A.dual.dualBC_isAdjoint i).trans (A.bidual_isAdjoint.bc i)) ?_
  have h := (dualHom_isAdjoint (A.dualBC i).hom).trans
    ((A.bc i).bidual_isAdjoint.trans (A.dualBC_inv_isAdjoint i).flip)
  rw [Category.id_comp,Iso.hom_inv_id] at h
  exact h

end AV
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
