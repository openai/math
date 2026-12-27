module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Direction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Fubini
public import OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.Basic

/-!
# A slicing direction gives a mapping fiber

`u.cochainIsoFiber X` for `u : c.Direction d` identifies
`c.cochain X` with the fiber of `d.cochainMap (u.transition X)`.
Similarly for totals.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

universe w w' v u

namespace BSD.SharedCat

namespace Cell

open _root_.CochainComplex CochainComplex
open mappingFiber hiding total

variable {C : Type*} [Category* C]
  {I J : Type*} [Preorder I] [Preorder J] {c : Cell I} {d : Cell J}

namespace Change

variable (C) {a : ℤ} (E : Change c d a)

include E

lemma hasTotal [HasLimitsOfShape (Discrete J) C] : HasLimitsOfShape (Discrete I) C :=
  hasLimitsOfShape_of_equivalence (Discrete.equivalence E.e.toEquiv.symm)

lemma hasCochain [d.HasCochain C] : c.HasCochain C := by
  intro n
  let e : {i // c.deg i = n} ≃ {j // d.deg j = n+a} :=
    Equiv.subtypeEquiv E.e.toEquiv fun i => by
      change _ ↔ d.deg (E.e i) = _
      rw [← E.deg, add_left_inj]
  exact hasLimitsOfShape_of_equivalence (Discrete.equivalence e.symm)

end Change

attribute [local instance] HasBinaryBiproducts.of_hasBinaryProducts

namespace arrow

abbrev trans (X : Bool ⥤ C) : X.obj false ⟶ X.obj true :=
  X.map (homOfLE (by decide))

variable [Preadditive C]

lemma δ_false (X : Bool ⥤ C) {A : C} (g : ∀ i, A ⟶ X.obj i) : arrow.δ X g false = 0 :=
  arrow.δ_zero X g _ (by rintro (_|_) h <;> simp at h)

lemma δ_true (X : Bool ⥤ C) {A : C} (g : ∀ i, A ⟶ X.obj i) :
    arrow.δ X g true = g false ≫ trans X := by
  have : arrow.faces true = {false} := by ext (_|_) <;> simp
  rw [δ, this, Finset.sum_singleton, arrow.edge_of_le _ (by decide), arrow_inc, one_smul]

variable [HasFiniteProducts C] (X : ChDiagram Bool C)

lemma d_false (n) :
    (arrow.total X).d n (n+1) ≫ arrow.totalπ X (n+1) (n+1) false =
    arrow.totalπ X n n false ≫ (X.obj false).d n (n+1) := by
  rw [d_totalπ, Δ, δRow, δ_false, add_sub_cancel_right, arrow_deg_false, Int.negOnePow_zero, Units.val_one, one_smul]
  exact zero_add _

lemma d_true (n) :
    (arrow.total X).d n (n+1) ≫ arrow.totalπ X (n+1) n true =
    arrow.totalπ X n n false ≫ (trans X).f n -
      arrow.totalπ X n (n-1) true ≫ (X.obj true).d (n-1) n := by
  rw [d_totalπ, Δ, δRow, δ_true, arrow_deg_true,
    Int.negOnePow_one, Units.val_neg, Units.val_one, neg_smul, one_smul]
  exact (sub_eq_add_neg ..).symm

def termHom (n) : (arrow.total X).X n ⟶ (mappingFiber (trans X)).X n :=
  liftX _ n (n-1) (by omega) (arrow.totalπ X n n false) (arrow.totalπ X n (n-1) true)

@[reassoc] lemma termHom_fst (n) :
    termHom X n ≫ fst _ n = arrow.totalπ X n n false := liftX_fst ..

@[reassoc] lemma termHom_snd (n p h) :
    termHom X n ≫ snd _ n p h = arrow.totalπ X n p true := by
  obtain rfl : p = n-1 := by omega
  exact liftX_snd ..

def termInv (n) : (mappingFiber (trans X)).X n ⟶ (arrow.total X).X n :=
  arrow.totalLift X n fun q b h =>
    match b with
    | false => fst _ n ≫ eqToHom (congrArg _ (by simpa using h))
    | true => snd _ n q (by rw [← h, arrow_deg_true, sub_add_cancel])

lemma termInv_false (n) :
    termInv X n ≫ arrow.totalπ X n n false = fst _ n := by
  rw [termInv, totalLift_totalπ _ _ _ _ _ (by simp)]
  exact Category.comp_id _

lemma termInv_true (n p h) :
    termInv X n ≫ arrow.totalπ X n p true = snd _ n p h := by
  rw [termInv, totalLift_totalπ _ _ _ _ _ (by rw [arrow_deg_true]; omega)]

def termIso (n) : (arrow.total X).X n ≅ (mappingFiber (trans X)).X n where
  hom := termHom X n
  inv := termInv X n
  hom_inv_id := by
    apply totalπ_ext; rintro q (_|_) h <;> rw [Category.id_comp, Category.assoc] <;> simp at h
    · rw [← h, termInv_false, termHom_fst]
    · rw [termInv_true _ _ _ (by omega), termHom_snd]
  inv_hom_id := by
    apply mappingFiber.hom_ext _ (n-1) (by omega)
    · rw [Category.id_comp, Category.assoc, termHom_fst, termInv_false]
    · rw [Category.id_comp, Category.assoc, termHom_snd, termInv_true _ _ _ (by omega)]

def isoFiber : arrow.total X ≅ mappingFiber (trans X) :=
  HomologicalComplex.Hom.isoOfComponents (termIso X) (by
    rintro n _ rfl
    change termHom X n ≫ _ = _ ≫ termHom X _
    apply mappingFiber.hom_ext _ n rfl
    · rw [Category.assoc, Category.assoc, termHom_fst, d_fst, termHom_fst_assoc, d_false]
    · rw [Category.assoc, Category.assoc, termHom_snd,
        d_snd _ _ _ (n-1) rfl (by omega), Preadditive.comp_sub,
        termHom_fst_assoc, termHom_snd_assoc, d_true])

@[reassoc] lemma isoFiber_fst (n) :
    (isoFiber X).hom.f n ≫ fst _ n = arrow.totalπ X n n false :=
  termHom_fst ..

@[reassoc] lemma isoFiber_snd (n p h) :
    (isoFiber X).hom.f n ≫ snd _ n p h = arrow.totalπ X n p true :=
  termHom_snd ..

@[reassoc] lemma isoFiber_naturality {X Y : ChDiagram Bool C} (a : X ⟶ Y) :
    arrow.totalMap a ≫ (isoFiber Y).hom =
    (isoFiber X).hom ≫ mappingFiber.map _ _ (a.app false) (a.app true) (a.naturality _).symm := by
  ext n
  apply mappingFiber.hom_ext _ (n-1) (by omega) <;>
    simp [isoFiber_fst, isoFiber_snd, isoFiber_fst_assoc, isoFiber_snd_assoc, totalMap_totalπ]

end arrow

namespace Direction

variable (u : c.Direction d) [Preadditive C] [HasFiniteProducts C]

section cochain
variable [c.HasCochain C] [d.HasCochain C]

def cochainToArrow (X : I ⥤ C) :
    c.cochain X ≅ arrow.total (d.colCochain (u.pull X)) :=
  letI := u.toChange.hasCochain C
  (u.toChange.cochainIso₀ X).symm ≪≫ (arrow.cochainFubini d (u.pull X)).symm

@[reassoc] lemma cochainToArrow_π (X : I ⥤ C) (n b j q) (h : n - arrow.deg b = q) :
    (u.cochainToArrow X).hom.f n ≫ arrow.totalπ _ n q b ≫
      d.π (CellProd.col (u.pull X) b) q j =
    (u.sign ⟨b,j⟩ : ℤ) • c.π X n (u.e ⟨b,j⟩) := by
  let := u.toChange.hasCochain C
  rw [cochainToArrow, Iso.trans_hom, Iso.symm_hom, Iso.symm_hom,
    HomologicalComplex.comp_f, Category.assoc, cochainFubini_inv_π _ _ _ _ _ _ _ h]
  exact u.toChange.cochainIso₀_inv_π X n ⟨b,j⟩

private lemma move {D : Type*} [Category* D] {A B A' B' : D}
    {e : A ≅ B} {f : A' ≅ B'} {a : A ⟶ A'} {b : B ⟶ B'} (h : a ≫ f.hom = e.hom ≫ b) :
    b ≫ f.inv = e.inv ≫ a := by
  rw [← cancel_mono f.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Category.assoc, h, Iso.inv_hom_id_assoc]

@[reassoc] lemma cochainToArrow_naturality {X Y : I ⥤ C} (a : X ⟶ Y) :
    c.cochainMap a ≫ (u.cochainToArrow Y).hom =
    (u.cochainToArrow X).hom ≫ arrow.totalMap (d.colCochainMap (u.pullMap a)) := by
  let := u.toChange.hasCochain C
  simp only [cochainToArrow, Iso.trans_hom, Iso.symm_hom]
  rw [← Category.assoc, move (u.toChange.cochainIso₀_naturality a),
    Category.assoc, move (arrow.cochainFubini_naturality d (u.pullMap a)), Category.assoc]

def cochainIsoFiber (X : I ⥤ C) :
    c.cochain X ≅ mappingFiber (d.cochainMap (u.transition X)) :=
  u.cochainToArrow X ≪≫ arrow.isoFiber (d.colCochain (u.pull X))


@[reassoc] lemma cochainIsoFiber_fst_π (X : I ⥤ C) (n j) :
    (u.cochainIsoFiber X).hom.f n ≫ fst _ n ≫ d.π (u.lo X) n j =
    (u.sign ⟨false,j⟩ : ℤ) • c.π X n (u.bottom j) := by
  erw [cochainIsoFiber, Iso.trans_hom, HomologicalComplex.comp_f, Category.assoc,
    arrow.isoFiber_fst_assoc]
  exact u.cochainToArrow_π X n false j n (by simp)

@[reassoc] lemma cochainIsoFiber_snd_π (X : I ⥤ C) (n p h j) :
    (u.cochainIsoFiber X).hom.f n ≫ snd _ n p h ≫ d.π (u.hi X) p j =
    (u.sign ⟨true,j⟩ : ℤ) • c.π X n (u.top j) := by
  erw [cochainIsoFiber, Iso.trans_hom, HomologicalComplex.comp_f, Category.assoc,
    arrow.isoFiber_snd_assoc]
  exact u.cochainToArrow_π X n true j p (by rw [arrow_deg_true]; omega)

omit [HasFiniteProducts C] [c.HasCochain C] in
lemma cochainSquare {X Y : I ⥤ C} (a : X ⟶ Y) :
    d.cochainMap (u.loMap a) ≫ d.cochainMap (u.transition Y) =
    d.cochainMap (u.transition X) ≫ d.cochainMap (u.hiMap a) :=
  let h := congrArg d.cochainFunctor.map (u.naturality a).symm
  by rw [Functor.map_comp, Functor.map_comp] at h; exact h

@[reassoc] lemma cochainIsoFiber_naturality {X Y : I ⥤ C} (a : X ⟶ Y) :
    c.cochainMap a ≫ (u.cochainIsoFiber Y).hom =
    (u.cochainIsoFiber X).hom ≫ mappingFiber.map _ _ _ _ (u.cochainSquare a) := by
  rw [cochainIsoFiber, cochainIsoFiber, Iso.trans_hom, Iso.trans_hom,
    cochainToArrow_naturality_assoc, Category.assoc]
  exact congrArg ((u.cochainToArrow X).hom ≫ ·)
    (arrow.isoFiber_naturality (d.colCochainMap (u.pullMap a)))

omit [HasFiniteProducts C] in
private lemma unsign {A B C' : C} (s : ℤˣ) {x : A ⟶ B} {y : B ⟶ A}
    (hy : y ≫ x = 𝟙 _) {f : B ⟶ C'} {g : A ⟶ C'} (h : x ≫ f = (s : ℤ) • g) :
    y ≫ g = (s : ℤ) • f := by
  rw [← Category.id_comp f, ← hy, Category.assoc, h, Preadditive.comp_zsmul,
    ← mul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]

@[reassoc] lemma cochainIsoFiber_inv_bottom (X : I ⥤ C) (n j) :
    (u.cochainIsoFiber X).inv.f n ≫ c.π X n (u.bottom j) =
    (u.sign ⟨false,j⟩ : ℤ) • (fst _ n ≫ d.π (u.lo X) n j) := by
  apply unsign _ _ (u.cochainIsoFiber_fst_π ..)
  rw [← HomologicalComplex.comp_f, Iso.inv_hom_id, HomologicalComplex.id_f]

@[reassoc] lemma cochainIsoFiber_inv_top (X : I ⥤ C) (n p h j) :
    (u.cochainIsoFiber X).inv.f n ≫ c.π X n (u.top j) =
    (u.sign ⟨true,j⟩ : ℤ) • (snd _ n p h ≫ d.π (u.hi X) p j) := by
  apply unsign _ _ (u.cochainIsoFiber_snd_π ..)
  rw [← HomologicalComplex.comp_f, Iso.inv_hom_id, HomologicalComplex.id_f]

/-- Projection to the lower face (with sign if `u` has one). -/
def cochainProj (X : I ⥤ C) : c.cochain X ⟶ d.cochain (u.lo X) :=
  (u.cochainIsoFiber X).hom ≫ mappingFiber.π _

@[reassoc] lemma cochainProj_π (X : I ⥤ C) (n j) :
    (u.cochainProj X).f n ≫ d.π (u.lo X) n j =
    (u.sign ⟨false,j⟩ : ℤ) • c.π X n (u.bottom j) := by
  rw [cochainProj, HomologicalComplex.comp_f, π_f, Category.assoc,
    cochainIsoFiber_fst_π]

@[reassoc] lemma cochainProj_naturality {X Y : I ⥤ C} (a : X ⟶ Y) :
    c.cochainMap a ≫ u.cochainProj Y =
    u.cochainProj X ≫ d.cochainMap (u.loMap a) := by
  rw [cochainProj, cochainProj, cochainIsoFiber_naturality_assoc, map_π, Category.assoc]

end cochain

section total
variable [HasLimitsOfShape (Discrete I) C] [HasLimitsOfShape (Discrete J) C]

def totalToArrow (X : ChDiagram I C) :
    c.total X ≅ arrow.total (d.colTotal (u.pull X)) :=
  letI := u.toChange.hasTotal C
  (u.toChange.totalIso₀ X).symm ≪≫ (arrow.totalFubini d (u.pull X)).symm

@[reassoc] lemma totalToArrow_totalπ (X : ChDiagram I C) (n r b j q) (h : n - arrow.deg b = q) :
    (u.totalToArrow X).hom.f n ≫ arrow.totalπ _ n q b ≫
      d.totalπ (CellProd.col (u.pull X) b) q r j =
    (u.sign ⟨b,j⟩ : ℤ) • c.totalπ X n r (u.e ⟨b,j⟩) := by
  let := u.toChange.hasTotal C
  rw [totalToArrow, Iso.trans_hom, Iso.symm_hom, Iso.symm_hom,
    HomologicalComplex.comp_f, Category.assoc, totalFubini_inv_totalπ _ _ _ _ _ _ _ _ h]
  exact u.toChange.totalIso₀_inv_totalπ X n r ⟨b,j⟩

@[reassoc] lemma totalToArrow_naturality {X Y : ChDiagram I C} (a : X ⟶ Y) :
    c.totalMap a ≫ (u.totalToArrow Y).hom =
    (u.totalToArrow X).hom ≫ arrow.totalMap (d.colTotalMap (u.pullMap a)) := by
  let := u.toChange.hasTotal C
  simp only [totalToArrow, Iso.trans_hom, Iso.symm_hom]
  rw [← Category.assoc, move (u.toChange.totalIso₀_naturality a),
    Category.assoc, move (arrow.totalFubini_naturality d (u.pullMap a)), Category.assoc]

def totalIsoFiber (X : ChDiagram I C) :
    c.total X ≅ mappingFiber (d.totalMap (u.transition X)) :=
  u.totalToArrow X ≪≫ arrow.isoFiber (d.colTotal (u.pull X))


@[reassoc] lemma totalIsoFiber_fst_totalπ (X : ChDiagram I C) (n r j) :
    (u.totalIsoFiber X).hom.f n ≫ fst _ n ≫ d.totalπ (u.lo X) n r j =
    (u.sign ⟨false,j⟩ : ℤ) • c.totalπ X n r (u.bottom j) := by
  erw [totalIsoFiber, Iso.trans_hom, HomologicalComplex.comp_f, Category.assoc,
    arrow.isoFiber_fst_assoc]
  exact u.totalToArrow_totalπ X n r false j n (by simp)

@[reassoc] lemma totalIsoFiber_snd_totalπ (X : ChDiagram I C) (n p h r j) :
    (u.totalIsoFiber X).hom.f n ≫ snd _ n p h ≫ d.totalπ (u.hi X) p r j =
    (u.sign ⟨true,j⟩ : ℤ) • c.totalπ X n r (u.top j) := by
  erw [totalIsoFiber, Iso.trans_hom, HomologicalComplex.comp_f, Category.assoc,
    arrow.isoFiber_snd_assoc]
  exact u.totalToArrow_totalπ X n r true j p (by rw [arrow_deg_true]; omega)

omit [HasFiniteProducts C] [HasLimitsOfShape (Discrete I) C] in
lemma totalSquare {X Y : ChDiagram I C} (a : X ⟶ Y) :
    d.totalMap (u.loMap a) ≫ d.totalMap (u.transition Y) =
    d.totalMap (u.transition X) ≫ d.totalMap (u.hiMap a) :=
  let h := congrArg d.totalFunctor.map (u.naturality a).symm
  by rw [Functor.map_comp, Functor.map_comp] at h; exact h

@[reassoc] lemma totalIsoFiber_naturality {X Y : ChDiagram I C} (a : X ⟶ Y) :
    c.totalMap a ≫ (u.totalIsoFiber Y).hom =
    (u.totalIsoFiber X).hom ≫ mappingFiber.map _ _ _ _ (u.totalSquare a) := by
  rw [totalIsoFiber, totalIsoFiber, Iso.trans_hom, Iso.trans_hom,
    totalToArrow_naturality_assoc, Category.assoc]
  exact congrArg ((u.totalToArrow X).hom ≫ ·)
    (arrow.isoFiber_naturality (d.colTotalMap (u.pullMap a)))

@[reassoc] lemma totalIsoFiber_inv_bottom (X : ChDiagram I C) (n r j) :
    (u.totalIsoFiber X).inv.f n ≫ c.totalπ X n r (u.bottom j) =
    (u.sign ⟨false,j⟩ : ℤ) • (fst _ n ≫ d.totalπ (u.lo X) n r j) := by
  apply unsign _ _ (u.totalIsoFiber_fst_totalπ ..)
  rw [← HomologicalComplex.comp_f, Iso.inv_hom_id, HomologicalComplex.id_f]

@[reassoc] lemma totalIsoFiber_inv_top (X : ChDiagram I C) (n p h r j) :
    (u.totalIsoFiber X).inv.f n ≫ c.totalπ X n r (u.top j) =
    (u.sign ⟨true,j⟩ : ℤ) • (snd _ n p h ≫ d.totalπ (u.hi X) p r j) := by
  apply unsign _ _ (u.totalIsoFiber_snd_totalπ ..)
  rw [← HomologicalComplex.comp_f, Iso.inv_hom_id, HomologicalComplex.id_f]

/-- Projection to the lower face (with sign if `u` has one). -/
def totalProj (X : ChDiagram I C) : c.total X ⟶ d.total (u.lo X) :=
  (u.totalIsoFiber X).hom ≫ mappingFiber.π _

@[reassoc] lemma totalProj_totalπ (X : ChDiagram I C) (n r j) :
    (u.totalProj X).f n ≫ d.totalπ (u.lo X) n r j =
    (u.sign ⟨false,j⟩ : ℤ) • c.totalπ X n r (u.bottom j) := by
  rw [totalProj, HomologicalComplex.comp_f, π_f, Category.assoc,
    totalIsoFiber_fst_totalπ]

@[reassoc] lemma totalProj_naturality {X Y : ChDiagram I C} (a : X ⟶ Y) :
    c.totalMap a ≫ u.totalProj Y =
    u.totalProj X ≫ d.totalMap (u.loMap a) := by
  rw [totalProj, totalProj, totalIsoFiber_naturality_assoc, map_π, Category.assoc]

end total

end Direction
end Cell
end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
