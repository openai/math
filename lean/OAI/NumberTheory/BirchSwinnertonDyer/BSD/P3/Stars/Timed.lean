module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Absolute
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Fast

/-!
# Delayed system tests
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars

open CategoryTheory Limits

universe v v' u u'
variable {ι G : Type} [Group G]
variable {p q : Aster ι G → Prop} {b b' : Base ι G} {C : Type u} [Category.{v} C]

open SharedCat

variable [Preadditive C] [FDel C]
variable {X Y : Subtype p ⥤ C}

/-- Respect for mask delay bounds. -/
def Timed (X : Subtype p ⥤ C) : Prop :=
  ∀ ⦃A B⦄ (f : A ⟶ B) ⦃d⦄, A.val.Delay d B.val → Del d (X.map f)

lemma Timed.fast (h : Timed X) ⦃A B⦄ (f : A ⟶ B) (r : A.val.root = B.val.root) :
    Del 0 (X.map f) :=
  h f (fun x _ => by rw [r,sub_self])

/-- At fixed root, lift to the category of fast maps. -/
def Timed.fixed (h : Timed X) (i : ι) : Subtype (Fixed p i) ⥤ Fast C :=
  Fast.lift (atRoot X i) (fun A B f =>
    h.fast (A:=⟨_,A.property.1⟩) (B:=⟨_,B.property.1⟩)
      (homOfLE (leOfHom f)) (A.property.2.trans B.property.2.symm))

structure FastPlacid (X : Subtype p ⥤ C) : Prop where
  timed : Timed X
  fixed (i) : Placid (timed.fixed i)

section
variable [LinearOrder ι] [HasFastSums C] {ℓ : ℝ} {bw : ι → ℝ}

structure Fast12 (X : Subtype p ⥤ C) (ℓ : ℝ) (bw : ι → ℝ) : Prop where
  timed : Timed X
  fixed (i) : Abs12 (timed.fixed i) ℓ bw

structure Fast13 (X : Subtype p ⥤ C) (ℓ : ℝ) (bw : ι → ℝ) : Prop where
  timed : Timed X
  fixed (i) : Abs13 (timed.fixed i) ℓ bw

lemma Fast13.fastPlacid (h : Fast13 X ℓ bw) : FastPlacid X :=
  ⟨h.timed,fun i => (h.fixed i).toPlacid⟩

end

lemma Timed.restrict (h : Timed X) (le : q ≤ p) :
    Timed ((restrict le).obj X) :=
  fun A B f => h (A:=⟨_,le _ A.property⟩) (B:=⟨_,le _ B.property⟩) (homOfLE (leOfHom f))

lemma Timed.map (h : Timed X) {D : Type u'} [Category.{v'} D] [Preadditive D] [FDel D]
    (F : C ⥤ D) [PreservesDel F] : Timed (X ⋙ F) :=
  fun _ _ f _ d => (h f d).map F

lemma Timed.transport (h : Timed X) (e : X ≅ Y) (he : ∀ A, Del 0 (e.hom.app A))
    (ie : ∀ A, Del 0 (e.inv.app A)) : Timed Y := by
  intro A B f d r
  rw [← Iso.inv_hom_id_assoc (e.app A) (Y.map f),
    show (e.app A).hom ≫ _ = _ from (e.hom.naturality f).symm]
  exact (ie A).zero_comp ((h f r).comp_zero (he B))

def Timed.fixedIso (h : Timed X) (k : Timed Y) (e : X ≅ Y)
    (he : ∀ A, Del 0 (e.hom.app A)) (ie : ∀ A, Del 0 (e.inv.app A)) (i) :
    h.fixed i ≅ k.fixed i :=
  Fast.liftNatIso ((Stars.restrict (fixed_le p i)).mapIso e) (fun _ => he _) (fun _ => ie _)

lemma FastPlacid.transport (h : FastPlacid X) (e : X ≅ Y)
    (he : ∀ A, Del 0 (e.hom.app A)) (ie : ∀ A, Del 0 (e.inv.app A)) :
    FastPlacid Y :=
  ⟨h.timed.transport e he ie, fun i =>
    (h.fixed i).transport (h.timed.fixedIso _ e he ie i)⟩

lemma FastPlacid.restrict (h : FastPlacid X) (le : q ≤ p) :
    FastPlacid ((restrict le).obj X) :=
  ⟨h.timed.restrict le, fun i => (h.fixed i).restrict (Fixed.mono le i)⟩

variable [LinearOrder ι] [HasFastSums C] {ℓ : ℝ} {bw : ι → ℝ}

lemma Fast12.transport (h : Fast12 X ℓ bw) (e : X ≅ Y)
    (he : ∀ A, Del 0 (e.hom.app A)) (ie : ∀ A, Del 0 (e.inv.app A)) :
    Fast12 Y ℓ bw :=
  ⟨h.timed.transport e he ie, fun i =>
    (h.fixed i).transport (h.timed.fixedIso _ e he ie i)⟩

lemma Fast12.restrict (h : Fast12 X ℓ bw) (le : q ≤ p) :
    Fast12 ((restrict le).obj X) ℓ bw :=
  ⟨h.timed.restrict le, fun i => (h.fixed i).restrict (Fixed.mono le i)⟩

lemma Fast12.weaken (h : Fast12 X ℓ bw) {ℓ' bw'} (l : ℓ' ≤ ℓ) (b : bw ≤ bw') :
    Fast12 X ℓ' bw' :=
  ⟨h.timed, fun i => (h.fixed i).weaken l b⟩

lemma Fast13.transport (h : Fast13 X ℓ bw) (e : X ≅ Y)
    (he : ∀ A, Del 0 (e.hom.app A)) (ie : ∀ A, Del 0 (e.inv.app A)) :
    Fast13 Y ℓ bw :=
  ⟨h.timed.transport e he ie, fun i =>
    (h.fixed i).transport (h.timed.fixedIso _ e he ie i)⟩

lemma Fast13.restrict (h : Fast13 X ℓ bw) (le : q ≤ p) :
    Fast13 ((restrict le).obj X) ℓ bw :=
  ⟨h.timed.restrict le, fun i => (h.fixed i).restrict (Fixed.mono le i)⟩

lemma Fast13.weaken (h : Fast13 X ℓ bw) {ℓ' bw'} (l : ℓ' ≤ ℓ) (b : bw ≤ bw') :
    Fast13 X ℓ' bw' :=
  ⟨h.timed, fun i => (h.fixed i).weaken l b⟩


end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars
