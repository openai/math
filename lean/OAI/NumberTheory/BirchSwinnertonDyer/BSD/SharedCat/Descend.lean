module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TowerEndBasic

/-! # Descent of Sat arrows

For a Sat arrow `f` on a slot `ps`, `f.descend hF hG` is the arrow
induced on `qs`; we just need restriction (`Restr`) on both diagrams.

The lemma `descend_comp` also takes a restriction hypothesis about
the intervening object, hence is not a simp lemma.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSD.SharedCat

variable {T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable [Category* C] [Preadditive C] [HasCokernels C]
variable {F G H : T ⥤ C} {d e : T} {ps qs rs : List (Cut T)}

namespace Sat

open QSlot

variable (f g : Sat (QSlot F ps) (QSlot G ps) d)

/-- Descend a slot arrow. -/
def descend (f : Sat (QSlot F ps) (QSlot G ps) d)
    (hF : Restr F ps qs) (hG : Restr G ps qs) :
    Sat (QSlot F qs) (QSlot G qs) d :=
  (res_isQuotient hF).descSat (f.append (res G _ _ hG)) fun _ _ _ _ hp =>
    (killed G hp).comp_zero _ _ _ _

@[reassoc]
lemma res_descend (hF : Restr F ps qs) (hG : Restr G ps qs) (x y : T) (h) :
    (res F ps qs hF).app x ≫ (f.descend hF hG).app x y h =
      f.app x y h ≫ (res G ps qs hG).app y :=
  (res_isQuotient hF).fac_descSat (f.append _) _ _ _ _

lemma descend_eq_iff (hF : Restr F ps qs) (hG : Restr G ps qs)
    (g : Sat (QSlot F qs) (QSlot G qs) d) :
    f.descend hF hG = g ↔ ∀ x y h, (res F ps qs hF).app x ≫ g.app x y h =
      f.app x y h ≫ (res G ps qs hG).app y := by
  constructor
  · rintro rfl
    exact res_descend f hF hG
  · intro hg
    ext x y h
    rw [← cancel_epi ((res F ps qs hF).app x), hg, res_descend]

@[simp]
lemma descend_self (hF : Restr F ps ps) (hG : Restr G ps ps) :
    f.descend hF hG = f := by simp [descend_eq_iff]

@[simp]
lemma descend_descend (hF : Restr F ps qs) (hG : Restr G ps qs)
    (hF' : Restr F qs rs) (hG' : Restr G qs rs) :
    (f.descend hF hG).descend hF' hG' = f.descend (hF.trans hF') (hG.trans hG') := by
  symm
  rw [descend_eq_iff]
  intro x y h
  rw [← res_comp _ _ _ _ hF hF', ← res_comp _ _ _ _ hG hG',
    NatTrans.comp_app, NatTrans.comp_app, Category.assoc, res_descend, res_descend_assoc]

@[simp]
lemma descend_qslot (f : Sat F G d) (hF : Restr F ps qs) (hG : Restr G ps qs) :
    (f.qslot ps).descend hF hG = f.qslot qs :=
  (descend_eq_iff ..).2 (res_qslot f ps qs hF hG)

@[simp]
lemma descend_id (hF : Restr F ps qs) :
    (Sat.id _).descend hF hF = Sat.id _ := by
  rw [descend_eq_iff]
  intro x y h
  exact ((res ..).naturality _).symm

lemma descend_comp (g : Sat (QSlot G ps) (QSlot H ps) e)
    (hF : Restr F ps qs) (hG : Restr G ps qs) (hH : Restr H ps qs) :
    (f.comp g).descend hF hH = (f.descend hF hG).comp (g.descend hG hH) := by
  rw [descend_eq_iff]
  intro x y h
  rw [comp_app', comp_app', res_descend_assoc, res_descend, Category.assoc]

variable (hF : Restr F ps qs) (hG : Restr G ps qs)

@[simp]
lemma descend_relax (h : d ≤ e) :
    (f.relax h).descend hF hG = (f.descend hF hG).relax h := by
  rw [descend_eq_iff]
  exact fun _ _ _ => res_descend ..

@[simp]
lemma descend_zero :
    (0 : Sat _ _ d).descend hF hG = 0 := by simp [descend_eq_iff]

@[simp]
lemma descend_add :
    (f + g).descend hF hG = f.descend hF hG + g.descend hF hG := by
  simp [descend_eq_iff, res_descend]

@[simps]
def descendHom (hF : Restr F ps qs) (hG : Restr G ps qs) :
    Sat (QSlot F ps) (QSlot G ps) d →+ Sat (QSlot F qs) (QSlot G qs) d :=
  ⟨⟨(fun f => f.descend hF hG), descend_zero hF hG⟩, fun _ _ => descend_add ..⟩

@[simp]
lemma descend_neg :
    (-f).descend hF hG = -f.descend hF hG :=
  map_neg (descendHom hF hG) f

@[simp]
lemma descend_sub :
    (f - g).descend hF hG = f.descend hF hG - g.descend hF hG :=
  map_sub (descendHom hF hG) f g

@[simp]
lemma descend_nsmul (n : ℕ) :
    (n • f).descend hF hG = n • f.descend hF hG :=
  map_nsmul (descendHom hF hG) n f

@[simp]
lemma descend_zsmul (n : ℤ) :
    (n • f).descend hF hG = n • f.descend hF hG :=
  map_zsmul (descendHom hF hG) n f

@[simp]
lemma descend_sum {ι : Type*} (s : Finset ι)
    (f : ι → Sat (QSlot F ps) (QSlot G ps) d) :
    (∑ i ∈ s, f i).descend hF hG = ∑ i ∈ s, (f i).descend hF hG :=
  map_sum (descendHom hF hG) f s

lemma descend_eq_descend_iff :
    f.descend hF hG = g.descend hF hG ↔ ∀ x y h,
      f.app x y h ≫ (res G ps qs hG).app y = g.app x y h ≫ (res G ps qs hG).app y := by
  rw [eq_comm, descend_eq_iff]
  simp_rw [res_descend]

lemma descend_eq_zero_iff :
    f.descend hF hG = 0 ↔ ∀ x y h,
      f.app x y h ≫ (res G ps qs hG).app y = 0 := by
  simpa using descend_eq_descend_iff f 0 hF hG

@[reassoc]
lemma res_descend_nat (f : Sat (QSlot F ps) (QSlot G ps) 0) :
    res F ps qs hF ≫ (f.descend hF hG).nat = f.nat ≫ res G ps qs hG := by
  ext x
  exact res_descend ..

lemma nat_descend (f : Sat (QSlot F ps) (QSlot F ps) 0) :
    (f.descend hF hF).nat = QSlot.descend hF f.nat :=
  ((QSlot.descend_eq_iff ..).2 (res_descend_nat hF hF f)).symm

end Sat

namespace QSlot

/-- Absorbing iterated slot. Related: `appendIso` when the first cuts may not
be implied by the second. -/
def absorbIso (hF : Restr F ps qs) : QSlot (QSlot F ps) qs ≅ QSlot F qs :=
  (π_isQuotient _ _).iso (res_isQuotient hF)

variable (hF : Restr F ps qs)

@[reassoc (attr := simp)]
lemma π_absorbIso_hom :
    π (QSlot F ps) qs ≫ (absorbIso hF).hom = res F ps qs hF := by
  simp [absorbIso]

@[reassoc (attr := simp)]
lemma π_absorbIso_hom_app (x : T) :
    (π (QSlot F ps) qs).app x ≫ (absorbIso hF).hom.app x = (res F ps qs hF).app x :=
  congrArg (fun f => f.app x) (π_absorbIso_hom hF)

@[reassoc (attr := simp)]
lemma res_absorbIso_inv :
    res F ps qs hF ≫ (absorbIso hF).inv = π (QSlot F ps) qs := by
  simp [absorbIso]

@[reassoc (attr := simp)]
lemma res_absorbIso_inv_app (x : T) :
    (res F ps qs hF).app x ≫ (absorbIso hF).inv.app x = (π (QSlot F ps) qs).app x :=
  congrArg (fun f => f.app x) (res_absorbIso_inv hF)

end QSlot

namespace Sat

open QSlot

variable (f g : Sat (QSlot F ps) (QSlot G ps) d) (hF : Restr F ps qs) (hG : Restr G ps qs)

@[reassoc]
lemma qslot_absorbIso_hom (x y : T) (h) :
    (f.qslot qs).app x y h ≫ (absorbIso hG).hom.app y =
      (absorbIso hF).hom.app x ≫ (f.descend hF hG).app x y h := by
  rw [← cancel_epi ((π (QSlot F ps) qs).app x)]
  simp [res_descend]

lemma descend_eq_descend_iff_qslot :
    f.descend hF hG = g.descend hF hG ↔ f.qslot qs = g.qslot qs := by
  constructor
  · intro h
    ext x y hxy
    rw [← cancel_mono ((absorbIso hG).hom.app y), qslot_absorbIso_hom f hF,
      qslot_absorbIso_hom g hF, h]
  · intro h
    ext x y hxy
    rw [← cancel_epi ((absorbIso hF).hom.app x), ← qslot_absorbIso_hom,
      ← qslot_absorbIso_hom, h]

lemma descend_eq_zero_iff_qslot :
    f.descend hF hG = 0 ↔ f.qslot qs = 0 := by
  simpa using descend_eq_descend_iff_qslot f 0 hF hG

end Sat

end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
