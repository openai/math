module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Band.BandCat

/-! Strict band morphisms and isomorphisms. -/

@[expose] public section
noncomputable section

universe v u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.P4.Wide.Band

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {X Y Z : Band C}
variable {i j k l i' j' k' l' : ℝ}

namespace Hom

variable {m p : X ⟶ Y} {n : Y ⟶ Z}

theorem Fits.trans (hm : m.Fits 1) (hn : n.Fits 1) : Fits (m ≫ n) 1 := by
  simpa using hm.comp hn

theorem ext_strict (hm : m.Fits 1) (hp : p.Fits 1)
    (h : ∀ k l, m.app (hm.refl k) (hm.refl l) = p.app (hp.refl k) (hp.refl l)) : m = p :=
  ext _ _ fun k l => ⟨_,_,_,_,_,_,h k l⟩

namespace Fits

variable (hm : m.Fits 1) (hn : n.Fits 1)

@[reassoc]
theorem naturality (hk : i ≤ k) (hl : j ≤ l) :
    X.tr hk hl ≫ m.app (hm.refl i) (hm.refl j) = m.app (hm.refl k) (hm.refl l) ≫ Y.tr hk hl := by
  simp

end Fits

@[reassoc]
theorem app_cancel {r : Y ⟶ X} (e : m ≫ r = 𝟙 X)
    (a : m.Allows k i) (b : m.Allows l j) (c : r.Allows i k) (d : r.Allows j l) :
    m.app a b ≫ r.app c d = 𝟙 _ := by
  rw [app_app, congr_app e, app_id_self]

/-- Criterion for a band iso respecting all endpoints both ways. -/
structure StrictIso (m : X ⟶ Y) : Prop where
  fits : m.Fits 1
  app (k l : ℝ) : IsIso (m.app (fits.refl k) (fits.refl l))

namespace StrictIso

theorem of_inv (hm : m.Fits 1) {r : Y ⟶ X} (hr : r.Fits 1)
    (e : m ≫ r = 𝟙 X) (e' : r ≫ m = 𝟙 Y) :
    m.StrictIso where
  fits := hm
  app k l := ⟨_, app_cancel e _ _ (hr.refl k) (hr.refl l), app_cancel e' ..⟩

theorem of_iso [IsIso m] (hm : m.Fits 1) (hr : Fits (inv m) 1) :
    m.StrictIso := of_inv hm hr (IsIso.hom_inv_id _) (IsIso.inv_hom_id _)

theorem id (X : Band C) : StrictIso (𝟙 X) :=
  of_inv (Fits.id X) (Fits.id X) (by simp) (by simp)

theorem comp (hm : m.StrictIso) (hn : n.StrictIso) : StrictIso (m ≫ n) where
  fits := hm.fits.trans hn.fits
  app k l := by
    rw [← app_app (hm.fits.refl k) (hm.fits.refl l) (hn.fits.refl k) (hn.fits.refl l)]
    have := hm.app k l
    have := hn.app k l
    infer_instance

variable (hm : m.StrictIso)
include hm

theorem exists_inv : ∃ r : Y ⟶ X, r.Fits 1 ∧ m ≫ r = 𝟙 X ∧ r ≫ m = 𝟙 Y := by
  let a (k l) := m.app (hm.fits.refl k) (hm.fits.refl l)
  have ai (k l) : IsIso (a k l) := hm.app k l
  let r (k l) := inv (a k l)
  have hr {k l i j} (hk : i ≤ k) (hl : j ≤ l) :
      Y.tr hk hl ≫ r i j = r k l ≫ X.tr hk hl := by
    unfold r
    rw [IsIso.eq_inv_comp, ← Category.assoc, IsIso.comp_inv_eq]
    exact (hm.fits.naturality hk hl).symm
  have hf := Rep.strict_fits r hr
  refine ⟨_,hf, ext_strict (hm.fits.trans hf) (Fits.id X) (fun k l => ?_),
    ext_strict (hf.trans hm.fits) (Fits.id Y) (fun k l => ?_)⟩
  · rw [← app_app (hm.fits.refl k) (hm.fits.refl l) (hf.refl k) (hf.refl l),
        Rep.strict_app, app_id_self]
    exact IsIso.hom_inv_id (a k l)
  · rw [← app_app (hf.refl k) (hf.refl l) (hm.fits.refl k) (hm.fits.refl l),
        Rep.strict_app, app_id_self]
    exact IsIso.inv_hom_id (a k l)

theorem isIso : IsIso m := let ⟨_,_,h⟩ := hm.exists_inv; ⟨_,h⟩

theorem inv_fits [IsIso m] : Fits (inv m) 1 := by
  obtain ⟨r,hr,h,_⟩ := hm.exists_inv
  rwa [IsIso.inv_eq_of_hom_inv_id h]

theorem inv_strict [IsIso m] : StrictIso (inv m) :=
  of_inv hm.inv_fits hm.fits (IsIso.inv_hom_id _) (IsIso.hom_inv_id _)


end StrictIso

@[reassoc (attr := simp)]
theorem app_inv_cancel [IsIso m] (a : m.Allows k i) (b : m.Allows l j)
    (c : Allows (inv m) i k) (d : Allows (inv m) j l) :
    m.app a b ≫ app (inv m) c d = 𝟙 _ := app_cancel (IsIso.hom_inv_id _) ..

@[reassoc (attr := simp)]
theorem inv_app_cancel [IsIso m] (a : m.Allows k i) (b : m.Allows l j)
    (c : Allows (inv m) i k) (d : Allows (inv m) j l) :
    app (inv m) c d ≫ m.app a b = 𝟙 _ := app_cancel (IsIso.inv_hom_id _) ..

@[reassoc (attr := simp)]
theorem iso_hom_inv (e : X ≅ Y) (a : e.hom.Allows k i) (b : e.hom.Allows l j)
    (c : e.inv.Allows i k) (d : e.inv.Allows j l) :
    e.hom.app a b ≫ e.inv.app c d = 𝟙 _ := app_cancel e.hom_inv_id ..

@[reassoc (attr := simp)]
theorem iso_inv_hom (e : X ≅ Y) (a : e.hom.Allows k i) (b : e.hom.Allows l j)
    (c : e.inv.Allows i k) (d : e.inv.Allows j l) :
    e.inv.app c d ≫ e.hom.app a b = 𝟙 _ := app_cancel e.inv_hom_id ..

end Hom
end BSD.P4.Wide.Band

end OAI.NumberTheory.BirchSwinnertonDyer
