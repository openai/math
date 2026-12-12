import OAI.CategoryTheory.DG.InverseAttachments
import OAI.CategoryTheory.DG.RightRoof

/-!
Derived localization is characterized by inversion of denominators and unique factorization in the
homotopy category.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex BigradedDG

set_option backward.isDefEq.respectTransparency false

variable {A : DG.DGCat}

namespace DGLocalization.IteratedInversion

variable {S : Denominators A}

abbrev seeds (S : Denominators A) (i : S) := HomogeneousCycle.of i.val

theorem criterion {B : DG.DGCat} (f : A ⟶ B) :
    InvertsClasses S f ↔ ∀ i, ((seeds S i).map f).denom.Invertible := by
  simp only [seeds, HomogeneousCycle.denom_map, HomogeneousCycle.denom_of, Subtype.forall,
      InvertsClasses]

variable (p : AdjoinInverse.Result (seeds S))

abbrev sub (i : S) := (p.leftInverse i).homogeneousCycle

theorem ready {B : DG.DGCat} (g : p.T ⟶ B) (hg : InvertsClasses S (p.j ≫ g)) (i) :
    ((sub p i).map g).denom.Invertible :=
  ((p.leftInverse i).map g).next ((criterion _).mp hg i)

theorem achieved (q : AdjoinInverse.Result (sub p)) :
    LocalizingCell S (p.j ≫ q.j) where
  inverts := (criterion _).mpr fun i => ((p.leftInverse i).map q.j).invertible_of_two (q.leftInverse i)
  extend f hf := by
    obtain ⟨g, rfl⟩ := p.extends_to _ ((criterion f).mp hf)
    obtain ⟨h, rfl⟩ := q.extends_to _ (ready p g hf)
    exact ⟨h, assoc ..⟩

  liftSq f r u w hf hr := by
    rw [assoc] at w
    obtain ⟨g, rfl, wu⟩ := p.lifts_to f r _ w ((criterion f).mp hf) hr
    obtain ⟨h, rfl, v⟩ := q.lifts_to g r u wu.symm (ready p g hf) hr
    exact ⟨h, assoc .., v⟩

end DGLocalization.IteratedInversion

open DGLocalization DGLocalization.IteratedInversion

theorem cellAt_exists (S : Denominators A) :
    ∃ (T : DG.DGCat) (j : A ⟶ T), LocalizingCell S j :=
  ⟨_, _, achieved (AdjoinInverse.construct (seeds S)) (AdjoinInverse.construct _)⟩

namespace Denominators

/-- A cellular localization. -/
def target (S : Denominators A) : DGCat := (cellAt_exists S).choose

def invert (S : Denominators A) : A ⟶ target S :=
  (cellAt_exists S).choose_spec.choose

theorem localizingCell_invert (S : Denominators A) : LocalizingCell S S.invert :=
  (cellAt_exists S).choose_spec.choose_spec

end Denominators

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex BigradedDG

open Limits

set_option backward.isDefEq.respectTransparency false

class HasDGLocalization [Relative DG.DGCat] [HasCofFactorization DG.DGCat]
    [HasColimitsOfSize.{0, 0} DG.DGCat] :
    Prop where
  quasi {A B : DG.DGCat} {f : A ⟶ B} : WeakEq f → ∀ i j, (f.map i j).QuasiIso
  surj {A B : DG.DGCat} {f : A ⟶ B} :
    trivialFib DG.DGCat f → ∀ i j, Function.Surjective (f.map i j)
  coprod {A B : DG.DGCat} {f : A ⟶ B} :
    WeakEq f → ∀ Z, WeakEq (coprod.map f (𝟙 Z))
  trivial {A B : DG.DGCat} {f : A ⟶ B} {S : Denominators A} :
    LocalizingCell S f → InvertsClasses S (𝟙 A) → WeakEq f

variable [Relative DG.DGCat] [HasCofFactorization DG.DGCat] [HasColimitsOfSize.{0, 0} DG.DGCat]
variable [CofCategory DG.DGCat] [LeftProper DG.DGCat] [HasDGLocalization]
variable {A B C : DG.DGCat} {S : Denominators A}

theorem dgCat_stable (Z : DG.DGCat) : RightRoof.AdmitsFractions Z :=
  RightRoof.admitsFractions_of_clean fun hw => HasDGLocalization.coprod hw _

theorem RightRoof.inverts_iff (r : RightRoof A B) :
    InvertsDerived S r.toHomotopy ↔ InvertsClasses S r.left := by
  refine ⟨?_, fun h => ⟨_, _, r.weakEq, _, r.triangle, h⟩⟩
  rintro ⟨Z, g, hg, f, w, hf⟩
  let s : RightRoof A B := ⟨Z, f, g, hg⟩
  have e : s.toHomotopy = r.toHomotopy := by
    have := hg.isIso
    exact (cancel_mono (ho g)).mp (s.triangle.trans w.symm)
  refine (dgCat_stable B).respects (fun t => InvertsClasses S t.left) ?_ e hf
  rintro a b ⟨u, lu, ru⟩
  have hu := a.weakEq.right.mp (ru.symm ▸ b.weakEq)
  rw [← lu, invertsClasses_cancel_right (HasDGLocalization.quasi hu)]

@[simp] theorem invertsDerived_ho {f : A ⟶ B} :
    InvertsDerived S (ho f) ↔ InvertsClasses S f := by
  let r : RightRoof A B := ⟨B, f, 𝟙 B, WeakEq.id _⟩
  have e : r.toHomotopy = ho f := by
    simpa using show r.toHomotopy ≫ ho (𝟙 B) = ho f from r.triangle
  rw [← e]
  exact RightRoof.inverts_iff _

theorem invertsDerived_comp (f : A ⟶ B) (d : DerivedHom B C) :
    InvertsDerived S (ho f ≫ d) ↔ InvertsDerived (S.image f) d := by
  obtain ⟨r, rfl⟩ := (dgCat_stable C).roof d
  rw [← RightRoof.toHomotopy_pre, RightRoof.inverts_iff, RightRoof.inverts_iff]
  exact invertsClasses_comp _ _

omit [HasCofFactorization DG.DGCat] [HasColimitsOfSize.{0, 0} DG.DGCat] [CofCategory DG.DGCat]
  [LeftProper DG.DGCat] [HasDGLocalization] in
theorem InvertsDerived.factors {d : DerivedHom A B} (hd : InvertsDerived S d) :
    ∃ h, ho S.invert ≫ h = d := by
  obtain ⟨Z, g, hg, f, w, hf⟩ := hd
  obtain ⟨h, rfl⟩ := S.localizingCell_invert.extend f hf
  exact ⟨ho h ≫ hg.isoHo.inv,
    (by rw [← ho_comp_assoc, ← w, assoc, ← hg.isoHo_hom, Iso.hom_inv_id, comp_id])⟩

theorem InvertsClasses.postD {f : A ⟶ B} (hf : InvertsClasses S f) (d : DerivedHom B C) :
    InvertsDerived S (DG.ho f ≫ d) := by
  obtain ⟨r, rfl⟩ := (dgCat_stable C).roof d
  rw [← RightRoof.toHomotopy_pre, RightRoof.inverts_iff]
  exact hf.post r.left

theorem InvertsDerived.post {d : DerivedHom A B} (hd : InvertsDerived S d) (e : DerivedHom B C) :
    InvertsDerived S (d ≫ e) := by
  obtain ⟨h, rfl⟩ := hd.factors
  rw [assoc]
  exact S.localizingCell_invert.inverts.postD _

theorem LocalizingCell.descend {f : A ⟶ B} (hf : LocalizingCell S f)
    {d : DerivedHom A C} (hd : InvertsDerived S d) :
    ∃! h : DerivedHom B C, ho f ≫ h = d := by
  refine (dgCat_stable C).extend f d ?_
  rintro r rfl
  apply HasDGLocalization.trivial (hf.push (IsPushout.of_hasPushout r.left f).flip)
  rw [← invertsClasses_comp, comp_id, ← r.inverts_iff]
  exact hd

theorem LocalizingCell.localizes {f : A ⟶ B} (hf : LocalizingCell S f) :
    Localizes S (ho f) where
  inverts := hf.inverts.ho
  epi := ⟨fun {_} _ h e => (hf.descend (hf.inverts.postD h)).unique e rfl⟩
  lifts := fun hd => (hf.descend hd).exists

theorem Denominators.localizes_invert (S : Denominators A) :
    Localizes S (ho S.invert) :=
  S.localizingCell_invert.localizes

theorem Localizes.post {d : DerivedHom A B} (hd : Localizes S d)
    (e : DerivedHom B C) [IsIso e] :
    Localizes S (d ≫ e) where
  inverts := hd.inverts.post _
  epi := by have := hd.epi; infer_instance
  lifts := fun hg => ⟨inv e ≫ hd.lift hg,
    by rw [assoc, IsIso.hom_inv_id_assoc, hd.fac]⟩

theorem localizes_cancel_right (d : DerivedHom A B) (e : DerivedHom B C) [IsIso e] :
    Localizes S (d ≫ e) ↔ Localizes S d :=
  ⟨fun h => by simpa using h.post (inv e), fun h => h.post _⟩

end

end OAI.CategoryTheory.DG

/-! Change of source, pushout of localization. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex BigradedDG

open Limits
set_option backward.isDefEq.respectTransparency false

variable {A B C D : DG.DGCat} {S : Denominators A}

theorem Denominators.image_comp (f : A ⟶ B) (g : B ⟶ C) :
    S.image (f ≫ g) = (S.image f).image g := by
  simp [Denominators.image, Set.image_image]

variable [Relative DG.DGCat] [HasCofFactorization DG.DGCat] [HasColimitsOfSize.{0, 0} DG.DGCat]
variable [CofCategory DG.DGCat] [LeftProper DG.DGCat] [HasDGLocalization]

theorem localizes_comp_of_iso (f : A ⟶ B) [IsIso (ho f)] (d : DerivedHom B C) :
    Localizes S (ho f ≫ d) ↔ Localizes (S.image f) d := by
  constructor
  · intro h
    exact {
      inverts := (invertsDerived_comp f d).mp h.inverts
      epi := by have := h.epi; exact epi_of_epi (ho f) d
      lifts := fun hg => by
        obtain ⟨k, hk⟩ := h.lifts ((invertsDerived_comp f _).mpr hg)
        exact ⟨k, (cancel_epi (ho f)).mp ((assoc ..).symm.trans hk)⟩
    }
  · intro h
    exact {
      inverts := (invertsDerived_comp f d).mpr h.inverts
      epi := by have := h.epi; infer_instance
      lifts := fun {_ g} hg => by
        have hx : InvertsDerived (S.image f) (inv (ho f) ≫ g) := by
          rw [← invertsDerived_comp, IsIso.hom_inv_id_assoc]
          exact hg
        exact ⟨h.lift hx, by rw [assoc, h.fac, IsIso.hom_inv_id_assoc]⟩
    }

variable {f : A ⟶ B} {g : A ⟶ C} {h : B ⟶ D} {k : C ⟶ D}

namespace Localizes

theorem push_of_cof_right (hf : Localizes S (ho f)) (hg : cof DG.DGCat g)
    (sq : IsPushout f g h k) :
    Localizes (S.image g) (ho k) := by
  obtain ⟨u, rfl⟩ := S.localizingCell_invert.extend f (invertsDerived_ho.mp hf.inverts)
  have hu := CofCategory.sat u (S.localizes_invert.isIso_of_fac hf (ho_comp _ _).symm)
  have st := IsPushout.of_hasPushout S.invert g
  have hw := (LeftProper.cobase (sq.of_left' st).flip
    (MorphismProperty.of_isPushout st hg) hu).isIso
  have c : S.invert ≫ u ≫ h = g ≫ k := (assoc ..).symm.trans sq.w
  simpa only [← ho_comp, st.inr_desc] using
    (S.localizingCell_invert.push st).localizes.post (ho (st.desc _ _ c))

theorem push_weakEq (hf : Localizes S (ho f)) (hc : cof DG.DGCat f)
    (sq : IsPushout f g h k) (hw : WeakEq g) :
    Localizes (S.image g) (ho k) := by
  have := hw.isIso
  have := (LeftProper.cobase sq hc hw).isIso
  rw [← localizes_comp_of_iso, ← ho_comp, ← sq.w, ho_comp]
  exact hf.post (ho h)

theorem push (hf : Localizes S (ho f)) (hc : cof DG.DGCat f)
    (sq : IsPushout f g h k) :
    Localizes (S.image g) (ho k) := by
  let p := MorphismProperty.factorizationData (cof DG.DGCat) (trivialFib DG.DGCat) g
  have sq' : IsPushout (p.i ≫ p.p) f k h := by rw [p.fac]; exact sq.flip
  have st := IsPushout.of_hasPushout p.i f
  rw [← p.fac, Denominators.image_comp]
  exact (hf.push_of_cof_right p.hi st.flip).push_weakEq
    (MorphismProperty.of_isPushout st hc)
    (sq'.of_left' st).flip (trivialFib_weakEq p.hp)

omit [HasCofFactorization DG.DGCat] [HasColimitsOfSize.{0, 0} DG.DGCat] [CofCategory DG.DGCat]
  [LeftProper DG.DGCat] [HasDGLocalization] in
theorem isIso_of_inverts {d : DerivedHom A B} (hd : Localizes S d) (hs : InvertsClasses S (𝟙 A)) :
    IsIso d := by
  have := hs.ho
  rw [ho_id] at this
  exact (of_iso this).isIso_of_fac hd (id_comp d)

theorem weakEq_push (hf : Localizes S (ho f)) (hc : cof DG.DGCat f)
    (sq : IsPushout f g h k) (hg : InvertsClasses S g) :
    WeakEq k :=
  CofCategory.sat _ ((hf.push hc sq).isIso_of_inverts
    (by rwa [← invertsClasses_comp, comp_id]))

end Localizes

end

end OAI.CategoryTheory.DG

/-! Maps of marked DG categories. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex BigradedDG

open Limits
set_option backward.isDefEq.respectTransparency false

variable [Relative DG.DGCat] {A B C : DG.DGCat}

def MapsMarks (S : Denominators A) (T : Denominators B) (d : DerivedHom A B) : Prop :=
  ∀ {C : DG.DGCat} {e : DerivedHom B C}, InvertsDerived T e → InvertsDerived S (d ≫ e)

namespace MapsMarks

variable {S : Denominators A} {T : Denominators B} {U : Denominators C} {d : DerivedHom A B}

theorem id (S : Denominators A) : MapsMarks S S (𝟙 (Ho.of A)) := by
  intro _ _ h; rwa [id_comp]

variable [HasCofFactorization DG.DGCat] [HasColimitsOfSize.{0, 0} DG.DGCat] [CofCategory DG.DGCat]
  [LeftProper DG.DGCat] [HasDGLocalization]

/-- Test on any one localization. -/
theorem test {e : DerivedHom B C} (h : Localizes T e) :
    MapsMarks S T d ↔ InvertsDerived S (d ≫ e) := by
  refine ⟨fun yes => yes h.inverts, ?_⟩
  intro i _ _ hg
  obtain ⟨_, rfl⟩ := h.lifts hg
  rw [← assoc]
  exact i.post _

theorem test_ho {f : A ⟶ B} {g : B ⟶ C} (h : Localizes T (ho g)) :
    MapsMarks S T (ho f) ↔ InvertsClasses S (f ≫ g) := by
  rw [test h, ← ho_comp, invertsDerived_ho]

end MapsMarks

end

end OAI.CategoryTheory.DG

/-! A family of `DG.DGCat` evaluations detects descent along pointwise localization. Abstract
criterion for strict evaluations. Also works for full subcategories. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex BigradedDG

open Limits
set_option backward.isDefEq.respectTransparency false

variable [Relative DG.DGCat]

universe u v w u' v'
variable {C : Type u} [Category.{v} C] [Relative C]
  {I : Type w} {X Y Z : C}

def HasLocDescent {M : I → C → DG.DGCat} (ev : ∀ i, HoAction (M i)) : Prop :=
  ∀ {X Y Z : C} {d : DerivedHom X Y} {g : DerivedHom X Z},
    (∀ i, ∃ S : Denominators (M i X), Localizes S (ev i d) ∧ InvertsDerived S (ev i g)) →
      ∃! h : DerivedHom Y Z, d ≫ h = g

namespace HasLocDescent

variable [HasCofFactorization DG.DGCat] [HasColimitsOfSize.{0, 0} DG.DGCat]
variable [CofCategory DG.DGCat] [LeftProper DG.DGCat] [HasDGLocalization]

theorem epi {M : I → C → DG.DGCat} {ev : ∀ i, HoAction (M i)} (h : HasLocDescent ev)
    {d : DerivedHom X Y} (hd : ∀ i, ∃ S, Localizes S (ev i d)) : Epi d := by
  constructor
  intro Z g k w
  refine (h ?_).unique w rfl
  intro i
  obtain ⟨S, hi⟩ := hd i
  exact ⟨S, hi, by rw [HoAction.comp]; exact hi.inverts.post _⟩

end HasLocDescent

end

end OAI.CategoryTheory.DG
