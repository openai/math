import Mathlib.CategoryTheory.Limits.Types.Pushouts
import OAI.CategoryTheory.DG.AttachingCells.WordLength
import OAI.CategoryTheory.DG.DGCat.MoritaEquivalence
import OAI.CategoryTheory.DG.DGCat.TrivialFibration

/-!
Essential surjectivity and split generation persist under cobase change. The binary coproduct has
zero hom complexes between summands.
-/

namespace OAI.CategoryTheory.DG.DGCat

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat

open BigradedDG.Morita.BundledCategory MorphismProperty

variable {A B C D : DG.DGCat} {f : A ⟶ B}

lemma dk_trivialFib (h : trivialFib DG.DGCat f) : DKEquivalence f := by
  refine ⟨fun x y => trivialFib_weakEq (h.2 x y), fun y => ?_⟩
  obtain ⟨x, rfl⟩ := h.1 y
  exact ⟨x, .refl _ _⟩

lemma weakEq_trivialFib (h : trivialFib DG.DGCat f) : WeakEq f := (dk_trivialFib h).morita

lemma EssSurjH₀.move {f : A ⟶ B} {g : C ⟶ D} {u : A ⟶ C} {v : B ⟶ D}
    (hf : EssSurjH₀ f) (h : u ≫ g = f ≫ v) (y : B.Obj) :
    ∃ x, D.bundled.Isomorphic (g.obj x) (v.obj y) := by
  obtain ⟨a, ha⟩ := hf y
  refine ⟨u.obj a, ?_⟩
  rw [show g.obj (u.obj a) = v.obj (f.obj a) from obj_congr h a]
  exact ha.map (quasiFunctor v)

lemma SplitGenerates.move {f : A ⟶ B} {g : C ⟶ D} {u : A ⟶ C} {v : B ⟶ D}
    (hf : SplitGenerates f) (h : u ≫ g = f ≫ v) (y : B.Obj) :
    D.bundled.BuiltFrom (Set.range g.obj) (v.obj y) := by
  refine (Generates.builtFrom hf y).map (quasiFunctor v) ?_
  rintro _ ⟨a, rfl⟩
  exact .of ⟨_, obj_congr h a⟩

section

variable {g : C ⟶ D} {u : A ⟶ C} {v : B ⟶ D}

lemma of_obj_pushout (sq : IsPushout f u v g) (z : D.Obj) :
    (∃ y, v.obj y = z) ∨ ∃ x, g.obj x = z :=
  Types.eq_or_eq_of_isPushout (sq.map objs) z

lemma EssSurjH₀.push (hf : EssSurjH₀ f) (sq : IsPushout f u v g) : EssSurjH₀ g := by
  intro z
  rcases of_obj_pushout sq z with (⟨y,rfl⟩ | ⟨x,rfl⟩)
  · exact hf.move sq.w.symm y
  · exact ⟨x, .refl _ _⟩

lemma SplitGenerates.push (hf : SplitGenerates f) (sq : IsPushout f u v g) : SplitGenerates g := by
  refine generates_iff.mpr (fun z => ?_)
  rcases of_obj_pushout sq z with (⟨y,rfl⟩ | ⟨x,rfl⟩)
  · exact hf.move sq.w.symm y
  · exact .of ⟨x, rfl⟩

end

variable {J : Type} [SmallCategory J]
  {F G : J ⥤ DG.DGCat} {c : Cocone F} {d : Cocone G}

lemma ess_colimit (hd : IsColimit d) (f : F ⟶ G) (h : ∀ j, EssSurjH₀ (f.app j))
    (g : c.pt ⟶ d.pt) (w : ∀ j, c.ι.app j ≫ g = f.app j ≫ d.ι.app j) :
    EssSurjH₀ g := by
  intro y
  obtain ⟨j, x, rfl⟩ := lift_obj hd y
  exact (h j).move (w j) x

lemma splitGenerates_colimit (hd : IsColimit d) (f : F ⟶ G) (h : ∀ j, SplitGenerates (f.app j))
    (g : c.pt ⟶ d.pt) (w : ∀ j, c.ι.app j ≫ g = f.app j ≫ d.ι.app j) :
    SplitGenerates g := by
  refine generates_iff.mpr (fun y => ?_)
  obtain ⟨j, x, rfl⟩ := lift_obj hd y
  exact (h j).move (w j) x

variable [IsFiltered J]

lemma qff_filtered (hc : IsColimit c) (hd : IsColimit d)
    (f : F ⟶ G) (h : ∀ j, QuasiFullyFaithful (f.app j))
    (g : c.pt ⟶ d.pt) (w : ∀ j, c.ι.app j ≫ g = f.app j ≫ d.ι.app j) : QuasiFullyFaithful g :=
  stable (equivs Cochain) hc hd f h g w

instance filteredMorita : (equivs DG.DGCat).IsStableUnderColimitsOfShape J where
  condition _ _ _ _ hc hd f h g w :=
    ⟨qff_filtered hc hd f (fun j => (h j).1) g w,
      splitGenerates_colimit hd f (fun j => (h j).2) g w⟩

attribute [local instance] relativeDK

instance filteredDK : (equivs DG.DGCat).IsStableUnderColimitsOfShape J where
  condition _ _ _ _ hc hd f h g w :=
    ⟨qff_filtered hc hd f (fun j => (h j).1) g w,
      ess_colimit hd f (fun j => (h j).2) g w⟩

end

end OAI.CategoryTheory.DG.DGCat

/-! ## Binary coproduct of dg categories -/

namespace OAI.CategoryTheory.DG.DGCat

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat

set_option backward.isDefEq.respectTransparency false

namespace Coproduct

open _root_.OAI.CategoryTheory.DG.DGCat.Interval

variable (A B : DG.DGCat)

abbrev zeroHom := Cochain.zeroDifferential (DGCat.TensorUnit.trivialGrading Unit)

abbrev homComplex : A.Obj ⊕ B.Obj → A.Obj ⊕ B.Obj → Cochain
  | .inl a, .inl b => A.homComplex a b
  | .inr a, .inr b => B.homComplex a b
  | .inl _, .inr _ | .inr _, .inl _ => zeroHom

abbrev mul : (a b c : A.Obj ⊕ B.Obj) →
    Pairing (Coproduct.homComplex A B b c) (Coproduct.homComplex A B a b)
      (Coproduct.homComplex A B a c)
  | .inl a, .inl b, .inl c => A.comp a b c
  | .inr a, .inr b, .inr c => B.comp a b c
  | _,_,_ => zeroPair ..

lemma assoc {a b c d} (z : Coproduct.homComplex A B c d) (y : Coproduct.homComplex A B b c)
    (x : Coproduct.homComplex A B a b) :
    (mul A B a c d).e z ((mul A B a b c).e y x) =
      (mul A B a b d).e ((mul A B b c d).e z y) x := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp only [mul, zeroPair, LinearMap.zero_apply, map_zero]
  · exact A.assoc' ..
  · exact B.assoc' ..

abbrev unit : (a : A.Obj ⊕ B.Obj) → Coproduct.homComplex A B a a
  | .inl a => A.unit a
  | .inr a => B.unit a

end Coproduct

abbrev coprodCat (A B : DG.DGCat) : DG.DGCat where
  Obj := A.Obj ⊕ B.Obj
  homComplex := Coproduct.homComplex A B
  comp := Coproduct.mul A B
  assoc' := Coproduct.assoc A B
  units := {
    u := Coproduct.unit A B
    deg := by rintro (_|_); exacts [A.unit_deg,B.unit_deg]
    d := by rintro (_|_); exacts [A.unit_closed _, B.unit_closed _]
    before := by
      rintro (_|_) (_|_) x
      exacts [A.id_comp x, rfl, rfl, B.id_comp x]
    after := by
      rintro (_|_) (_|_) x
      exacts [A.comp_id x, rfl, rfl, B.comp_id x] }

namespace Coproduct

abbrev inl (A B : DG.DGCat) : A ⟶ coprodCat A B where
  obj := Sum.inl
  map a b := (A.homComplex a b).id
  map_comp _ _ := rfl
  map_unit _ := rfl

abbrev inr (A B : DG.DGCat) : B ⟶ coprodCat A B where
  obj := Sum.inr
  map a b := (B.homComplex a b).id
  map_comp _ _ := rfl
  map_unit _ := rfl

variable {A B C D : DG.DGCat}

section

variable (f : A ⟶ C) (g : B ⟶ C)

abbrev read : (a b : A.Obj ⊕ B.Obj) → Hom (homComplex A B a b)
    (C.homComplex (Sum.elim f.obj g.obj a) (Sum.elim f.obj g.obj b))
  | .inl a, .inl b => f.map a b
  | .inr a, .inr b => g.map a b
  | _,_ => 0

abbrev desc : coprodCat A B ⟶ C where
  obj := Sum.elim f.obj g.obj
  map := read f g
  map_comp := by
    rintro (_|_) (_|_) (_|_) y x
    · exact f.map_comp ..
    case inr.inr.inr => exact g.map_comp ..
    all_goals
      first | rw [show x = 0 from rfl]
            | rw [show y = 0 from rfl]
      simp only [map_zero, CochainMap.map_zero, LinearMap.zero_apply]
  map_unit := by rintro (_|_); exacts [f.map_unit _, g.map_unit _]

lemma inl_desc : inl A B ≫ desc f g = f := rfl

lemma inr_desc : inr A B ≫ desc f g = g := rfl

end

lemma ext {f g : coprodCat A B ⟶ C}
    (l : inl A B ≫ f = inl A B ≫ g)
    (r : inr A B ≫ f = inr A B ≫ g) : f = g := by
  have e (a) : f.obj a = g.obj a := by
    cases a
    · exact obj_congr l _
    · exact obj_congr r _
  apply hom_ext e
  rintro (_|_) (_|_)
  · exact on_congr l _ _ rfl rfl
  · apply CochainMap.eq_of_apply_eq; intro x; rw [show x = 0 from rfl, CochainMap.map_zero, CochainMap.map_zero]
  · apply CochainMap.eq_of_apply_eq; intro x; rw [show x = 0 from rfl, CochainMap.map_zero, CochainMap.map_zero]
  · exact on_congr r _ _ rfl rfl

abbrev map (f : A ⟶ C) (g : B ⟶ D) :
    coprodCat A B ⟶ coprodCat C D :=
  desc (f ≫ inl ..) (g ≫ inr ..)

lemma qff_map {f : A ⟶ C} {g : B ⟶ D} (hf : QuasiFullyFaithful f) (hg : QuasiFullyFaithful g) :
    QuasiFullyFaithful (map f g) := by
  have q (u : Hom zeroHom zeroHom) : u.QuasiIso := by
    have e : u = zeroHom.id := CochainMap.eq_of_apply_eq fun _ => rfl
    rw [e]
    exact CochainMap.quasiIso_id _
  rintro (_|_) (_|_)
  · exact hf _ _
  · exact q _
  · exact q _
  · exact hg _ _

end Coproduct

end

/-! ## Coproduct fibers -/

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat

set_option backward.isDefEq.respectTransparency false

section
variable {I : Type} {F : Discrete I ⥤ DG.DGCat} {c : Cocone F} (hc : IsColimit c)
  (i : Discrete I)

open Category Coproduct

include hc

/-- Separate one summand from all the others. -/
lemma separateSummand :
    ∃ p : c.pt ⟶ coprodCat (F.obj i) c.pt,
      c.ι.app i ≫ p = inl .. ∧
      (∀ j, i ≠ j → c.ι.app j ≫ p = c.ι.app j ≫ inr ..) ∧
      p ≫ desc (c.ι.app i) (𝟙 _) = 𝟙 _ := by
  classical
  let leg (j) : F.obj j ⟶ coprodCat (F.obj i) c.pt :=
    if h : i = j then eqToHom (congrArg F.obj h.symm) ≫ inl ..
    else c.ι.app j ≫ inr ..
  let d : Cocone F := {
    pt := _
    ι := Discrete.natTrans (fun j => leg j)
  }
  have e (j) : c.ι.app j ≫ hc.desc d = leg j := hc.fac d j
  refine ⟨hc.desc d, by simp [e, leg], fun j h => (e j).trans (dite_eq_right h), ?_⟩
  apply hc.hom_ext
  intro j
  erw [← Category.assoc, e, comp_id]
  by_cases h : i = j
  · subst j; simp [leg, inl_desc]
  · simp [leg, h, inr_desc]

lemma coproduct_iso {a b : (F.obj i).Obj} {x y}
    (hx : (c.ι.app i).obj a = x) (hy : (c.ι.app i).obj b = y) :
    IsIso (on (c.ι.app i) hx hy) := by
  subst x y
  obtain ⟨p, hp, _, hr⟩ := separateSummand hc i
  have e (z) : p.obj ((c.ι.app i).obj z) = Sum.inl z := obj_congr hp z
  refine ⟨on p (e a) (e b), ?_, ?_⟩
  · rw [on_comp]
    exact on_congr hp _ _ rfl rfl
  · exact (on_comp p (desc (c.ι.app i) (𝟙 _)) (e a) (e b) rfl rfl).trans
      (on_congr hr _ _ rfl rfl)

lemma coproduct_zero {j} (h : i ≠ j)
    {a : (F.obj i).Obj} {b : (F.obj j).Obj} {x y}
    (hx : (c.ι.app i).obj a = x) (hy : (c.ι.app j).obj b = y) :
    Subsingleton (c.pt.homComplex x y) := by
  subst x y
  obtain ⟨p, hp, hp', hr⟩ := separateSummand hc i
  have e := obj_congr hp a
  have e' := obj_congr (hp' j h) b
  have sec := (on_comp p (desc (c.ι.app i) (𝟙 _)) e e' rfl rfl).trans
    (on_congr hr _ _ rfl rfl)
  refine ⟨fun u v => ?_⟩
  exact (Chains.app_eq u sec).symm.trans (Chains.app_eq v sec)

lemma qff_coproduct {G : Discrete I ⥤ DG.DGCat} {d : Cocone G} (hd : IsColimit d)
    (f : F ⟶ G) (h : ∀ i, QuasiFullyFaithful (f.app i))
    (g : c.pt ⟶ d.pt)
    (w : ∀ i, c.ι.app i ≫ g = f.app i ≫ d.ι.app i) : QuasiFullyFaithful g := by
  intro x y
  change WeakEq (on g (a := x) (b := y) rfl rfl)
  obtain ⟨i, a, hx⟩ := lift_obj hc x
  obtain ⟨j, b, hy⟩ := lift_obj hc y
  have hx' := (obj_congr (w i).symm a).trans (congrArg g.obj hx)
  have hy' := (obj_congr (w j).symm b).trans (congrArg g.obj hy)
  by_cases e : i = j
  · subst j
    have sq : on (c.ι.app i) hx hy ≫ on g rfl rfl =
        on (f.app i) (a := a) (b := b) rfl rfl ≫ on (d.ι.app i) hx' hy' := by
      rw [on_comp, on_comp]; exact on_congr (w i) ..
    have := coproduct_iso hc i hx hy
    have := coproduct_iso hd i hx' hy'
    rw [← WeakEq.right (WeakEq.iso (on (c.ι.app i) hx hy)), sq]
    exact WeakEq.comp (h i a b) (WeakEq.iso _)
  · have := coproduct_zero hc i e hx hy
    have := coproduct_zero hd i e hx' hy'
    have : IsIso (on g (a := x) (b := y) rfl rfl) :=
      (Chains.iso_iff _).mpr ⟨fun _ _ _ => Subsingleton.elim .., fun _ => ⟨0, Subsingleton.elim ..⟩⟩
    exact WeakEq.iso _

end

open MorphismProperty

instance coproducts_morita : IsStableUnderCoproducts.{0} (equivs DG.DGCat) where
  isStableUnderCoproductsOfShape _ := {
    condition := fun _ _ _ _ hc hd f h g w =>
      ⟨qff_coproduct hc hd f (fun i => (h i).1) g w,
        splitGenerates_colimit hd f (fun i => (h i).2) g w⟩
  }

attribute [local instance] relativeDK

instance coproducts_dk : IsStableUnderCoproducts.{0} (equivs DG.DGCat) where
  isStableUnderCoproductsOfShape _ := {
    condition := fun _ _ _ _ hc hd f h g w =>
      ⟨qff_coproduct hc hd f (fun i => (h i).1) g w,
        ess_colimit hd f (fun i => (h i).2) g w⟩
  }

end

/-!
## `QuasiFullyFaithful` through cofibration

`QuasiFullyFaithful` is preserved by pushout along any cofibration.
-/

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat

set_option backward.isDefEq.respectTransparency false

open MorphismProperty

def qffProperty : MorphismProperty DGCat := fun _ _ => QuasiFullyFaithful

instance {J : Type} [SmallCategory J] [IsFiltered J] :
    qffProperty.IsStableUnderColimitsOfShape J where
  condition _ _ _ _ := qff_filtered

variable {A B C D : DG.DGCat}

lemma qff_retract {f : A ⟶ B} {g : C ⟶ D}
    (h : RetractArrow f g) (w : QuasiFullyFaithful g) : QuasiFullyFaithful f := by
  intro a b
  have wl : h.i.left ≫ h.r.left = 𝟙 A := congrArg (·.left) h.retract
  have wr : h.i.right ≫ h.r.right = 𝟙 B := congrArg (·.right) h.retract
  have l (x) : h.r.left.obj (h.i.left.obj x) = x := obj_congr wl x
  have r (x) : h.r.right.obj (h.i.right.obj x) = x := obj_congr wr x
  have t (x) : g.obj (h.i.left.obj x) = h.i.right.obj (f.obj x) :=
    obj_congr h.i.w x
  refine Subcomplexes.weakEq_section (f := on f (a := a) (b := b) rfl rfl)
    (g := on g (t a) (t b)) (w.on _ _)
    (on h.i.left rfl rfl) (on h.r.left (l a) (l b))
    (on h.i.right rfl rfl) (on h.r.right (r _) (r _)) ?_ ?_ ?_ ?_

  · rw [on_comp]; exact on_congr wl _ _ rfl rfl
  · rw [on_comp]; exact on_congr wr _ _ rfl rfl
  · rw [on_comp, on_comp]; exact on_congr h.i.w ..
  · rw [on_comp, on_comp]; exact on_congr h.r.w ..

instance : qffProperty.IsStableUnderRetracts where
  of_retract := qff_retract

lemma qff_iso (f : A ⟶ B) [IsIso f] : QuasiFullyFaithful f :=
  (WeakEq.iso f).1

namespace CofPushout

variable {f : A ⟶ B} {u : A ⟶ C}

lemma through {v : B ⟶ D} {g : C ⟶ D} (sq : IsPushout f u v g) :
    QuasiFullyFaithful (pushout.inl f u) ↔ QuasiFullyFaithful v := by
  constructor
  · intro h; rw [← sq.inl_isoPushout_inv]; exact h.comp (qff_iso _)
  · intro h; rw [← sq.inl_isoPushout_hom]; exact h.comp (qff_iso _)

def preservesQFF : MorphismProperty DGCat :=
  fun A _ f => ∀ ⦃C⦄ (u : A ⟶ C), QuasiFullyFaithful u → QuasiFullyFaithful (pushout.inl f u)

lemma identity (A : DG.DGCat) : preservesQFF (𝟙 A) :=
  fun _ _ h => (through IsPushout.of_id_fst).mpr h

lemma comp (f : A ⟶ B) (k : B ⟶ C)
    (h : preservesQFF f) (t : preservesQFF k) :
    preservesQFF (f ≫ k) := by
  intro X u hu
  exact (through ((IsPushout.of_hasPushout f u).paste_horiz
    (IsPushout.of_hasPushout k _))).mpr (t _ (h _ hu))

lemma split : CellGenerators.ClosedUnderRetract preservesQFF := by
  intro A B C f g s r e h hg D u hu
  exact CellGenerators.test_closedUnderRetract qffProperty (CellGenerators.pushoutInclusion u) f g s
    r e h (hg u hu)

lemma seq : CellGenerators.ClosedUnderSeqComp preservesQFF := by
  intro X c hc h
  have all (n) : preservesQFF (X.map (homOfLE (Nat.zero_le n))) := by
    induction n with
    | zero =>
      rw [show homOfLE (Nat.zero_le 0) = 𝟙 0 from rfl, X.map_id]
      exact identity _
    | succ n ih =>
      rw [show homOfLE (Nat.zero_le n.succ) =
        homOfLE (Nat.zero_le n) ≫ homOfLE (Nat.le_succ n) from rfl, X.map_comp]
      exact comp _ _ ih (h n)
  intro Y u hu
  exact CellGenerators.test_underCocone qffProperty X (CellGenerators.pushoutInclusion u)
    (fun n => all n u hu) hc

lemma cells (x : AttachingCells A) : preservesQFF x.incl := by
  intro Y u hu
  exact (through (x.pushMap_isPushout u).flip).mpr (x.qff_pushMap u hu)

open Coproduct

lemma coprodCat_push (B) (u : A ⟶ C) :
    IsPushout (inl A B) u (map u (𝟙 B)) (inl C B) := by
  apply IsPushout.mk'
  · rfl
  · intro _ p q hp hq
    exact Coproduct.ext hq (congrArg (inr A B ≫ ·) hp)
  · intro _ p q h
    exact ⟨desc q (inr A B ≫ p), Coproduct.ext h.symm rfl, rfl⟩

lemma coprodCat_left (A B) : preservesQFF (inl A B) :=
  fun _ u hu => (through (coprodCat_push _ u)).mpr (qff_map hu (qff_iso _))

lemma coprod_left (A B : DG.DGCat) :
    preservesQFF (coprod.inl : A ⟶ A ⨿ B) :=
  split _ (inl A B)
    (coprod.desc (inl A B) (inr A B))
    (desc coprod.inl coprod.inr)
    (coprod.inl_desc ..)
    (by
      apply coprod.hom_ext
      · rw [coprod.inl_desc_assoc]; rfl
      · rw [coprod.inr_desc_assoc]; rfl)
    (coprodCat_left ..)

lemma cof_preservesQFF : cof DG.DGCat ≤ preservesQFF :=
  cof_induction preservesQFF cells (fun A _ => coprod_left A _) comp seq split

end CofPushout

lemma QuasiFullyFaithful.push {u : A ⟶ C} {f : A ⟶ B} {v : B ⟶ D} {g : C ⟶ D}
    (h : QuasiFullyFaithful u) (sq : IsPushout u f g v) (hf : cof DG.DGCat f) :
      QuasiFullyFaithful v :=
  (CofPushout.through sq.flip).mp (CofPushout.cof_preservesQFF _ hf u h)

end

/-! ## `CofCategory` and `LeftProper` on dg categories -/

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat

instance leftProper_morita : LeftProper DG.DGCat where
  cobase sq hi hf := ⟨hf.1.push sq.flip hi, hf.2.push sq.flip⟩

instance cofCategory_morita : CofCategory DGCat :=
  CellGenerators.cofCategory (fun _ _ _ => weakEq_trivialFib) (fun f _ => morita_sat f)

attribute [local instance] relativeDK

instance leftProper_dk : LeftProper DG.DGCat where
  cobase sq hi hf := ⟨hf.1.push sq.flip hi, hf.2.push sq.flip⟩

instance cofCategory_dk : CofCategory DGCat :=
  CellGenerators.cofCategory (fun _ _ _ => dk_trivialFib) (fun f _ => dk_sat f)

end

end OAI.CategoryTheory.DG.DGCat
