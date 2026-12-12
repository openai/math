import OAI.CategoryTheory.FilteredDG.Reflection
import OAI.CategoryTheory.FilteredDG.TensorLift

/-!
Truncating the convolution on Hom complexes defines the symmetric tensor product for prescribed
grading bounds.
-/

/-! ## `FilteredCat` tensor, objectwise -/

namespace OAI.CategoryTheory.FilteredDG

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open DG OAI.Algebra.BigradedComplex BigradedDG DGCat
open _root_.CategoryTheory MonoidalCategory

variable {U V X Y Z : Cochain}

namespace ChangeBounds
variable {c : GradingBounds} {I J : Type}

structure QuotientMaps {A B : FixedObjects I} (s : HomQuotient c A B) where
  proj (a b) : A.dg.homComplex a b ⟶ B.dg.homComplex a b
  sectionMap (a b) : B.dg.homComplex a b ⟶ A.dg.homComplex a b
  proj_eq (a b) : proj a b = (s.fiber a b).proj
  sectionMap_eq (a b) : sectionMap a b = (s.fiber a b).sectionMap

variable {A B : FixedObjects I}

abbrev QuotientMaps.plain (s : HomQuotient c A B) : QuotientMaps s :=
  ⟨_, _, fun _ _ => rfl, fun _ _ => rfl⟩

abbrev QuotientMaps.homQuotient {s : HomQuotient c A B} (T : QuotientMaps s) :
    HomQuotient c A B where
  fiber a b := {
    proj := T.proj a b
    filteredMap := by rw [T.proj_eq]; exact (s.fiber a b).filteredMap
    sectionMap := T.sectionMap a b
    split := by rw [T.proj_eq,T.sectionMap_eq]; exact (s.fiber a b).split
    preservesWeights := by rw [T.sectionMap_eq]; exact (s.fiber a b).preservesWeights
    section_mem := by rw [T.sectionMap_eq]; exact (s.fiber a b).section_mem
    leftInvOnWeights := by rw [T.sectionMap_eq,T.proj_eq]; exact (s.fiber a b).leftInvOnWeights
  }

  comp := by intros; dsimp; rw [T.proj_eq,T.proj_eq,T.proj_eq]; exact s.comp _ _
  unit := by intro a; dsimp; rw [T.proj_eq]; exact s.unit a

lemma QuotientMaps.map {s : HomQuotient c A B} (T : QuotientMaps s) :
    T.homQuotient.map.underlying = s.map.underlying :=
  DGCat.hom_ext (fun _ => rfl) fun a b => T.proj_eq a b

abbrev cutOnlyF (c : GradingBounds) (P : WeightFiltration X) : ℕ → Submodule ℂ X :=
  if c.cutoff.isSome then P.cutF c else P.F

lemma cutOnlyF_eq (c : GradingBounds) (P : WeightFiltration X) :
    cutOnlyF c P = P.cutF c := by
  unfold cutOnlyF
  split
  · rfl
  rename_i h
  funext n
  apply (P.cut_eq c _).symm
  rintro ⟨i, e, _⟩
  exact h (by rw [e]; rfl)

abbrev cutOnly (c : GradingBounds) (P : WeightFiltration X) : WeightFiltration X :=
  { P with
    F := cutOnlyF c P
    F_mono := by rw [cutOnlyF_eq]; exact (P.cut c).F_mono
    exhaustive := by rw [cutOnlyF_eq]; exact (P.cut c).exhaustive
    stable := by rw [cutOnlyF_eq]; exact (P.cut c).stable
    diff_mem := by rw [cutOnlyF_eq]; exact (P.cut c).diff_mem
    weightOperator_mem := by rw [cutOnlyF_eq]; exact (P.cut c).weightOperator_mem }

lemma cutOnly_eq (c : GradingBounds) (P : WeightFiltration X) : cutOnly c P = P.cut c := by
  unfold cutOnly WeightFiltration.cut
  congr
  exact cutOnlyF_eq c P

abbrev cutOnlySplitTruncation (c : GradingBounds) (P : WeightFiltration X) :
    SplitTruncation c P (cutOnly c P) where
  proj := 𝟙 _
  filteredMap := by rw [cutOnly_eq]; exact P.toCut c
  sectionMap := 𝟙 _
  split _ := rfl
  preservesWeights := rfl
  section_mem := by rw [cutOnly_eq]; exact (splitTruncationCut c P).section_mem
  leftInvOnWeights := fun _ _ _ _ => rfl

abbrev cutOnlyFixedObjects (c : GradingBounds) (A : FixedObjects I) : FixedObjects I where
  dg := A.dg
  filtration a b := cutOnly c (A.filtration a b)
  weightOperator_comp := A.weightOperator_comp
  weightOperator_unit := A.weightOperator_unit
  comp_mem := by
    intro a b d m n x y
    rw [cutOnly_eq, cutOnly_eq, cutOnly_eq]
    exact FilteredCat.comp_cut GradingBounds.full c A.unboundedCat
  unit_mem a := by
    rw [cutOnly_eq]
    exact (A.filtration a a).le_cut c 0 (A.unit_mem a)

abbrev cutOnlyTruncation (c : GradingBounds) (A : FixedObjects I)
    (mask : ∀ a b w, w ∉ c.weights → (A.filtration a b).weightSpace w = ⊥) :
    Truncation c A where
  fixedObjects := cutOnlyFixedObjects c A
  fits := fun a b => ⟨mask a b, by
    change ∀ n, _ → (cutOnly c (A.filtration a b)).F n = _
    rw [cutOnly_eq]
    exact ((Truncation.cut c A mask).fits a b).cut⟩
  homQuotient := ⟨fun _ _ => cutOnlySplitTruncation _ _, fun _ _ _ _ _ => rfl, fun _ => rfl⟩

lemma convolution_out {P : WeightFiltration X} {Q : WeightFiltration Y}
    (p : P.Fits c) (q : Q.Fits c) (w : Weight)
    (test : ∀ u ∈ c.weights, ∀ v ∈ c.weights, u+v ≠ w) :
    (P.convolution Q).weightSpace w = ⊥ := by
  refine bot_unique (fun z hz => P.convolution_eigenspace_induction Q w
    (motive := (· = 0)) rfl (by simp) ?_ z hz)
  intro u v e x y hx hy
  by_cases a : u ∈ c.weights
  · have b : v ∉ c.weights := fun k => test u a v k e
    rw [q.eq_zero_of_excluded b hy, map_zero]
  · rw [p.eq_zero_of_excluded a hx, map_zero]
    rfl

lemma convolution_strict {P : WeightFiltration X} {Q : WeightFiltration Y} (h : c.strict = true)
    (p : P.Fits c) (q : Q.Fits c) (w : Weight) (hw : w ∉ c.weights) :
    (P.convolution Q).weightSpace w = ⊥ :=
  convolution_out p q w (fun _ a _ b e => hw (e ▸ c.add_mem h a b))

/-- Choice of quotient tensor. -/
structure TensorTruncation (c : GradingBounds) where
  pair (A B : FilteredCat c) : Truncation c ((fixedObjects A).convolution (fixedObjects B))
  left (A B C : FilteredCat c) :
    QuotientMaps ((pair A B).homQuotient.convolution (HomQuotient.refl c (fixedObjects C)))
  right (A B C : FilteredCat c) :
    QuotientMaps ((HomQuotient.refl c (fixedObjects A)).convolution (pair B C).homQuotient)

/-- Always available via reflection. -/
abbrev TensorTruncation.canonical (c : GradingBounds) : TensorTruncation c where
  pair _ _ := Truncation.canon c _
  left _ _ _ := .plain _
  right _ _ _ := .plain _

abbrev TensorTruncation.strict (h : c.strict = true) : TensorTruncation c where
  pair A B := cutOnlyTruncation c _ fun _ _ => convolution_strict h (A.fits ..) (B.fits ..)
  left _ _ _ :=
    ⟨fun _ _ => 𝟙 _, fun _ _ => 𝟙 _,
      fun _ _ => (id_tensorHom_id _ _).symm,
      fun _ _ => (id_tensorHom_id _ _).symm⟩
  right _ _ _ :=
    ⟨fun _ _ => 𝟙 _, fun _ _ => 𝟙 _,
      fun _ _ => (id_tensorHom_id _ _).symm,
      fun _ _ => (id_tensorHom_id _ _).symm⟩

def tensorTruncation (c : GradingBounds) : TensorTruncation c :=
  if h : c.strict = true then .strict h else .canonical c

end ChangeBounds

end

end OAI.CategoryTheory.FilteredDG

/-! ## `FilteredCat` tensor -/

namespace OAI.CategoryTheory.FilteredDG

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open DG OAI.Algebra.BigradedComplex BigradedDG DGCat
open _root_.CategoryTheory MonoidalCategory

variable {U V X Y Z : Cochain}

variable {c : GradingBounds}

namespace ChangeBounds

abbrev tensorEpis : TensorEpis DG.DGCat where
  mem := SurjectiveDG
  id := SurjectiveDG.id
  comp := SurjectiveDG.comp
  tensor := SurjectiveDG.tensor
  epi := SurjectiveDG.epi

namespace Truncation

variable {I J : Type} {A : FixedObjects I} {B : FixedObjects J}
variable (s : Truncation c A) (t : Truncation c B) (f : FixedObjects.Hom A B)
  (g : FixedObjects.Hom B A)

lemma send_inv (e : f.underlying ≫ g.underlying = 𝟙 _) :
    s.send t f ≫ t.send s g = 𝟙 _ := by
  apply FilteredCat.hom_ext
  change (s.send t f).underlying ≫ (t.send s g).underlying = 𝟙 _
  have : Epi s.μ := s.homQuotient.full.epi
  rw [← cancel_epi s.μ, ← Category.assoc, μ_send, Category.assoc,
    μ_send, ← Category.assoc, e, Category.id_comp, Category.comp_id]

abbrev sendIso (fg : f.underlying ≫ g.underlying = 𝟙 _) (gf : g.underlying ≫ f.underlying = 𝟙 _) :
    s.filteredCat ≅ t.filteredCat :=
  ⟨s.send t f, t.send s g, s.send_inv t f g fg, t.send_inv s g f gf⟩

end Truncation

namespace TensorTruncation

abbrev tensorUnit (c : GradingBounds) : FilteredCat c :=
  FixedObjects.tensorUnit.filteredCat (FixedObjects.tensorUnit_fits c)

variable (S : TensorTruncation c) (A B C : FilteredCat c)

abbrev selfTruncation : Truncation c (fixedObjects A) := .refl (fixedObjects A) A.fits

abbrev tensorObj : FilteredCat c := (S.pair A B).filteredCat

abbrev μ : A.underlying ⊗ B.underlying ⟶ (S.tensorObj A B).underlying := (S.pair A B).μ

abbrev triple :
    Truncation c (((fixedObjects A).convolution (fixedObjects B)).convolution (fixedObjects C)) :=
  let D := S.pair (S.tensorObj A B) C
  ⟨D.fixedObjects, D.fits, (S.left A B C).homQuotient.trans D.homQuotient⟩

lemma triple_μ :
    (S.triple A B C).μ =
      whiskerRight (S.μ A B) C.underlying ≫ S.μ (S.tensorObj A B) C := by
  change (S.left A B C).homQuotient.map.underlying ≫ S.μ (S.tensorObj A B) C = _
  rw [QuotientMaps.map]
  rfl

abbrev tripleR :
    Truncation c ((fixedObjects A).convolution ((fixedObjects B).convolution (fixedObjects C))) :=
  let D := S.pair A (S.tensorObj B C)
  ⟨D.fixedObjects, D.fits, (S.right A B C).homQuotient.trans D.homQuotient⟩

lemma tripleR_μ :
    (S.tripleR A B C).μ =
      whiskerLeft A.underlying (S.μ B C) ≫ S.μ A (S.tensorObj B C) := by
  change (S.right A B C).homQuotient.map.underlying ≫ S.μ A (S.tensorObj B C) = _
  rw [QuotientMaps.map]
  rfl

abbrev assoc : S.tensorObj (S.tensorObj A B) C ≅ S.tensorObj A (S.tensorObj B C) :=
  (S.triple A B C).sendIso (S.tripleR A B C)
    (FixedObjects.assoc ..) (FixedObjects.assocInv ..)
    (Iso.hom_inv_id (α_ A.underlying B.underlying C.underlying))
    (Iso.inv_hom_id (α_ A.underlying B.underlying C.underlying))

lemma via_assoc :
    whiskerRight (S.μ A B) C.underlying ≫ S.μ _ _ ≫
        (S.assoc A B C).hom.underlying =
      (α_ A.underlying B.underlying C.underlying).hom ≫
        whiskerLeft A.underlying (S.μ B C) ≫ S.μ _ _ := by
  rw [← Category.assoc]
  refine Eq.trans (congrArg (· ≫ (S.assoc A B C).hom.underlying) (S.triple_μ A B C).symm) ?_
  refine Eq.trans ?_ (congrArg ((α_ A.underlying B.underlying C.underlying).hom ≫ ·)
      (S.tripleR_μ A B C))
  exact (S.triple A B C).μ_send (S.tripleR A B C)
    (FixedObjects.assoc (fixedObjects A) (fixedObjects B) (fixedObjects C))

abbrev leftIso : S.tensorObj (tensorUnit c) A ≅ A :=
  (S.pair (tensorUnit c) A).sendIso (selfTruncation A)
    ((fixedObjects A).left) ((fixedObjects A).leftInv)
    (λ_ A.underlying).hom_inv_id (λ_ A.underlying).inv_hom_id

lemma μ_left :
    S.μ (tensorUnit c) A ≫ (S.leftIso A).hom.underlying = (λ_ A.underlying).hom :=
  Eq.trans ((S.pair (tensorUnit c) A).μ_send (selfTruncation A) (fixedObjects A).left)
    (Category.comp_id (λ_ A.underlying).hom)

abbrev rightIso : S.tensorObj A (tensorUnit c) ≅ A :=
  (S.pair A (tensorUnit c)).sendIso (selfTruncation A)
    ((fixedObjects A).right) ((fixedObjects A).rightInv)
    (ρ_ A.underlying).hom_inv_id (ρ_ A.underlying).inv_hom_id

lemma μ_right :
    S.μ A (tensorUnit c) ≫ (S.rightIso A).hom.underlying = (ρ_ A.underlying).hom :=
  Eq.trans ((S.pair A (tensorUnit c)).μ_send (selfTruncation A) (fixedObjects A).right)
    (Category.comp_id (ρ_ A.underlying).hom)

abbrev flip : S.tensorObj A B ≅ S.tensorObj B A :=
  (S.pair A B).sendIso (S.pair B A)
    (FixedObjects.flip (fixedObjects A) (fixedObjects B)) (FixedObjects.flip (fixedObjects B)
        (fixedObjects A))
    (SymmetricCategory.symmetry A.underlying B.underlying)
    (SymmetricCategory.symmetry B.underlying A.underlying)

variable {A B C}

abbrev map {D : FilteredCat c} (f : A ⟶ B) (g : C ⟶ D) :
    S.tensorObj A C ⟶ S.tensorObj B D :=
  (S.pair A C).send (S.pair B D) (FixedObjects.convolutionMap
    (A := fixedObjects A) (B := fixedObjects C) (A' := fixedObjects B) (B' := fixedObjects D) f g)

@[implicit_reducible] def tensorLift : TensorLift (FilteredCat.total c) tensorEpis where
  unitObj := tensorUnit c
  tensorObj := S.tensorObj
  map := S.map
  ε := 𝟙 _
  μ := S.μ
  left := S.leftIso
  right := S.rightIso
  assoc := S.assoc
  flip := S.flip
  natural := fun {A B C D} f g =>
    (S.pair A C).μ_send (S.pair B D) (FixedObjects.convolutionMap
      (A := fixedObjects A) (B := fixedObjects C) (A' := fixedObjects B) (B' := fixedObjects D) f g)
  via_left X := by
    erw [id_whiskerRight (𝟙_ DG.DGCat) X.underlying, Category.id_comp]
    exact S.μ_left X
  via_right X := by
    erw [whiskerLeft_id X.underlying (𝟙_ DG.DGCat), Category.id_comp]
    exact S.μ_right X

  via_assoc := S.via_assoc
  via_flip X Y := (S.pair X Y).μ_send (S.pair Y X) (FixedObjects.flip (fixedObjects X) (fixedObjects Y))
  good_unit := SurjectiveDG.id _
  good_tensor X Y := (S.pair X Y).homQuotient.full

end TensorTruncation

abbrev tensorLift (c : GradingBounds) : TensorLift (FilteredCat.total c) tensorEpis :=
  (tensorTruncation c).tensorLift

end ChangeBounds

namespace FilteredCat
open ChangeBounds

instance : MonoidalCategory (FilteredCat c) := (tensorLift c).monoidal

instance : SymmetricCategory (FilteredCat c) := (tensorLift c).symmetric

instance : (total c).LaxBraided := (tensorLift c).lax

end FilteredCat

end

end OAI.CategoryTheory.FilteredDG

namespace OAI.CategoryTheory.FilteredDG

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open DG OAI.Algebra.BigradedComplex BigradedDG DGCat
open _root_.CategoryTheory MonoidalCategory

variable {U V X Y Z : Cochain}

variable {c : GradingBounds}

namespace GradingBounds

class AddClosed (c : GradingBounds) : Prop where
  closed : ∀ ⦃u v⦄, u ∈ c.weights → v ∈ c.weights → u + v ∈ c.weights

lemma addClosed (h : c.strict = true) : c.AddClosed :=
  ⟨c.add_mem h⟩

class IsTrue (b : Bool) : Prop where
  eq : b = true

instance : IsTrue true := ⟨rfl⟩

instance [IsTrue c.strict] : AddClosed c := addClosed IsTrue.eq

/-- `GradingBounds` in strict mode. -/
abbrev strictBounds (c : GradingBounds) [c.AddClosed] : GradingBounds :=
  { c with strict := true, add_mem := fun _ => AddClosed.closed }

end GradingBounds

namespace ChangeBounds

abbrev InverseData.ofIso {C : Type*} [Category C] {X Y : C} {f : X ⟶ Y} (h : IsIso f) :
    InverseData f :=
  ⟨CategoryTheory.inv f, IsIso.hom_inv_id _, IsIso.inv_hom_id _⟩

lemma InverseData.isIso {C : Type*} [Category C] {X Y : C} {f : X ⟶ Y} (r : InverseData f) :
    IsIso f := ⟨r.inv, r.hom_inv, r.inv_hom⟩

lemma InverseData.hom_inv_apply {f : X ⟶ Y} (r : InverseData f) (y) : f (r.inv y) = y :=
  DFunLike.congr_fun r.inv_hom y

lemma InverseData.injective {f : X ⟶ Y} (r : InverseData f) : Function.Injective f :=
  ((Chains.iso_iff _).mp r.isIso).1

variable {A B : DG.DGCat} (f : A ⟶ B)
variable (e : A.Obj ≃ B.Obj) (w : ∀ b, f.obj (e.symm b) = b)
variable (r : ∀ a b, InverseData (DGCat.on f (w a) (w b)))

abbrev inverseMap : B ⟶ A where
  obj := e.symm
  map a b := (r a b).inv
  map_comp := by
    intro a b d x y
    apply (r a d).injective
    rw [(r a d).hom_inv_apply]
    exact ((DGCat.on_mul f (w a) (w b) (w d) _ _).trans
      (congrArg₂ (fun x y => (B.comp a b d).e x y) ((r b d).hom_inv_apply x) ((r a b).hom_inv_apply y))).symm
  map_unit := by
    intro a
    apply (r a a).injective
    exact ((r a a).hom_inv_apply _).trans (DGCat.on_unit f _).symm

lemma inverseMap_hom :
    inverseMap f e w r ≫ f = 𝟙 _ :=
  DGCat.hom_ext w fun a b =>
    (DGCat.on_comp (inverseMap f e w r) f rfl rfl (w a) (w b)).symm.trans
      (r a b).inv_hom

lemma hom_inverseMap :
    f ≫ inverseMap f e w r = 𝟙 _ := by
  have h : SurjectiveDG (inverseMap f e w r) :=
    ⟨e.symm.surjective, fun a b x => ⟨_, DFunLike.congr_fun (r a b).hom_inv x⟩⟩
  have := h.epi
  rw [← cancel_epi (inverseMap f e w r), ← Category.assoc, inverseMap_hom, Category.id_comp,
    Category.comp_id]

/-- Explicit `DG.DGCat` inverse from chain inverses on fibers. -/
abbrev dgInverseData : InverseData f :=
  ⟨inverseMap f e w r, hom_inverseMap f e w r, inverseMap_hom f e w r⟩

end ChangeBounds

namespace FilteredCat

variable (A B : FilteredCat c)

abbrev tensorComparison : A.underlying ⊗ B.underlying ⟶ (A ⊗ B).underlying :=
  Functor.LaxMonoidal.μ (total c) A B

abbrev tensorTruncation (i j : A.Obj × B.Obj) :
    SplitTruncation c ((A.filtration i.1 j.1).convolution (B.filtration i.2 j.2))
      ((A ⊗ B).filtration i j) :=
  ((ChangeBounds.tensorTruncation c).pair A B).homQuotient.fiber i j

lemma tensorComparison_epi : Epi (tensorComparison A B) :=
  ChangeBounds.SurjectiveDG.epi ((ChangeBounds.tensorTruncation c).pair A B).homQuotient.full

lemma tensorComparison_natural {A' B' : FilteredCat c} (f : A ⟶ A') (g : B ⟶ B') :
    (f.underlying ⊗ₘ g.underlying) ≫ tensorComparison A' B' = tensorComparison A B ≫
      (f ⊗ₘ g).underlying :=
  Functor.LaxMonoidal.μ_natural (total c) f g

end FilteredCat
open ChangeBounds

lemma SplitTruncation.cancel {P : WeightFiltration X} {Q : WeightFiltration Y}
    (s : SplitTruncation c P Q)
    (mask : ∀ w, w ∉ c.weights → P.weightSpace w = ⊥) :
    s.proj ≫ s.sectionMap = 𝟙 _ := by
  apply DFunLike.ext
  intro x
  change s.sectionMap (s.proj x) = x
  induction x using P.induction with
  | zero => simp
  | add x y a b => rw [map_add, map_add, a, b]
  | weight w x h =>
    by_cases k : w ∈ c.weights
    · exact s.leftInvOnWeights k h
    rw [mask w k] at h
    rw [show x = 0 from h]
    simp

lemma WeightFiltration.Fits.convolution_mask [c.AddClosed] {P : WeightFiltration X}
    {Q : WeightFiltration Y}
    (p : P.Fits c) (q : Q.Fits c) (w) (hw : w ∉ c.weights) :
    (P.convolution Q).weightSpace w = ⊥ :=
  convolution_out p q w fun _ a _ b e => hw (e ▸ GradingBounds.AddClosed.closed a b)

namespace FilteredCat
variable [c.AddClosed] (A B : FilteredCat c)

def tensorInverse : InverseData (tensorComparison A B) :=
  dgInverseData _ (Equiv.refl _) (fun _ => rfl) fun i j =>
    let s := FilteredCat.tensorTruncation A B i j
    ⟨s.sectionMap, s.cancel ((A.fits ..).convolution_mask (B.fits ..)), s.section_comp⟩

instance : (total c).Braided :=
  toBraided (total c) (InverseData.id _) tensorInverse

end FilteredCat

end

end OAI.CategoryTheory.FilteredDG

namespace OAI.CategoryTheory.FilteredDG

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open DG OAI.Algebra.BigradedComplex BigradedDG DGCat
open _root_.CategoryTheory MonoidalCategory

variable {U V X Y Z : Cochain}

variable {c d : GradingBounds}

namespace GradingBounds

class TensorCompatible (c d : GradingBounds) : Prop where
  addWeights : ∀ ⦃u v⦄, u ∈ c.weights → v ∈ c.weights →
    u+v ∈ d.weights → u+v ∈ c.weights
  compatibleCutoff : d.EarlierCutoff c ∨ c.AtCutoff 0

lemma Tighter.tensorCompatible (h : d.Tighter c) : c.TensorCompatible d :=
  ⟨fun _ _ _ _ k => h.weights k, .inl h.earlierCutoff⟩

lemma tensorCompatible_of_addClosed [c.AddClosed] (h : d.EarlierCutoff c ∨ c.AtCutoff 0) :
    c.TensorCompatible d :=
  ⟨fun _ _ a b _ => AddClosed.closed a b, h⟩

/-- No intermediate cutoff. -/
class UnboundedOrZero (cut : Option ℕ) : Prop where
  cases : cut = none ∨ cut = some 0

instance : UnboundedOrZero none := ⟨.inl rfl⟩

instance : UnboundedOrZero (some 0) := ⟨.inr rfl⟩

lemma not_atCutoff (h : c.cutoff = none) (n) : ¬ c.AtCutoff n := by
  rintro ⟨i, e, _⟩
  rw [h] at e
  cases e

lemma stages_of_unboundedOrZero [UnboundedOrZero c.cutoff] : d.EarlierCutoff c ∨ c.AtCutoff 0 := by
  rcases UnboundedOrZero.cases (cut := c.cutoff) with h|h
  · exact .inl (fun _ k => (not_atCutoff h _ k).elim)
  · exact .inr ⟨0, h, le_rfl⟩

instance [UnboundedOrZero c.cutoff] [c.AddClosed] : c.TensorCompatible d :=
  tensorCompatible_of_addClosed stages_of_unboundedOrZero

lemma unfiltered_tighter (c : GradingBounds) : c.unfiltered.Tighter c :=
  ⟨le_rfl, fun _ _ => ⟨0, rfl, Nat.zero_le _⟩⟩

instance : c.TensorCompatible c.unfiltered := (unfiltered_tighter c).tensorCompatible

end GradingBounds

namespace WeightFiltration

lemma convolution_full {P : WeightFiltration X} {Q : WeightFiltration Y}
    (p : P.F 0 = ⊤) (q : Q.F 0 = ⊤) (n) :
    (P.convolution Q).F n = ⊤ := by
  apply top_unique
  intro z hz
  clear hz
  induction z using Tensor.induction with
  | _zero => exact zero_mem _
  | _add _ _ a b => exact add_mem a b
  | _prod x y =>
    exact product_mem_convolution _ _ (show 0+0 ≤ n from Nat.zero_le _)
      (by rw [p]; trivial) (by rw [q]; trivial)

end WeightFiltration

namespace ChangeBounds
section
variable {P : WeightFiltration X} {Q : WeightFiltration Y} {R : WeightFiltration Z}

abbrev changeTensorBounds (s : SplitTruncation c (P.convolution Q) R) (p : P.Fits c) (q : Q.Fits c)
    (d : GradingBounds) [h : c.TensorCompatible d] : SplitTruncation d (P.convolution Q) R :=
  { s with
    section_mem := by
      intro n k z hz
      rcases h.compatibleCutoff with e|e
      · exact s.section_mem (fun t => k (e t)) hz
      · rw [WeightFiltration.convolution_full (p.top e) (q.top e)]
        trivial
    leftInvOnWeights := by
      intro w k x hx
      by_cases m : w ∈ c.weights
      · exact s.leftInvOnWeights m hx
      · have b : (P.convolution Q).weightSpace w = ⊥ :=
          convolution_out p q w (fun _ a _ b e => m (e ▸ h.addWeights a b (e.symm ▸ k)))
        rw [b] at hx
        rw [show x = 0 from hx, map_zero, map_zero] }

end

variable (A B : FilteredCat c)

abbrev changeTensorBoundsHomQuotient (d : GradingBounds) [c.TensorCompatible d] :
    HomQuotient d ((fixedObjects A).convolution (fixedObjects B)) (fixedObjects (A ⊗ B)) :=
  let s := ((tensorTruncation c).pair A B).homQuotient
  ⟨fun i j => changeTensorBounds (s.fiber i j) (A.fits ..) (B.fits ..) d, @s.comp, s.unit⟩

end ChangeBounds

end

end OAI.CategoryTheory.FilteredDG
