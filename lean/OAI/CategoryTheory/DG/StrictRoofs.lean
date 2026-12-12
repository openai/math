import OAI.CategoryTheory.BigradedDG.Morita.Adjunction
import OAI.CategoryTheory.DG.NerveCocone
import OAI.CategoryTheory.DG.SmallModelFamily
import OAI.CategoryTheory.DG.ZigzagEquivalence

/-!
Comparing strict roofs in a small family of models with unrestricted roofs gives a criterion on roof
spaces.
-/

/-!
## Two roof categories

The strict model roof category (small `StrictRightRoof`) maps to `LabelledRoof`. Its comma
categories are strict model roof categories as well.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor
open Function (Bijective Surjective Injective)
open OAI.Algebra.BigradedComplex BigradedDG

open MarkedDG

namespace SmallModelFamily
variable {P : SmallModelFamily} {X Y : MarkedDG}

structure StrictRoof (P : SmallModelFamily) (a : X ⟶ Y) where
  slot : P.Slot
  sourceLeg : X.dgCat ⟶ P.model slot
  targetLeg : Y.dgCat ⟶ P.model slot
  dk : DKEquivalence (strict targetLeg)
  comparison : X.Obj → ArrowUnit (P.model slot).marked.dg
  via : Comparison (strict sourceLeg) (a ≫ strict targetLeg) comparison

namespace StrictRoof
variable {a : X ⟶ Y}

def asRoof (A : P.StrictRoof a) : StrictRightRoof a :=
  ⟨_, A.sourceLeg, A.targetLeg, A.dk, A.comparison, A.via⟩

instance : SmallCategory (P.StrictRoof a) where
  Hom A B := A.asRoof ⟶ B.asRoof
  id A := 𝟙 A.asRoof
  comp f g := f ≫ g
  id_comp f := id_comp f
  comp_id f := comp_id f
  assoc f g h := assoc f g h

def forget : P.StrictRoof a ⥤ StrictRightRoof a where
  obj := asRoof
  map f := f

def label (A : P.StrictRoof a) : P.LabelledRoof a :=
  ⟨⟨_, .inl A.targetLeg, A.dk⟩, A.sourceLeg, A.comparison, A.via⟩

variable {A B : P.StrictRoof a}

def labelMap (f : A ⟶ B) : A.label ⟶ B.label where
  right := ⟨f.map, 1, comparison_one.mpr ((strict_comp A.targetLeg f.map).symm.trans (congrArg strict f.target_comm))⟩
  source_comm := f.source_comm
  comparison_comm x := (mul_one _).trans (f.component_comm x)

def embed : P.StrictRoof a ⥤ P.LabelledRoof a where
  obj := label
  map := labelMap
  map_id _ := LabelledRoof.Hom.ext (WeakTarget.Hom.ext rfl fun _ => rfl)
  map_comp {A B C} f g := LabelledRoof.Hom.ext (WeakTarget.Hom.ext rfl fun y => by
    change 1 = (strict g.map).arrowUnit 1 * 1
    rw [map_one, one_mul])

variable {D : P.LabelledRoof a} {s t : StructuredArrow D embed}

def split (s : StructuredArrow D embed) : P.StrictRoof D.weakTarget.targetLeg where
  slot := s.right.slot
  sourceLeg := s.right.targetLeg
  targetLeg := s.hom.right.map
  dk := s.hom.right.dk
  comparison y := (s.hom.right.tag y)⁻¹
  via := s.hom.right.via.symm

lemma parts (f : s.right ⟶ t.right) :
    s.hom ≫ embed.map f = t.hom ↔
      s.hom.right.map ≫ f.map = t.hom.right.map ∧
      ∀ y, (strict f.map).arrowUnit (s.hom.right.tag y) = t.hom.right.tag y := by
  refine ⟨fun h => ⟨congrArg (fun k => k.right.map) h, fun y =>
    (mul_one _).symm.trans (congrArg (fun k => k.right.tag y) h)⟩, ?_⟩
  exact fun h => LabelledRoof.Hom.ext (WeakTarget.Hom.ext h.1 fun y => (mul_one _).trans (h.2 y))

def splitMap (f : s ⟶ t) : split s ⟶ split t :=
  let h := (parts f.right).mp (StructuredArrow.w f)
  ⟨f.right.map, f.right.target_comm, h.1, fun y => by
    have eq (z : StructuredArrow D embed) (y) :
        (z.hom.right.tag y)⁻¹ = (split z).asRoof.component y := rfl
    rw [← eq, ← eq]
    erw [_root_.map_inv, h.2]⟩

def splitF (D : P.LabelledRoof a) :
    StructuredArrow D embed ⥤ P.StrictRoof D.weakTarget.targetLeg where
  obj := split
  map := splitMap
  map_id _ := StrictRightRoof.hom_ext rfl
  map_comp _ _ := StrictRightRoof.hom_ext rfl

instance : (splitF D).Faithful where
  map_injective := fun e => StructuredArrow.hom_ext _ _ <|
    StrictRightRoof.hom_ext (congrArg (fun k => k.map) e)

lemma splitTag (z : StructuredArrow D embed) (y) :
    (z.hom.right.tag y)⁻¹ = (split z).asRoof.component y := rfl

private def mapComponent {M N : DG.DGCat} (u : M ⟶ N) (i) := (strict u).arrowUnit i

instance : (splitF D).Full where
  map_surjective {s t} (f : split s ⟶ split t) := by
    let u : s.right.asRoof.apex ⟶ t.right.asRoof.apex := f.map
    have tag (y) : (strict u).arrowUnit (s.hom.right.tag y) = t.hom.right.tag y := by
      have e := f.component_comm y
      rw [← splitTag, ← splitTag, _root_.map_inv] at e
      have r : mapComponent f.map (s.hom.right.tag y) = t.hom.right.tag y := by
        unfold mapComponent
        exact inv_injective e
      change mapComponent u (s.hom.right.tag y) = t.hom.right.tag y
      exact r
    have inte : s.hom.right.map ≫ u = t.hom.right.map := f.target_comm
    have leg : s.right.sourceLeg ≫ u = t.right.sourceLeg :=
      calc
        _ = (D.sourceLeg ≫ s.hom.right.map) ≫ u := congrArg (· ≫ _) s.hom.source_comm.symm
        _ = _ := by erw [assoc, inte]; exact t.hom.source_comm
    have lab (x) :
        (strict u).arrowUnit (s.right.asRoof.component x) = t.right.asRoof.component x := by
      have e :
          (strict s.hom.right.map).arrowUnit (D.comparison x) * s.hom.right.tag (a.obj x) =
            s.right.asRoof.component x :=
        s.hom.comparison_comm x
      erw [← e, map_mul, tag, ← comp_arrowUnit, ← strict_comp, inte]
      exact t.hom.comparison_comm x
    let g : s.right ⟶ t.right := ⟨u, leg, f.source_comm, lab⟩
    exact ⟨StructuredArrow.homMk g ((parts g).mpr ⟨inte, tag⟩), StrictRightRoof.hom_ext rfl⟩

def glueRoof (A : P.StrictRoof D.weakTarget.targetLeg) : P.StrictRoof a where
  slot := A.slot
  sourceLeg := D.sourceLeg ≫ A.targetLeg
  targetLeg := A.sourceLeg
  dk := A.via.symm.dk (D.weakTarget.dk.comp A.dk)
  comparison x := (strict A.targetLeg).arrowUnit (D.comparison x) * (A.comparison (a.obj x))⁻¹
  via := by
    have w := D.via.post (strict A.targetLeg)
    rw [assoc] at w
    rw [strict_comp]
    exact w.trans (A.via.symm.pre a)

def toGlued (A : P.StrictRoof D.weakTarget.targetLeg) : D ⟶ embed.obj (glueRoof A) where
  right := ⟨A.targetLeg, A.comparison⁻¹, A.via.symm⟩
  source_comm := rfl
  comparison_comm _ := rfl

def source (A : P.StrictRoof D.weakTarget.targetLeg) : StructuredArrow D embed :=
  StructuredArrow.mk (toGlued A)

lemma recover (A : P.StrictRoof D.weakTarget.targetLeg) : split (source A) = A := by
  have e : (split (source A)).comparison = A.comparison :=
    show A.comparison⁻¹⁻¹ = A.comparison from inv_inv _
  cases A
  exact (StrictRoof.mk.injEq ..).mpr ⟨rfl, .rfl, .rfl, heq_of_eq e⟩

instance : (splitF D).IsEquivalence where
  essSurj := ⟨fun A => ⟨source A, ⟨eqToIso (recover A)⟩⟩⟩

end StrictRoof
end SmallModelFamily

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor
open Function (Bijective Surjective Injective)
open OAI.Algebra.BigradedComplex BigradedDG

open MarkedDG Filter

namespace SmallModelFamily

abbrev range (P : SmallModelFamily) : Set DGCat := Set.range P.model

lemma mem_range (P : SmallModelFamily) (i) : P.model i ∈ P.range := ⟨i, rfl⟩

def modelFilter : Filter SmallModelFamily where
  sets := {p | ∀ᶠ S in clubFilter DG.DGCat, ∀ P : SmallModelFamily, P.range = S → P ∈ p}
  univ_sets := by
    simp only [Set.mem_ofPred_eq]
    exact .of_forall fun _ _ _ => trivial
  sets_of_superset h e := by
    simp only [Set.mem_ofPred_eq] at *
    exact Filter.Eventually.mono h fun _ t P i => e (t P i)
  inter_sets h k := by
    simp only [Set.mem_ofPred_eq] at *
    exact (Filter.Eventually.and h k).mono fun _ t P i => ⟨t.1 P i, t.2 P i⟩

namespace modelFilter

lemma iff {p : SmallModelFamily → Prop} :
    (∀ᶠ P in modelFilter, p P) ↔
    ∀ᶠ S in clubFilter DG.DGCat, ∀ P : SmallModelFamily, P.range = S → p P := Iff.rfl

instance [LocallySmall.{0} MarkedDG] : modelFilter.NeBot := by
  constructor
  intro e
  have : ∀ᶠ _ in modelFilter, False := by simp [e]
  obtain ⟨S, h, s⟩ := ((iff.mp this).and (clubFilter.small DG.DGCat)).exists
  exact h _ (ofSmall_range SmallHomCover.ofSmall S s)

lemma mem (X : DG.DGCat) : ∀ᶠ P : SmallModelFamily in modelFilter, X ∈ P.range :=
  iff.mpr ((clubFilter.mem X).mono fun _ hx _ e => by rw [e]; exact hx)

variable {I : Type*}

lemma all {p : SmallModelFamily → I → Prop} [Small.{0} I]
    (h : ∀ i, ∀ᶠ P in modelFilter, p P i) :
    ∀ᶠ P in modelFilter, ∀ i, p P i :=
  iff.mpr ((clubFilter.all fun i => iff.mp (h i)).mono fun _ g P e i => g i P e)

lemma each {p : SmallModelFamily → DG.DGCat → Prop} (h : ∀ x, ∀ᶠ P in modelFilter, p P x) :
    ∀ᶠ P : SmallModelFamily in modelFilter, ∀ x ∈ P.range, p P x :=
  iff.mpr ((clubFilter.each fun x => iff.mp (h x)).mono fun _ g P e x hx =>
    g x (by rw [← e]; exact hx) P e)

lemma tuple [Finite I] {p : SmallModelFamily → (I → DG.DGCat) → Prop}
    (h : ∀ x, ∀ᶠ P in modelFilter, p P x) :
    ∀ᶠ P : SmallModelFamily in modelFilter, ∀ x, (∀ i, x i ∈ P.range) → p P x :=
  iff.mpr ((clubFilter.tuple fun x => iff.mp (h x)).mono fun _ g P e x hx =>
    g x (by rw [← e]; exact hx) P e)

end modelFilter

namespace StrictRoof

variable {X Y : MarkedDG} (a : X ⟶ Y) (P : SmallModelFamily)

abbrev modelRoofs := (StrictRightRoof.apex (a := a)) ⁻¹' P.range

def inside : P.StrictRoof a ⥤ (clubFilter.sub (modelRoofs a P)).FullSubcategory :=
  (clubFilter.sub (modelRoofs a P)).lift forget fun A => P.mem_range A.slot

lemma surjective_roofs (B : StrictRightRoof a) (h : B ∈ modelRoofs a P) :
    ∃ A : P.StrictRoof a, A.asRoof = B := by
  obtain ⟨C, g, j, d, p, v⟩ := B
  obtain ⟨i, e⟩ := h
  change _ = C at e
  subst C
  exact ⟨⟨i, g, j, d, p, v⟩, rfl⟩

instance : (inside a P).IsEquivalence where
  faithful := ⟨fun h => congrArg (fun k => k.hom) h⟩
  full := ⟨fun f => ⟨f.hom, rfl⟩⟩
  essSurj := ⟨fun B => by
    obtain ⟨A, e⟩ := surjective_roofs a P B.obj B.property
    exact ⟨A, ⟨eqToIso (ObjectProperty.FullSubcategory.ext e)⟩⟩⟩

lemma modelRoofs_small : Small.{0} (modelRoofs a P) := by
  apply small_of_surjective (f := fun A : P.StrictRoof a =>
    (⟨A.asRoof, P.mem_range A.slot⟩ : modelRoofs a P))
  intro B
  obtain ⟨A, e⟩ := surjective_roofs a P B B.property
  exact ⟨A, Subtype.ext e⟩

lemma eventually_finiteDiagramConnected [LocallySmall.{0} MarkedDG]
    (h : DiagramConnected (StrictRightRoof a)) :
    ∀ᶠ P : SmallModelFamily in modelFilter, FiniteDiagramConnected (P.StrictRoof a) := by
  have small (S : Set DG.DGCat) (s : Small.{0} S) :
      Small.{0} (StrictRightRoof.apex (a := a) ⁻¹' S) := by
    rw [← ofSmall_range SmallHomCover.ofSmall S s]
    exact modelRoofs_small a _
  rw [modelFilter.iff]
  refine ((clubFilter.preimage _ small).eventually h.finiteDiagramConnected).mono fun S m P e => ?_
  subst S
  exact (ZigzagEquivalence.equivalence (inside a P)).finiteDiagramConnected.mpr m

end StrictRoof
end SmallModelFamily

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor
open Function (Bijective Surjective Injective)
open OAI.Algebra.BigradedComplex BigradedDG

open MarkedDG Filter

class RoofContractibility : Prop where
  strictRoofs {X Y : MarkedDG} {a : X ⟶ Y} : CoherentEnd a → DiagramConnected (StrictRightRoof a)
  finiteDiagramConnected {I : Type} [SmallCategory I] : FiniteDiagramConnected I → Aspheric I

namespace SmallModelFamily

variable [LocallySmall.{0} MarkedDG] [RoofContractibility] {X Y : MarkedDG}

lemma aspheric_strictRoof {a : X ⟶ Y} (h : CoherentEnd a) :
    ∀ᶠ P : SmallModelFamily in modelFilter, Aspheric (P.StrictRoof a) :=
  (StrictRoof.eventually_finiteDiagramConnected a (RoofContractibility.strictRoofs h)).mono
    fun _ => RoofContractibility.finiteDiagramConnected

lemma aspheric_labelledRoof {a : X ⟶ Y} (h : CoherentEnd a) (k : CoherentEnd (𝟙 Y)) :
    ∀ᶠ P : SmallModelFamily in modelFilter, Aspheric (P.LabelledRoof a) := by
  have second (C : DG.DGCat) : ∀ᶠ P : SmallModelFamily in modelFilter, ∀ j : Y ⟶ C.marked,
      DKEquivalence j → Aspheric (P.StrictRoof j) := by
    refine modelFilter.all fun j => ?_
    by_cases d : DKEquivalence j
    · have ok : CoherentEnd j := by
        rw [← id_comp j]
        exact d.qff.coherentEnd_post.mpr k
      exact (aspheric_strictRoof ok).mono fun _ b _ => b
    exact .of_forall fun _ d' => (d d').elim

  refine ((aspheric_strictRoof h).and (modelFilter.each second)).mono fun P ⟨t, c⟩ => ?_
  refine (HomotopyFinal.aspheric_iff (u := StrictRoof.embed) ?_).mp t
  intro D
  exact (aspheric_iff_of_equivalence (StrictRoof.splitF D).asEquivalence).mpr
    (c D.weakTarget.model (P.mem_range D.weakTarget.slot) D.weakTarget.targetLeg D.weakTarget.dk)

end SmallModelFamily

end

end OAI.CategoryTheory.DG
