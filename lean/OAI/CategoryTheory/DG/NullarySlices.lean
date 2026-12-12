import OAI.CategoryTheory.DG.DerivedSplitExtension
import OAI.CategoryTheory.DG.NerveCocone
import OAI.CategoryTheory.DG.SplitNormalization
import OAI.CategoryTheory.DG.UniqueNullary

/-!
Asphericity of each component of a nullary slice gives a criterion for computing derived extensions
on active arrows.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor

universe v u

open Limits

/-- A discrete homotopy type. -/
def AsphericComponents (I : Type) [SmallCategory I] : Prop :=
  ∃ (D : Type) (p : I ⥤ Discrete D), HomotopyInitial p

abbrev NullaryOver {J : Type} [SmallCategory J] [HasProjections J] (x : J) :=
  CostructuredArrow (ActiveCat.includeNullary J) (⟨x⟩ : ActiveCat J)

/-- Homotopically discrete blank slices. -/
def AsphericNullary (J : Type) [SmallCategory J] [HasProjections J] : Prop :=
  ∀ x : J, AsphericComponents (NullaryOver x)

variable {I J K : Type} [SmallCategory I] [SmallCategory J] [SmallCategory K]

namespace PreservesCuts

open ActiveCat
variable [HasProjections I] [HasProjections J] [HasProjections K]
  {u : I ⥤ J} {v : J ⥤ K}

def nullary (h : PreservesCuts u) : Nullary I ⥤ Nullary J :=
  (nullaryPair J).lift (includeNullary I ⋙ h.activeCat) (fun b => h.blank _ b.property)

def NullaryInitial (h : PreservesCuts u) : Prop := HomotopyInitial h.nullary

lemma NullaryInitial.comp {h : PreservesCuts u} {k : PreservesCuts v}
    (ch : h.NullaryInitial) (ck : k.NullaryInitial) : (h.comp k).NullaryInitial :=
  HomotopyInitial.comp ch ck

end PreservesCuts

namespace AsphericComponents
variable {D : Type}

private def flip (p : I ⥤ Discrete D) (d : Discrete D) :
    StructuredArrow d p ≌ CostructuredArrow p d where
  functor := {
    obj a := CostructuredArrow.mk (inv a.hom)
    map f := CostructuredArrow.homMk f.right (Subsingleton.elim ..) }
  inverse := {
    obj a := StructuredArrow.mk (inv a.hom)
    map f := StructuredArrow.homMk f.left (Subsingleton.elim ..) }
  unitIso := NatIso.ofComponents (fun _ => StructuredArrow.isoMk (Iso.refl _) (Subsingleton.elim ..))
    (fun f => by ext; exact (comp_id _).trans (id_comp f.right).symm)
  counitIso := NatIso.ofComponents (fun _ => CostructuredArrow.isoMk (Iso.refl _) (Subsingleton.elim ..))
    (fun f => by ext; exact (comp_id _).trans (id_comp f.left).symm)
  functor_unitIso_comp a := by ext; exact id_comp (𝟙 a.right)

lemma discrete (p : I ⥤ Discrete D) : HomotopyInitial p ↔ HomotopyFinal p :=
  forall_congr' fun d => (aspheric_iff_of_equivalence (flip p d)).symm

/-- Terminal representatives. -/
lemma of_family (t : D → I)
    (h : ∀ i, Unique (Σ d : D, i ⟶ t d)) : AsphericComponents I := by
  let p (i : I) : Discrete D := ⟨(h i).default.1⟩
  let u := Discrete.functor t
  have uniq (i) (d : Discrete D) (f g : i ⟶ u.obj d) : f = g :=
    eq_of_heq (Sigma.mk.inj_iff.mp
      (((h i).uniq ⟨d.as, f⟩).trans ((h i).uniq ⟨d.as, g⟩).symm)).2
  let e (i : I) (d : Discrete D) : (p i ⟶ d) ≃ (i ⟶ u.obj d) := {
    toFun f := (h i).default.2 ≫ u.map f
    invFun g := Discrete.eqToHom
      (congrArg Sigma.fst ((h i).uniq ⟨d.as, g⟩).symm)
    left_inv _ := Subsingleton.elim ..
    right_inv _ := uniq .. }
  exact ⟨D, _, HomotopyInitial.of_adjunction (Adjunction.adjunctionOfEquivLeft e
    (fun _ _ _ _ _ => uniq ..))⟩

lemma of_aspheric (h : Aspheric I) : AsphericComponents I := by
  refine ⟨Unit, _, (discrete _).mpr ((aspheric_iff_terminal
    (terminalIsTerminal (C := Discrete Unit))).mp h)⟩

lemma of_empty (I : Type) [SmallCategory I] [IsEmpty I] : AsphericComponents I :=
  of_family (fun e : Empty => e.elim) (fun i => isEmptyElim i)

lemma of_homotopyInitial (h : AsphericComponents J) {u : I ⥤ J} (hu : HomotopyInitial u) :
    AsphericComponents I := by
  obtain ⟨_, _, hp⟩ := h
  exact ⟨_, _, hu.comp hp⟩

lemma of_equivalence (h : AsphericComponents J) (e : I ≌ J) : AsphericComponents I :=
  h.of_homotopyInitial (HomotopyInitial.left_adjoint e.functor)

end AsphericComponents

namespace NullaryOver

variable [HasProjections J] {x : J}

open ActiveCat SplitExtension.Initial

abbrev mk (b : Nullary J) (p : SplitExtension.Initial.underlying b ⟶ x) : NullaryOver x :=
  CostructuredArrow.mk (Y := b) ⟨p, active p⟩

abbrev src (a : NullaryOver x) : J := SplitExtension.Initial.underlying a.left

abbrev arrow (a : NullaryOver x) : a.src ⟶ x := a.hom.underlying

variable {a b c : NullaryOver x}

abbrev underlying (f : a ⟶ b) : a.src ⟶ b.src := f.left.hom.underlying

lemma ext {f g : a ⟶ b} (e : NullaryOver.underlying f = NullaryOver.underlying g) : f = g := by
  ext; exact ActiveCat.Hom.ext e

@[reassoc]
lemma underlying_arrow (f : a ⟶ b) : NullaryOver.underlying f ≫ b.arrow = a.arrow :=
  congrArg ActiveCat.Hom.underlying (CostructuredArrow.w f)

abbrev link (f : a.src ⟶ b.src) (e : f ≫ b.arrow = a.arrow) : a ⟶ b :=
  CostructuredArrow.homMk (homMk f) (ActiveCat.Hom.ext e)

/-- A blank source through which all blank arrows factor uniquely (as a pair of arrows). -/
lemma asphericComponents (t : Nullary J) (h : ∀ y : Nullary J, Function.Bijective
    (fun p : (SplitExtension.Initial.underlying y ⟶ SplitExtension.Initial.underlying t) × (SplitExtension.Initial.underlying t ⟶ x) => p.1 ≫ p.2)) :
    AsphericComponents (NullaryOver x) := by
  apply AsphericComponents.of_family (mk (x := x) t)
  intro a
  let p := ((h a.left).2 a.arrow).choose
  have hp : p.1 ≫ p.2 = a.arrow := ((h a.left).2 a.arrow).choose_spec
  have uniq :
      ∀ q, (q : SplitExtension.Initial.underlying a.left ⟶ SplitExtension.Initial.underlying t) ≫
        p.2 = a.arrow → q = p.1 :=
    fun q e => congrArg Prod.fst
      ((h a.left).1 (a₁ := (q, p.2)) (a₂ := p) (e.trans hp.symm))
  let g : a ⟶ mk t p.2 := link p.1 hp
  refine ⟨⟨⟨p.2, g⟩⟩, ?_⟩
  rintro ⟨f, k⟩
  have : f = p.2 := congrArg Prod.snd
    ((h a.left).1 (a₁ := (NullaryOver.underlying k, f)) (a₂ := p) ((underlying_arrow k).trans hp.symm))
  subst f
  have e : k = g := ext (uniq (NullaryOver.underlying k) (underlying_arrow k))
  subst k
  rfl

end NullaryOver

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor

universe v u

open Limits

variable {C : Type u} [Category.{v} C] [Relative C] [HasCofFactorization C]
  [HasColimitsOfSize.{0, 0} C]

omit [Relative C] in
lemma cofibrant_discrete_diagram {D : Type} (X : Discrete D ⥤ C) (h : ∀ i, Cofibrant (X.obj i)) :
    Cofibrant X := by
  intro A B p hp
  constructor
  intro _ f _
  have lifts (i : Discrete D) : ∃ l, l ≫ p.app i = f.app i := by
    let sq : CommSq (initial.to _) (initial.to (X.obj i)) (p.app i) (f.app i) :=
      ⟨initial.hom_ext _ _⟩
    have := h i (p.app i) (hp i)
    exact ⟨sq.lift, sq.fac_right⟩
  choose l hl using lifts
  let g : X ⟶ A := {
    app := l
    naturality := by
      intro a b e
      obtain rfl : a = b := by cases a; cases b; cases Discrete.eq_of_hom e; rfl
      rw [show e = 𝟙 a from Subsingleton.elim ..]
      simp }
  exact ⟨⟨⟨g, initial.hom_ext _ _, by ext i; exact hl i⟩⟩⟩

variable [CofCategory C] [Finality C]

lemma AsphericComponents.isCocone {I : Type} [SmallCategory I] (h : AsphericComponents I)
    {x : C} (hx : Cofibrant x)
    {c : Cocone ((const I).obj x)} (hc : IsColimit c) :
    IsHocolim (ho c.ι) := by
  obtain ⟨D, p, hp⟩ := h
  have hf := (discrete _).mp hp
  have := hf.final
  let X := (const (Discrete D)).obj x
  let d := colimit.cocone X
  have hd := (cofibrant_discrete_diagram X (fun _ => hx)).isCocone
    (c := d) (colimit.isColimit X)
  have he : IsColimit (d.whisker p) :=
    (Final.isColimitWhiskerEquiv p d).symm (colimit.isColimit X)
  let e := (he.coconePointUniqueUpToIso hc).hom
  have := ((hf.preservesHocolim X).cocone hd)
  have hi : IsIso (ho e) := (WeakEq.iso _).isIso
  replace := this.post (ho e)
  erw [res_ho, hoConst_ho, ← ho_comp] at this
  rw [show c.ι = whiskerLeft p d.ι ≫ (const I).map e from
    NatTrans.ext (funext fun j => (he.comp_coconePointUniqueUpToIso_hom hc j).symm)]
  exact this

open MonoidalCategory
variable [MonoidalCategory C] [SymmetricCategory C] [CofibrantUnit C]
  {I J : Type} [SmallCategory I] [SmallCategory J] [HasProjections I] [HasProjections J]

lemma AsphericNullary.fillLan (h : AsphericNullary I) {X : SplitDiagram I C} (hx : IsInitial X) :
    IsLan (ActiveCat.includeNullary I) (ho X.fill) := by
  have := SplitDiagram.fillLan hx
  rw [isLan_iff]
  intro i
  rw [leftAt, res_ho, ← ho_comp]
  exact (h i.underlying).isCocone CofibrantUnit.cofibrant
    (isPointwiseLeftKanExtensionOfIsLeftKanExtension X.activeCat X.fill i)

lemma PreservesCuts.NullaryInitial.initialLan {u : I ⥤ J} {s : PreservesCuts u}
    (c : s.NullaryInitial)
    (hi : AsphericNullary I) (hj : AsphericNullary J) : s.InitialLan C := by
  intro X Y hx hy f
  rw [← (hi.fillLan hx).then_iff, PreservesCuts.underlyingMap_ho, res_ho, ← ho_comp,
      SplitDiagram.fill_natural]
  have h := (preservesHolim_all_iff_lan s.nullary).mp (HomotopyInitial.preservesHocolim c) (𝟙_ C)
  have := h.trans (hj.fillLan hy)
  rw [id_comp, res_ho] at this
  exact this

lemma AsphericNullary.initialLan {u : I ⥤ J} {s : PreservesCuts u} (hi : AsphericNullary I)
    (hj : AsphericNullary J)
    (c : s.NullaryInitial) : s.InitialLan C :=
  c.initialLan hi hj

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor Function

open ActiveCat SplitExtension.Initial

variable {I J : Type} [SmallCategory I] [SmallCategory J]
variable {B : I → Type} [∀ i, SmallCategory (B i)] [∀ i, HasProjections (B i)]

namespace NullaryOver

variable [HasProjections J] {x : J} {D : Type}

lemma asphericComponents_family (t : Nullary J) (f : D → (SplitExtension.Initial.underlying t ⟶ x))
    (h : ∀ y : Nullary J, Bijective
      (fun p : (SplitExtension.Initial.underlying y ⟶ SplitExtension.Initial.underlying t) × D => p.1 ≫ f p.2)) :
    AsphericComponents (NullaryOver x) := by
  apply AsphericComponents.of_family (fun d => mk t (f d))
  intro a
  apply Classical.choice
  obtain ⟨⟨p, d⟩, w⟩ := (h a.left).2 a.arrow
  constructor
  refine ⟨⟨⟨d, link p w⟩⟩, ?_⟩
  rintro ⟨d', k⟩
  obtain ⟨e, rfl⟩ := Prod.mk.inj
    ((h a.left).1 (a₁ := (NullaryOver.underlying k, d')) ((underlying_arrow k).trans w.symm))
  exact congrArg _ (ext e)

end NullaryOver

namespace Grothendieck
variable (s : IndexedCat B) [s.StrictTransport] (h : ∀ i, UniqueNullary (B i))

/-- Out projection on blanks. -/
def nullaryOut : Nullary (Grothendieck s) ⥤ I where
  obj x := (underlying x).base
  map f := f.hom.underlying.base

include h

lemma asphericNullary : AsphericNullary (Grothendieck s) := by
  intro x
  obtain ⟨d, hd⟩ := (h x.base).exists_nullary
  exact NullaryOver.asphericComponents_family ⟨⟨(fiberInclusion s _).obj d⟩, hd⟩
    (fun f : d ⟶ x.fiber => (fiberInclusion s _).map f)
    fun y => blank_factor h y.property x hd

lemma nullaryOut_isEquivalence : (nullaryOut s).IsEquivalence := by
  refine ⟨⟨?_⟩, ⟨?_⟩, ⟨?_⟩⟩
  · intro x y _ _ e
    ext
    exact ActiveCat.Hom.ext
      ((blank_base h x.property y.property).1 e)
  · intro x y f
    obtain ⟨g, w⟩ := (blank_base h x.property y.property).2 f
    exact ⟨homMk g, w⟩
  · intro i
    obtain ⟨d, hd⟩ := (h i).exists_nullary
    exact ⟨⟨⟨(fiberInclusion s i).obj d⟩, hd⟩, ⟨Iso.refl _⟩⟩

end Grothendieck

lemma HomotopyInitial.post_equivalence_iff {K : Type} [SmallCategory K] (u : I ⥤ J) (v : J ⥤ K)
    [v.IsEquivalence] :
    HomotopyInitial (u ⋙ v) ↔ HomotopyInitial u :=
  ⟨fun h => (HomotopyInitial.iso_iff (isoWhiskerLeft u v.asEquivalence.unitIso)).mpr
      (h.comp (HomotopyInitial.left_adjoint v.asEquivalence.inverse)),
   fun h => h.comp (HomotopyInitial.left_adjoint v)⟩

lemma Grothendieck.nullaryInitial_iff {D : J → Type} [∀ j, SmallCategory (D j)]
    [∀ j, HasProjections (D j)]
    {s : IndexedCat B} [s.StrictTransport] {t : IndexedCat D} [t.StrictTransport]
    (h : ∀ i, UniqueNullary (B i)) (k : ∀ j, UniqueNullary (D j))
    {u : Grothendieck s ⥤ Grothendieck t} (p : PreservesCuts u)
    (f : I ⥤ J) (w : p.nullary ⋙ nullaryOut t = nullaryOut s ⋙ f) :
    p.NullaryInitial ↔ HomotopyInitial f := by
  have := nullaryOut_isEquivalence s h
  have := nullaryOut_isEquivalence t k
  rw [PreservesCuts.NullaryInitial, ← HomotopyInitial.post_equivalence_iff _ (nullaryOut t), w]
  exact (HomotopyInitial.left_adjoint (nullaryOut s)).then_iff f

namespace UniqueNullary
variable [HasProjections J] (h : UniqueNullary J)

include h

lemma asphericNullary : AsphericNullary J := by
  intro x
  obtain ⟨t, ht⟩ := h.exists_nullary
  apply NullaryOver.asphericComponents ⟨⟨t⟩, ht⟩
  intro y
  let f := h.move y.property ht
  have := h.iso y.property ht f
  constructor
  · rintro ⟨p, g⟩ ⟨q, r⟩ e
    have ep := (h.only y.property ht).elim p f
    have eq := (h.only y.property ht).elim q f
    subst p q
    exact Prod.ext rfl ((cancel_epi f).mp e)
  · exact fun g => ⟨(f, CategoryTheory.inv f ≫ g), IsIso.hom_inv_id_assoc ..⟩

lemma equivalence : ((Functor.const (Nullary J)).obj (Discrete.mk ())).IsEquivalence := by
  refine ⟨⟨?_⟩, ⟨?_⟩, ⟨?_⟩⟩
  · intro x y _ _ _
    ext; exact ActiveCat.Hom.ext ((h.only x.property y.property).elim ..)
  · exact fun {x y} _ => ⟨homMk (h.move x.property y.property), Subsingleton.elim ..⟩
  · obtain ⟨t, ht⟩ := h.exists_nullary
    exact fun _ => ⟨⟨⟨t⟩, ht⟩, ⟨Iso.refl _⟩⟩

open Limits

lemma nullaryInitial_iff [HasProjections I] {u : I ⥤ J} (p : PreservesCuts u) :
    p.NullaryInitial ↔ Aspheric (Nullary I) := by
  have := h.equivalence
  rw [aspheric_iff_terminal (terminalIsTerminal (C := Discrete Unit)),
    ← AsphericComponents.discrete, PreservesCuts.NullaryInitial, ← HomotopyInitial.post_equivalence_iff _
      ((Functor.const _).obj (Discrete.mk ()))]
  rfl

end UniqueNullary

lemma Grothendieck.nullaryInitial_to_uniqueNullary_iff {s : IndexedCat B} [s.StrictTransport]
    (h : ∀ i, UniqueNullary (B i))
    [HasProjections J] (g : UniqueNullary J) {u : Grothendieck s ⥤ J} (p : PreservesCuts u) :
    p.NullaryInitial ↔ Aspheric I := by
  have := nullaryOut_isEquivalence s h
  exact (g.nullaryInitial_iff p).trans (aspheric_iff_of_equivalence (nullaryOut s).asEquivalence)

variable (C : I → Type) [∀ i, SubstitutionSystem.{0} (C i)] [IndexedSubstitution C]
variable {D : J → Type} [∀ j, SubstitutionSystem.{0} (D j)] [IndexedSubstitution D] {F : I ⥤ J}

lemma TotalContext.asphericNullary : AsphericNullary (TotalContext C) :=
  Grothendieck.asphericNullary _ fun _ => TermContext.uniqueNullary _

variable {C} in
lemma IndexedSubstitution.Map.nullaryInitial_iff (p : IndexedSubstitution.Map C D F) :
    p.strictOnSlots.preservesSlots.toPreservesCuts.NullaryInitial ↔ HomotopyInitial F :=
  Grothendieck.nullaryInitial_iff (fun _ => TermContext.uniqueNullary _)
    (fun _ => TermContext.uniqueNullary _) _ _ rfl

variable [∀ i, InputOrder (C i)] [OrderPreservingFamily C]
variable [∀ j, InputOrder (D j)] [OrderPreservingFamily D]

lemma OrderedTotalContext.asphericNullary : AsphericNullary (OrderedTotalContext C) :=
  Grothendieck.asphericNullary _ fun _ => OrderedContext.uniqueNullary _

variable {C} in
lemma IndexedSubstitution.Map.nullaryInitial_ordered_iff (p : IndexedSubstitution.Map C D F)
    (h : ∀ i, (p.map i).PreservesOrder) :
    (p.orderedStrictOnSlots h).preservesSlots.toPreservesCuts.NullaryInitial ↔ HomotopyInitial F :=
  Grothendieck.nullaryInitial_iff (fun _ => OrderedContext.uniqueNullary _)
    (fun _ => OrderedContext.uniqueNullary _) _ _ rfl

end

end OAI.CategoryTheory.DG
