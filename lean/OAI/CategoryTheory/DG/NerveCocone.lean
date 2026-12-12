import OAI.CategoryTheory.DG.SimplicialHomotopy.Diagonal

/-!
The nerve of a category is a homotopy colimit of nerves of over categories. We apply the
construction to comma categories and categories of elements.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Functor Category Limits

set_option backward.isDefEq.respectTransparency false

universe w z

variable {C : Type z} [Category.{w} C] [Relative C]
variable {I J K : Type} [SmallCategory I] [SmallCategory J] [SmallCategory K]

namespace SimplicialHomotopy

def strings (J : Type) [SmallCategory J] : J ⥤ SmallSSet where
  obj j := nerve (Over j)
  map f := nerveMap (Over.map f)
  map_id _ := by rw [Over.mapId_eq]; rfl
  map_comp _ _ := by rw [Over.mapComp_eq]; rfl

def stringsTotal (J : Type) [SmallCategory J] :
    strings J ⟶ (const J).obj (nerve J) where
  app j := nerveMap (Over.forget j)
  naturality _ _ _ := rfl

private theorem over_ext {j : J} {u v : I ⥤ Over j}
    (h : u ⋙ Over.forget j = v ⋙ Over.forget j)
    (hh : ∀ i, u.obj i = v.obj i) : u = v := by
  refine CategoryTheory.Functor.ext hh ?_
  intro _ _ f
  apply Over.OverMorphism.ext
  simp only [Over.comp_left, Over.eqToHom_left]
  exact CategoryTheory.Functor.congr_hom h f

def stringsMap (u : I ⥤ J) : strings I ⟶ u ⋙ strings J where
  app _ := nerveMap (Over.post u)
  naturality i i' f := congrArg nerveMap (show
      Over.map f ⋙ Over.post u = Over.post u ⋙ Over.map (u.map f) from by
    refine over_ext rfl fun a => congrArg Over.mk (u.map_comp a.hom f))

variable {n : ℕ}

private def based (s : ComposableArrows J n) : ComposableArrows (Over (s.obj (Fin.last _))) n where
  obj k := Over.mk (s.map (homOfLE k.le_last))
  map {_ i} f := Over.homMk (s.map f) (s.map_comp f (homOfLE i.le_last)).symm
  map_id _ := Over.OverMorphism.ext (s.map_id _)
  map_comp _ _ := Over.OverMorphism.ext (s.map_comp ..)

private theorem based_eq {j : J} (x : ComposableArrows (Over j) n) :
    based (x ⋙ Over.forget j) ⋙ Over.map (x.obj (Fin.last _)).hom = x :=
  over_ext rfl fun i =>
    congrArg Over.mk (Over.w (x.map (homOfLE i.le_last)))

local notation "Bop" => SimplexCategoryᵒᵖ
private abbrev constantSSet : Type ⥤ SmallSSet := const Bop

private def level (J : Type) [SmallCategory J] (n : ℕ) : J ⥤ SmallSSet where
  obj j := constantSSet.obj (ComposableArrows (Over j) n)
  map f := constantSSet.map ((strings J).map f |>.app (Opposite.op (SimplexCategory.mk n)))
  map_id _ := by rw [CategoryTheory.Functor.map_id]; rfl
  map_comp _ _ := by rw [map_comp]; rfl

private def levelCocone (J : Type) [SmallCategory J] (n : ℕ) : Cocone (level J n) where
  pt := constantSSet.obj (ComposableArrows J n)
  ι := ⟨fun j => constantSSet.map ((stringsTotal J).app j |>.app (Opposite.op (SimplexCategory.mk n))), fun _ _ _ => rfl⟩

private def levelColimit (J : Type) [SmallCategory J] (n : ℕ) :
    IsColimit (levelCocone J n) where
  desc c := {
    app := fun m => ↾fun (s : ComposableArrows J n) =>
      (c.ι.app (s.obj (Fin.last _))).app m (based s)
    naturality := fun _ _ f => by
      ext (s : ComposableArrows J n)
      exact (c.ι.app _).naturality_apply f (based s) }
  fac c j := by
    ext m (x : ComposableArrows (Over j) n)
    let z := based (x ⋙ Over.forget j)
    let f := (x.obj (Fin.last _)).hom
    have a := ConcreteCategory.congr_hom (congr_app (c.w f) m) z
    have d := congrArg ((c.ι.app j).app m) (based_eq x)
    exact a.symm.trans d
  uniq c _ h := by
    ext m (s : ComposableArrows J n)
    exact ConcreteCategory.congr_hom (congr_app (h _) m) (based s)

private theorem level_cofibrant (J : Type) [SmallCategory J] (n : ℕ) :
    Cofibrant (level J n) := by
  intro X Y p hp
  constructor
  intro _ b _
  choose t ht using fun j => tf_section (p := p.app j) ((trivialFib_iff_app p).mp hp j)
  let atBase {j : J} (x : ComposableArrows (Over j) n) := based (x ⋙ Over.forget j)
  let τ {j : J} (x : ComposableArrows (Over j) n) :=
    b.app _ ≫ t _ ≫ X.map (x.obj (Fin.last _)).hom
  let l : level J n ⟶ X :=
    { app := fun j => {
        app := fun m => ↾fun (x : ComposableArrows (Over j) n) =>
          (τ x).app m (atBase x)
        naturality := fun _ _ f => by
          ext (x : ComposableArrows (Over j) n)
          exact (τ x).naturality_apply f (atBase x) }
      naturality := fun j _ f => by
        ext m (x : ComposableArrows (Over j) n)
        have a : τ (x ⋙ Over.map f) = τ x ≫ X.map f := by
          unfold τ; rw [assoc, assoc, ← X.map_comp]; rfl
        exact ConcreteCategory.congr_hom (congr_app a m) (atBase x) }
  refine .mk' ⟨l, initial.hom_ext _ _, ?_⟩
  ext j m (x : ComposableArrows (Over j) n)
  have a : τ x ≫ p.app j = (level J n).map (x.obj (Fin.last _)).hom ≫ b.app j := by
    unfold τ; rw [assoc, assoc, p.naturality, ← assoc (t _), ht, id_comp, b.naturality]
  have a' := ConcreteCategory.congr_hom (congr_app a m) (atBase x)
  have d := congrArg ((b.app j).app m) (based_eq x)
  exact a'.trans d

private def asRows (Pull : J ⥤ SmallSSet) : J ⥤ Bop ⥤ SmallSSet :=
  Pull ⋙ (whiskeringRight Bop (Type) SmallSSet).obj constantSSet

private def rowStrings (J : Type) [SmallCategory J] :
    asRows (strings J) ⟶ (const J).obj (nerve J ⋙ constantSSet) where
  app j := whiskerRight ((stringsTotal J).app j) constantSSet
  naturality _ _ _ := rfl

theorem strings_isHocolim (J : Type) [SmallCategory J] :
    IsHocolim (ho (stringsTotal J)) := by
  refine diagonal_coconeMap_isHocolim (rowStrings J) ?_
  rw [param_cocone_iff]
  intro k
  rw [Homotopical.mapCocone, Homotopical.post_ho, ← ho_comp]
  exact (level_cofibrant J k.unop.len).isCocone (levelColimit J _)

def stringsPoint (J : Type) [SmallCategory J] :
    strings J ⟶ (const J).obj (⊤_ SmallSSet) where
  app _ := terminal.from _
  naturality _ _ _ := terminal.hom_ext ..

theorem stringsPoint_weakEq (J : Type) [SmallCategory J] : WeakEq (stringsPoint J) :=
  fun _ => Aspheric.isTerminal Over.mkIdTerminal

instance (J : Type) [SmallCategory J] : IsIso (ho (stringsPoint J)) :=
  (stringsPoint_weakEq J).isIso

def nerveCocone (J : Type) [SmallCategory J] :
    DerivedHom ((const J).obj (⊤_ SmallSSet)) ((const J).obj (nerve J)) :=
  inv (ho (stringsPoint J)) ≫ ho (stringsTotal J)

theorem isHocolim_nerve (J : Type) [SmallCategory J] :
    IsHocolim (nerveCocone J) :=
  (strings_isHocolim J).pre _

theorem res_nerveCocone (u : I ⥤ J) :
    res u (nerveCocone J) =
      nerveCocone I ≫ hoConst I (ho (nerveMap u)) := by
  have a : stringsPoint I = stringsMap u ≫ whiskerLeft u (stringsPoint J) :=
    NatTrans.ext (funext fun _ => terminal.hom_ext ..)
  have b : stringsTotal I ≫ (const I).map (nerveMap u) =
      stringsMap u ≫ whiskerLeft u (stringsTotal J) := rfl
  erw [← cancel_epi (ho (stringsPoint I)), nerveCocone, nerveCocone, assoc,
    IsIso.hom_inv_id_assoc, hoConst_ho, ← ho_comp, b, ho_comp, a, ho_comp, assoc,
    ← res_ho, ← HoAction.comp, IsIso.hom_inv_id_assoc, res_ho]

theorem aspheric_iff_point (J : Type) [SmallCategory J] :
    Aspheric J ↔ IsHocolim (𝟙 (Ho.of ((const J).obj (⊤_ SmallSSet)))) := by
  have a : nerveCocone J ≫ hoConst J (ho (terminal.from (nerve J))) = 𝟙 _ := by
    rw [nerveCocone, hoConst_ho, assoc, ← ho_comp]
    have b : stringsTotal J ≫ (const J).map (terminal.from (nerve J)) = stringsPoint J :=
      NatTrans.ext (funext fun _ => terminal.hom_ext ..)
    rw [b, IsIso.inv_hom_id]
  rw [← a, IsHocolim, (isHocolim_nerve J).post_iff]
  exact ⟨WeakEq.isIso, sat _⟩

open MonoidalCategory CartesianMonoidalCategory

instance : RelativeTensor SmallSSet where
  tensor := weakEq_tensor

theorem tensorLeft_preservesCof (X : SmallSSet) : PreservesCof (tensorLeft X) := by
  intro _ _ f hf
  have := (cof_iff _).mp hf
  refine (cof_iff _).mpr ?_
  change Mono (X ◁ f)
  constructor
  intro _ g k e
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [← whiskerLeft_fst X f, ← assoc, e, assoc]
  · rw [← cancel_mono f, assoc, assoc, ← whiskerLeft_snd, ← assoc, e, assoc]

instance : ContinuousTensor SmallSSet where
  left X := (homotopical_left X).keeps_of_preserves (tensorLeft_preservesCof X)

end SimplicialHomotopy

open SimplicialHomotopy

theorem preservesHocolim_point_iff (u : I ⥤ J) :
    PreservesHocolim u ((const J).obj (⊤_ SmallSSet)) ↔ WeakEq (nerveMap u) := by
  rw [PreservesHocolim, HocolimEquiv.test _ _ (isHocolim_nerve J), HocolimEquiv.pull, id_comp,
    res_nerveCocone, IsHocolim, (isHocolim_nerve I).post_iff]
  exact ⟨sat _, WeakEq.isIso⟩

open MonoidalCategory CartesianMonoidalCategory in
theorem preservesHocolim_const_SS {u : I ⥤ J} (h : WeakEq (nerveMap u)) (Y : SmallSSet) :
    PreservesHocolim u ((const J).obj Y) := by
  have g :=
    Homotopical.KeepsColimits.preservesHocolim (ContinuousTensor.left Y)
      ((preservesHocolim_point_iff u).mpr h)
  let a : (const J).obj (⊤_ SmallSSet) ⋙ tensorLeft Y ⟶ (const J).obj Y :=
    (constComp _ _ _).hom ≫ (const J).map (fst Y (⊤_ SmallSSet))
  have ha : WeakEq a :=
    WeakEq.comp (WeakEq.iso _) (fun _ => weakEq_fst Y
      (by rw [terminal.hom_ext (terminal.from (⊤_ SmallSSet)) (𝟙 _)]; exact WeakEq.id _))
  have := ha.isIso
  exact (PreservesHocolim.iso_iff u (ho a)).mp g

instance : Finality SmallSSet := by
  apply finality_of_hoConst
  intro I _ h X
  let t := terminalIsTerminal (C := Discrete Unit)
  have g :=
    preservesHocolim_const_SS (h.nerveMap_weakEq (.isTerminal t)
        ((const I).obj (⊤_ (Discrete Unit)))) X
  have := g.cocone ((isHocolim_tip_iff t (𝟙 _)).mpr (by rw [HoAction.id]; infer_instance))
  rwa [HoAction.id] at this

theorem homotopyFinal_iff (u : I ⥤ J) :
    HomotopyFinal u ↔ ∀ Y : J ⥤ SmallSSet, PreservesHocolim u Y := by
  refine ⟨HomotopyFinal.preservesHocolim, fun h j => ?_⟩
  rw [aspheric_iff_point, ← hoConst_bijective_iff_cocone]
  intro y
  exact (hoConst_bijective_iff_cone _).mpr ((preservesHocolim_all_iff_cone u).mp h y j) _

theorem homotopyInitial_iff (u : I ⥤ J) :
    HomotopyInitial u ↔ ∀ Y : J ⥤ SmallSSet, PreservesHolim u Y := by
  refine ⟨HomotopyInitial.preservesHocolim, fun h j => ?_⟩
  exact (aspheric_iff_point _).mpr ((preservesHolim_all_iff_cocone u).mp h _ j)

theorem HomotopyFinal.nerve_weakEq {u : I ⥤ J} (h : HomotopyFinal u) : WeakEq (nerveMap u) :=
  (preservesHocolim_point_iff _).mp (h.preservesHocolim _)

theorem HomotopyInitial.nerve_weakEq {u : I ⥤ J} (h : HomotopyInitial u) : WeakEq (nerveMap u) :=
  (preservesHocolim_point_iff _).mp (IsLan.hocolimEquiv ((preservesHolim_all_iff_lan u).mp
        (h.preservesHocolim) _))

theorem HomotopyFinal.aspheric_iff {u : I ⥤ J} (h : HomotopyFinal u) : Aspheric I ↔ Aspheric J :=
  DG.aspheric_iff h.nerve_weakEq

theorem HomotopyInitial.aspheric_iff {u : I ⥤ J} (h : HomotopyInitial u) :
    Aspheric I ↔ Aspheric J :=
  DG.aspheric_iff h.nerve_weakEq

theorem HomotopyInitial.then_iff {u : I ⥤ J} (h : HomotopyInitial u) (v : J ⥤ K) :
    HomotopyInitial (u ⋙ v) ↔ HomotopyInitial v := by
  rw [homotopyInitial_iff, homotopyInitial_iff]
  exact forall_congr' fun Y => PreservesHolim.then_iff (h.preservesHocolim _)

theorem HomotopyInitial.comp {u : I ⥤ J} {v : J ⥤ K} (h : HomotopyInitial u)
    (k : HomotopyInitial v) :
    HomotopyInitial (u ⋙ v) :=
  (h.then_iff _).mpr k

theorem HomotopyInitial.iso_iff {u v : I ⥤ J} (e : u ≅ v) :
    HomotopyInitial u ↔ HomotopyInitial v := by
  rw [homotopyInitial_iff, homotopyInitial_iff]
  refine forall_congr' fun Y => ?_
  have := (WeakEq.iso (whiskerRight e.hom Y)).isIso
  exact PreservesHolim.mate_iff e.hom Y

open MonoidalCategory CartesianMonoidalCategory

def nerveProd (I J : Type) [SmallCategory I] [SmallCategory J] :
    nerve (I × J) ≅ nerve I ⊗ nerve J where
  hom := lift (nerveMap (CategoryTheory.Prod.fst _ _)) (nerveMap (CategoryTheory.Prod.snd _ _))
  inv := ⟨fun _ => ↾fun x => CategoryTheory.Functor.prod' x.1 x.2, fun _ _ _ => rfl⟩
  hom_inv_id := rfl
  inv_hom_id := rfl

theorem Aspheric.prod (h : Aspheric I) (k : Aspheric J) : Aspheric (I × J) := by
  refine (aspheric_iff (u := CategoryTheory.Prod.fst _ _) ?_).mpr h
  exact (WeakEq.iso (nerveProd I J).hom).comp (weakEq_fst _ k)

variable {L : Type} [SmallCategory L]

theorem HomotopyInitial.prod {u : I ⥤ J} {v : K ⥤ L} (h : HomotopyInitial u)
    (k : HomotopyInitial v) :
    HomotopyInitial (u.prod v) :=
  fun _ => (aspheric_iff_of_equivalence
    (CostructuredArrow.prodEquivalence _ _ _ _)).mpr ((h _).prod (k _))

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Functor Category Limits

set_option backward.isDefEq.respectTransparency false

universe w z

variable {C : Type z} [Category.{w} C] [Relative C]
variable {I J K : Type} [SmallCategory I] [SmallCategory J] [SmallCategory K]

/-- Discrete Yoneda. -/
def discreteYoneda (I : Type) [SmallCategory I] : I ⥤ Iᵒᵖ ⥤ SmallSSet :=
  yoneda ⋙ (whiskeringRight _ (Type) SmallSSet).obj (const _)

class HasPresheafModels (C : Type z) [Category.{w} C] [Relative C] : Prop where
  factor {I : Type} [SmallCategory I] (X : I ⥤ C) :
    ∃ (T : (Iᵒᵖ ⥤ SmallSSet) ⥤ C) (d : Homotopical T) (e : DerivedHom X (discreteYoneda I ⋙ T)),
      d.KeepsColimits ∧ IsIso e

namespace SimplicialHomotopy

/-- Local systems in `SmallSSet` depend only on the classifying space. -/
class LocalSystems : Prop where
  ff {I J : Type} [SmallCategory I] [SmallCategory J]
    {u : I ⥤ J} (h : WeakEq (nerveMap u))
    {X Y : J ⥤ SmallSSet} (hX : Inverts ⊤ X) (hY : Inverts ⊤ Y) :
    Function.Bijective (fun f : DerivedHom X Y => res u f)
  ess_surj {I J : Type} [SmallCategory I] [SmallCategory J]
    {u : I ⥤ J} (h : WeakEq (nerveMap u))
    {X : I ⥤ SmallSSet} (hX : Inverts ⊤ X) :
    ∃ (Y : J ⥤ SmallSSet) (e : DerivedHom X (u ⋙ Y)), Inverts ⊤ Y ∧ IsIso e

/-- Existence of a reflection to diagrams inverting W. -/
class HasInverters : Prop where
  reflect {I : Type} [SmallCategory I] (W : MorphismProperty I) (X : I ⥤ SmallSSet) :
    ∃ (Y : I ⥤ SmallSSet) (p : DerivedHom X Y),
      Inverts W Y ∧ ∀ Z, Inverts W Z →
        Function.Bijective (fun f : DerivedHom Y Z => p ≫ f)

class CoverConnectednessLaw : Prop where
  connected {I J K : Type} [SmallCategory I] [SmallCategory J] [SmallCategory K]
    {u : I ⥤ J} (h : AsphericLifts u) {b : K ⥤ J}
    {Y : J ⥤ SmallSSet} {p : DerivedHom ((const I).obj (⊤_ SmallSSet)) (u ⋙ Y)}
    (hp : IsLan u p) (k : ContractibleSections (b ⋙ Y)) :
    IsConnected (CoverPullback u b)

end SimplicialHomotopy

theorem inverts_const (W : MorphismProperty I) (x : C) :
    Inverts W ((const I).obj x) :=
  fun _ _ _ _ => WeakEq.id _

namespace SimplicialHomotopy

theorem LocalSystems.preservesHocolim [LocalSystems] {u : I ⥤ J} (h : WeakEq (nerveMap u))
    {X : J ⥤ SmallSSet} (hX : Inverts ⊤ X) : PreservesHocolim u X :=
  (PreservesHocolim.iff_bijective _ _).mpr (fun _ => ff h hX (inverts_const _ _))

theorem LocalSystems.preservesHolim [LocalSystems] {u : I ⥤ J} (h : WeakEq (nerveMap u))
    {X : J ⥤ SmallSSet} (hX : Inverts ⊤ X) : PreservesHolim u X :=
  (PreservesHolim.iff_bijective _ _).mpr (fun _ => ff h (inverts_const _ _) hX)

instance [LocalSystems] : FlatSections SmallSSet where
  constant {I} _ h X hX := by
    let i := ⊤_ (Discrete Unit)
    let u := (const I).obj i
    obtain ⟨Y, e, _, he⟩ := LocalSystems.ess_surj
      (h.nerveMap_weakEq (.terminal _) u) hX
    let ν := (constComp I i Y).hom
    have := (WeakEq.iso ν).isIso
    exact ⟨_, e ≫ ho ν, by infer_instance⟩

end SimplicialHomotopy

end

end OAI.CategoryTheory.DG

/-! ## Computing derived colimits of discrete diagrams -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Functor Category Limits

set_option backward.isDefEq.respectTransparency false

variable {I J K : Type} [SmallCategory I] [SmallCategory J] [SmallCategory K]

namespace SimplicialHomotopy

open CostructuredArrow (proj post)

/-- Equality of functors into a comma category. -/
theorem comma_ext {u : I ⥤ J} {j : J} {r s : K ⥤ CostructuredArrow u j}
    (h : r ⋙ proj u j = s ⋙ proj u j)
    (w : ∀ k, r.obj k = s.obj k) : r = s := by
  refine CategoryTheory.Functor.ext w ?_
  intro _ _ f
  apply CostructuredArrow.hom_ext
  simp only [CostructuredArrow.comp_left, CostructuredArrow.eqToHom_left]
  exact CategoryTheory.Functor.congr_hom h f

variable (u : I ⥤ J)

def commaNerve : J ⥤ SmallSSet where
  obj j := nerve (CostructuredArrow u j)
  map f := nerveMap (CostructuredArrow.map f)
  map_id j := congrArg nerveMap <| show CostructuredArrow.map (𝟙 j) = 𝟭 _ from
    comma_ext rfl fun _ => CostructuredArrow.map_id
  map_comp f g := congrArg nerveMap <| show CostructuredArrow.map (f ≫ g) =
      CostructuredArrow.map f ⋙ CostructuredArrow.map g from
    comma_ext rfl fun _ => CostructuredArrow.map_comp

def commaTotal : commaNerve u ⟶ (const J).obj (nerve I) where
  app j := nerveMap (proj u j)
  naturality _ _ _ := rfl

/-- Change of base along another functor. -/
def commaPost (v : J ⥤ K) : commaNerve u ⟶ v ⋙ commaNerve (u ⋙ v) where
  app j := nerveMap (post u v j)
  naturality j j' f := congrArg nerveMap <| show CostructuredArrow.map f ⋙ post u v j' =
      post u v j ⋙ CostructuredArrow.map (v.map f) from
    comma_ext rfl fun a => congrArg CostructuredArrow.mk (v.map_comp a.hom f)

/-- Change of diagram along another functor. -/
def commaPre (v : J ⥤ K) : commaNerve (u ⋙ v) ⟶ commaNerve v where
  app k := nerveMap (CostructuredArrow.pre u v k)
  naturality _ _ _ := rfl

def commaLeg : strings I ⟶ u ⋙ commaNerve u :=
  commaPost (𝟭 I) u

lemma stringsMap_weakEq : WeakEq (stringsMap u) :=
  fun _ => Aspheric.nerveMap_weakEq (.isTerminal Over.mkIdTerminal) (.isTerminal Over.mkIdTerminal)
    _

local instance : IsIso (ho (stringsMap u)) := (stringsMap_weakEq u).isIso

private lemma comma_triangle (j : J) :
    stringsMap (proj u j) ≫ whiskerLeft (proj u j) (commaLeg u) ≫
      leftLeg u j (commaNerve u) = stringsTotal (CostructuredArrow u j) :=
  NatTrans.ext <| funext fun a => congrArg nerveMap <| show
      Over.post (proj u j) ⋙ post (𝟭 I) u a.left ⋙ CostructuredArrow.map a.hom =
      Over.forget a from
    comma_ext rfl fun b => congrArg CostructuredArrow.mk (CostructuredArrow.w b.hom)

lemma isLan_comma : IsLan u (ho (commaLeg u)) := by
  rw [isLan_iff]
  intro j
  have c := (strings_isHocolim (CostructuredArrow u j)).pre (inv (ho (stringsMap (proj u j))))
  erw [← comma_triangle, ho_comp, IsIso.inv_hom_id_assoc, ho_comp, ← res_ho] at c
  exact c

lemma isHocolim_comma : IsHocolim (ho (commaTotal u)) := by
  rw [← (isLan_comma u).hocolimEquiv.cocone_iff, res_ho, ← ho_comp]
  exact strings_isHocolim I

def nerveDiscrete (A : Type) : nerve (Discrete A) ≅ discreteSSet.obj A where
  hom := {
    app := fun n => ↾fun s => (s.obj 0).as
    naturality := fun n m σ => by
      ext s
      exact (Discrete.eq_of_hom (s.map (homOfLE (Fin.zero_le _)))).symm }
  inv := {
    app := fun _ => ↾fun a => (const _).obj ⟨a⟩
    naturality := fun _ _ _ => rfl }
  hom_inv_id := by
    apply NatTrans.ext; funext n; apply ConcreteCategory.ext_apply
    intro s
    have w : ∀ i, s.obj 0 = s.obj i := fun i =>
      Discrete.ext (Discrete.eq_of_hom (s.map (homOfLE (Fin.zero_le i))))
    refine CategoryTheory.Functor.ext w ?_
    intros; exact Subsingleton.elim ..
  inv_hom_id := rfl

open CategoryOfElements (π)

variable (X : I ⥤ Type)

/-- A small model for the simplicial replacement with variable endpoint. -/
abbrev elementStrings : I ⥤ SmallSSet := commaNerve (CategoryTheory.Functor.Elements.π X)

/-- Forget the endpoint map. -/
abbrev elementTotal : elementStrings X ⟶ (const I).obj (nerve X.Elements) :=
  commaTotal (CategoryTheory.Functor.Elements.π X)

private def close (i : I) :
    CostructuredArrow (CategoryTheory.Functor.Elements.π X) i ⥤ Discrete (X.obj i) where
  obj x := ⟨X.map x.hom x.left.2⟩
  map {x y} a := Discrete.eqToHom (by
    change X.map x.hom _ = X.map y.hom _
    rw [← CostructuredArrow.w a, map_comp_apply]
    exact congrArg (X.map y.hom) a.left.map_val)

/-- Inclusion of degenerate strings. -/
def constantElement (i : I) :
    Discrete (X.obj i) ⥤ CostructuredArrow (CategoryTheory.Functor.Elements.π X) i where
  obj a := CostructuredArrow.mk (Y := X.elementsMk i a.as) (𝟙 i)
  map {a _} e := CostructuredArrow.homMk
    ⟨𝟙 i, (X.map_id_apply i a.as).trans (Discrete.eq_of_hom e)⟩ (id_comp _)
  map_id _ := rfl
  map_comp _ _ := CostructuredArrow.hom_ext _ _ (CategoryTheory.Functor.Elements.Hom.ext (id_comp (𝟙 i)).symm)

private lemma close_weakEq (i : I) : WeakEq (nerveMap (close X i)) := by
  refine weakEq_nerveMap_zigzag _ (constantElement X i) ?_ ?_
  · symm
    refine .of_hom {
      app := fun x => CostructuredArrow.homMk ⟨x.hom, rfl⟩ (comp_id _)
      naturality := fun x _ a => CostructuredArrow.hom_ext _ _ (CategoryTheory.Functor.Elements.Hom.ext
        ((CostructuredArrow.w a).trans (comp_id x.hom).symm))
    }
  · refine .of_hom (Discrete.natTrans (fun a => Discrete.eqToHom ?_))
    change X.map (𝟙 i) a.as = a.as
    exact X.map_id_apply i a.as

def elementAugmentation : elementStrings X ⟶ X ⋙ discreteSSet where
  app i := nerveMap (close X i) ≫ (nerveDiscrete _).hom
  naturality i j f := by
    ext n s
    exact X.map_comp_apply (s.obj 0).hom f _

lemma elementAugmentation_weakEq : WeakEq (elementAugmentation X) :=
  fun _ => (close_weakEq X _).comp (WeakEq.iso _)

local instance : IsIso (ho (elementAugmentation X)) := (elementAugmentation_weakEq X).isIso

/-- Derived colimit cocone onto nerve of elements. -/
def elementCocone : DerivedHom (X ⋙ discreteSSet) ((const I).obj (nerve X.Elements)) :=
  inv (ho (elementAugmentation X)) ≫ ho (elementTotal X)

lemma isHocolim_element : IsHocolim (elementCocone X) :=
  (isHocolim_comma (CategoryTheory.Functor.Elements.π X)).pre _

def elementSection (i : I) : discreteSSet.obj (X.obj i) ⟶ (elementStrings X).obj i :=
  (nerveDiscrete _).inv ≫ nerveMap (constantElement X i)

def genericElement :
    (const X.Elements).obj (⊤_ SmallSSet) ⟶ CategoryTheory.Functor.Elements.π X ⋙ X ⋙
      discreteSSet where
  app x := ⟨fun _ => ↾fun _ => x.2, fun _ _ _ => rfl⟩
  naturality _ _ f := by
    ext n _
    exact f.map_val.symm

private lemma generic_comma :
    ho (stringsPoint X.Elements) ≫ ho (genericElement X) =
      ho (commaLeg (CategoryTheory.Functor.Elements.π X)) ≫
        res (CategoryTheory.Functor.Elements.π X) (ho (elementAugmentation X)) := by
  rw [res_ho, ← ho_comp, ← ho_comp]
  congr 1
  ext x n s
  exact (s.obj 0).hom.map_val.symm

lemma isLan_generic : IsLan (CategoryTheory.Functor.Elements.π X) (ho (genericElement X)) := by
  have h :=
    ((isLan_comma (CategoryTheory.Functor.Elements.π X)).post (ho (elementAugmentation X))).pre
      (inv (ho (stringsPoint X.Elements)))
  erw [← generic_comma, IsIso.inv_hom_id_assoc] at h
  exact h

variable {X} {Y : J ⥤ Type} (f : X ⟶ u ⋙ Y)

def elementStringsMap : elementStrings X ⟶ u ⋙ elementStrings Y :=
  commaPost (CategoryTheory.Functor.Elements.π X) u ≫ whiskerLeft u (commaPre (mapElements u f)
      (CategoryTheory.Functor.Elements.π Y))

lemma elementAugmentation_natural :
    elementAugmentation X ≫ whiskerRight f discreteSSet =
      elementStringsMap u f ≫ whiskerLeft u (elementAugmentation Y) := by
  ext i n s
  exact f.naturality_apply (s.obj 0).hom _

lemma elementTotal_natural :
    elementTotal X ≫ (const I).map (nerveMap (mapElements u f)) =
      elementStringsMap u f ≫ whiskerLeft u (elementTotal Y) := rfl

lemma elementCocone_natural :
    ho (whiskerRight f discreteSSet) ≫ res u (elementCocone Y) =
      elementCocone X ≫ hoConst I (ho (nerveMap (mapElements u f))) := by
  erw [← cancel_epi (ho (elementAugmentation X)), ← assoc, ← assoc, elementCocone, elementCocone,
    IsIso.hom_inv_id_assoc, hoConst_ho, ← ho_comp, elementAugmentation_natural,
    ← ho_comp, elementTotal_natural, ho_comp, assoc, ← res_ho, ← HoAction.comp,
    IsIso.hom_inv_id_assoc, res_ho, ← ho_comp]

variable {Z : K ⥤ Type} (v : J ⥤ K) (g : Y ⟶ v ⋙ Z)

/-- Special case for fixed base. -/
def elementStringsFunctor (I : Type) [SmallCategory I] :
    (I ⥤ Type) ⥤ (I ⥤ SmallSSet) where
  obj := elementStrings
  map {_ Y} f := elementStringsMap (Y := Y) (𝟭 I) f
  map_id _ := rfl
  map_comp _ _ := rfl

end SimplicialHomotopy

open SimplicialHomotopy

variable {X : I ⥤ Type} {Y : J ⥤ Type}

lemma hocolimEquivD_iff (u : I ⥤ J) (f : X ⟶ u ⋙ Y) :
    DiscreteHocolimEquiv u f ↔ WeakEq (nerveMap (mapElements u f)) := by
  rw [DiscreteHocolimEquiv, HocolimEquiv.test _ _ (isHocolim_element Y), HocolimEquiv.pull,
    elementCocone_natural, IsHocolim, (isHocolim_element X).post_iff]
  exact ⟨sat _, WeakEq.isIso⟩

lemma DiscreteHocolimEquiv.of_homotopyFinal {u : I ⥤ J} {f : X ⟶ u ⋙ Y}
    (h : HomotopyFinal (mapElements u f)) :
    DiscreteHocolimEquiv u f :=
  (hocolimEquivD_iff u f).mpr h.nerve_weakEq

variable {X' : I ⥤ Type}

lemma resolves_iff (f : X ⟶ X') :
    Resolves f ↔ WeakEq (nerveMap f.mapElements) :=
  hocolimEquivD_iff (Y := X') (𝟭 I) f

end

end OAI.CategoryTheory.DG
