import OAI.CategoryTheory.DG.BoundaryFillers
import OAI.CategoryTheory.DG.StrictPullbacks

/-!
We study functors whose fibers and categories of lifts have weakly contractible nerves.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Functor Category Limits

set_option backward.isDefEq.respectTransparency false

universe w z

variable {C : Type z} [Category.{w} C] [Relative C]
variable {I J K : Type} [SmallCategory I] [SmallCategory J] [SmallCategory K]

open Fiber

variable {u : I ⥤ J} {X : I ⥤ C} {Y : J ⥤ C}

def fiberLeg (u : I ⥤ J) (j : J) (Y : J ⥤ C) :
    fiberInclusion ⋙ u ⋙ Y ⟶ (const (u.Fiber j)).obj (Y.obj j) :=
  whiskerLeft (fiberTest u j) (leftLeg u j Y)

omit [Relative C] in
instance (u : I ⥤ J) (j : J) (Y : J ⥤ C) : IsIso (fiberLeg u j Y) := by
  have : ∀ x, IsIso ((fiberLeg u j Y).app x) := by
    intro x
    change IsIso (Y.map (eqToHom x.2))
    infer_instance
  exact NatIso.isIso_of_isIso_app _

instance (u : I ⥤ J) (j : J) (Y : J ⥤ C) : IsIso (ho (fiberLeg u j Y)) :=
  (WeakEq.iso _).isIso

/-- Fiber cocone. -/
def fiberAt (u : I ⥤ J) (f : DerivedHom X (u ⋙ Y)) (j : J) :
    DerivedHom (fiberInclusion ⋙ X) ((const (u.Fiber j)).obj (Y.obj j)) :=
  res fiberInclusion f ≫ ho (fiberLeg u j Y)

theorem hoEval_fiberAt (f : DerivedHom X (u ⋙ Y)) {j : J} (x : u.Fiber j) :
    hoEval x (fiberAt u f j) = hoEval x.1 f ≫ ho (Y.map (eqToHom x.2)) := by
  erw [fiberAt, HoAction.comp, hoEval_res, hoEval_ho]
  rfl

theorem hoEval_fiberAt_self (f : DerivedHom X (u ⋙ Y)) (i : I) :
    hoEval (Fiber.mk (a := i) rfl : u.Fiber (u.obj i)) (fiberAt u f (u.obj i)) = hoEval i f := by
  erw [hoEval_fiberAt, eqToHom_refl, Y.map_id, ho_id, comp_id]
  rfl

theorem iso_iff_fiber [PointwiseConservative C] (u : I ⥤ J) (f : DerivedHom X (u ⋙ Y)) :
    IsIso f ↔ ∀ j, IsIso (fiberAt u f j) := by
  constructor
  · intro _ j
    unfold fiberAt
    infer_instance
  · intro h
    apply PointwiseConservative.pointwise
    intro i
    rw [← hoEval_fiberAt_self]
    infer_instance

theorem AsphericLifts.leftAt_iff [Finality C] (h : AsphericLifts u) (f : DerivedHom X (u ⋙ Y))
    (j : J) :
    IsHocolim (leftAt u f j) ↔ IsHocolim (fiberAt u f j) :=
  leftAt_test_iff u f j _ ((h.homotopyFinal j).preservesHocolim _)

theorem AsphericLifts.lan_iff [Finality C] [PointwiseConservative C] [ExtendsLeft C]
    (h : AsphericLifts u)
    (f : DerivedHom X (u ⋙ Y)) :
    IsLan u f ↔ ∀ j, IsHocolim (fiberAt u f j) := by
  rw [isLan_iff]
  exact forall_congr' (h.leftAt_iff f)

theorem IsLan.fiber [Finality C] [ExtendsLeft C] {f : DerivedHom X (u ⋙ Y)}
    (hf : IsLan u f) (h : AsphericLifts u) (j : J) :
    IsHocolim (fiberAt u f j) :=
  (h.leftAt_iff f j).mp (hf.pointwise _)

section

variable {P : Type} [SmallCategory P] {q : P ⥤ I} {r : P ⥤ K} {b : K ⥤ J}

/-- Pull back a map over u to a map over r using the equality of functors. This is just a
transport of `res q f`. -/
def squareMap (w : q ⋙ u = r ⋙ b) (f : DerivedHom X (u ⋙ Y)) :
    DerivedHom (q ⋙ X) (r ⋙ b ⋙ Y) :=
  res q f ≫ ho (whiskerRight (eqToHom w) Y)

theorem fiberAt_squareMap (w : q ⋙ u = r ⋙ b) (f : DerivedHom X (u ⋙ Y)) (k : K) :
    fiberAt r (squareMap w f) k = res (fiberInto w k) (fiberAt u f (b.obj k)) := by
  have e : res (fiberInclusion (p := r) (S := k)) (res q f) =
      res (fiberInto w k) (res fiberInclusion f) := by
    erw [← res_comp, ← res_comp]
    rfl
  erw [fiberAt, fiberAt, squareMap, HoAction.comp, HoAction.comp, e, assoc, res_ho, res_ho,
      ← ho_comp]
  congr 2
  ext x
  change Y.map ((eqToHom w).app _) ≫ Y.map (b.map (eqToHom x.2)) =
    Y.map (eqToHom ((fiberInto w k).obj x).2)
  erw [← Y.map_comp, eqToHom_app, eqToHom_map b, eqToHom_trans]

private theorem same_widen {v v' : P ⥤ J} {Z : P ⥤ C}
    (g : DerivedHom Z (v ⋙ Y)) (w : v = v') :
    SameEdge (g ≫ ho (whiskerRight (eqToHom w) Y)) g := by
  subst v'
  rw [eqToHom_refl, show whiskerRight (𝟙 v) Y = 𝟙 _ by ext; exact Y.map_id _, ho_id, comp_id]
  exact .refl _

theorem squareMap_same (w : q ⋙ u = r ⋙ b) (f : DerivedHom X (u ⋙ Y)) :
    SameEdge (squareMap w f) (res q f) :=
  same_widen (Y := Y) _ w

/-- Beck–Chevalley under more general fiberwise finality. -/
theorem AsphericLifts.square_iff [Finality C] [PointwiseConservative C] [ExtendsLeft C]
    (a : AsphericLifts r) (w : q ⋙ u = r ⋙ b) (s : ∀ k, HomotopyFinal (fiberInto w k))
    (f : DerivedHom X (u ⋙ Y)) :
    IsLan r (squareMap w f) ↔
      ∀ k, IsHocolim (fiberAt u f (b.obj k)) := by
  rw [a.lan_iff]
  refine forall_congr' fun k => ?_
  rw [fiberAt_squareMap]
  exact ((s k).preservesHocolim _).cocone_iff _

theorem AsphericLifts.base_change_iff [Finality C] [PointwiseConservative C] [ExtendsLeft C]
    (a : AsphericLifts u) (h : IsStrictPullback q r u b) (f : DerivedHom X (u ⋙ Y)) :
    IsLan r (squareMap h.w f) ↔
      ∀ k, IsHocolim (fiberAt u f (b.obj k)) :=
  (a.pull h).square_iff h.w (fun k => by
    have := h.fiber_equiv k
    exact .right_adjoint _) f

theorem IsLan.base_change [Finality C] [PointwiseConservative C] [ExtendsLeft C]
    {f : DerivedHom X (u ⋙ Y)} (hf : IsLan u f) (a : AsphericLifts u)
    (h : IsStrictPullback q r u b) : IsLan r (squareMap h.w f) :=
  (a.base_change_iff h f).mpr fun _ => hf.fiber a _

/-- If Beck–Chevalley holds (even after passing to colimits), then giving on top is equivalent
to giving on the bottom. -/
theorem HocolimEquiv.square_preservesHocolim_iff {f : DerivedHom X (u ⋙ Y)} (hf : HocolimEquiv u f)
    (w : q ⋙ u = r ⋙ b) (hs : HocolimEquiv r (squareMap w f)) :
    PreservesHocolim q X ↔ PreservesHocolim b Y := by
  unfold PreservesHocolim
  rw [← hf.before_iff, ← hs.then_iff, id_comp, HoAction.id, comp_id]
  exact (HocolimEquiv.mate_iff (Y := Y) (eqToHom w) _).symm

theorem AsphericLifts.final_pull (a : AsphericLifts u) (h : IsStrictPullback q r u b)
    (c : HomotopyFinal b) : HomotopyFinal q := by
  rw [homotopyFinal_iff]
  intro X
  obtain ⟨Y, f, hf⟩ := lan_exists u X
  exact (hf.hocolimEquiv.square_preservesHocolim_iff h.w (hf.base_change a h).hocolimEquiv).mpr
    (c.preservesHocolim Y)

end

theorem AsphericLifts.comp {v : J ⥤ K} (a : AsphericLifts u) (b : AsphericLifts v) :
    AsphericLifts (u ⋙ v) := by
  intro i k f
  have d := a.pull (.costructured u v k)
  exact d.final_pull (.fiberTest_square u v k) (b.homotopyFinal k) (CostructuredArrow.mk f)

theorem AsphericLifts.covers_iff (h : AsphericLifts u) :
    AsphericCover u ↔ HomotopyInitial u :=
  ⟨fun a j => (h.homotopyFinal j).aspheric_iff.mp (a.aspheric j),
    fun b => ⟨h, fun j => (h.homotopyFinal j).aspheric_iff.mpr (b j)⟩⟩

theorem AsphericCover.homotopyInitial (a : AsphericCover u) : HomotopyInitial u :=
  a.asphericLifts.covers_iff.mp a

theorem AsphericCover.comp {v : J ⥤ K} (a : AsphericCover u) (b : AsphericCover v) :
    AsphericCover (u ⋙ v) :=
  (a.asphericLifts.comp b.asphericLifts).covers_iff.mpr (a.homotopyInitial.comp b.homotopyInitial)

theorem AsphericCover.surj (h : AsphericCover u) : Function.Surjective u.obj :=
  fun j => by
    obtain ⟨x⟩ := (h.aspheric j).nonempty
    exact ⟨x.1, x.2⟩

section
variable [Finality C]

theorem Aspheric.cocone (h : Aspheric I) {x : C}
    (p : DerivedHom X ((const I).obj x)) [IsIso p] :
    IsHocolim p := by
  simpa only [comp_id] using (h.isCocone x).pre p

theorem Aspheric.cocone_iff [FlatSections C] (h : Aspheric I) {x : C}
    (hX : Inverts ⊤ X) (p : DerivedHom X ((const I).obj x)) :
    IsHocolim p ↔ IsIso p := by
  refine ⟨fun hp => ?_, fun _ => h.cocone p⟩
  obtain ⟨y, q, hq⟩ := FlatSections.constant h X hX
  have := (h.cocone q).isIso_desc hp
  rw [← (h.cocone q).fac p]
  infer_instance

variable [ExtendsLeft C] [PointwiseConservative C]

theorem AsphericCover.lan (h : AsphericCover u) (f : DerivedHom X (u ⋙ Y)) [hi : IsIso f] :
    IsLan u f :=
  (h.asphericLifts.lan_iff f).mpr fun j => by
    have := (iso_iff_fiber u f).mp hi j
    exact (h.aspheric j).cocone _

theorem AsphericCover.ff (h : AsphericCover u) (Y Z : J ⥤ C) :
    Function.Bijective (fun f : DerivedHom Y Z => res u f) := by
  have m := h.lan (Y := Y) (𝟙 _)
  exact ⟨fun _ _ e => m.ext (by rw [id_comp, id_comp]; exact e),
    fun g => by
      obtain ⟨f, t⟩ := m.exists_desc g
      exact ⟨f, (id_comp _).symm.trans t⟩⟩

end

/-- Vertical arrows. -/
def verticals (u : I ⥤ J) : MorphismProperty I :=
  fun _ _ f => ∃ h, u.map f = eqToHom h

theorem verticals_iff (u : I ⥤ J) {i i'} (f : i ⟶ i') :
    verticals u f ↔ ∃ j, SameEdge (u.map f) (𝟙 j) := by
  constructor
  · rintro ⟨h, t⟩
    exact ⟨_, ⟨h, rfl, by rw [t, eqToHom_refl]⟩⟩
  · rintro ⟨j, e⟩
    exact ⟨e.src.trans e.dst.symm, by
      rw [← cancel_mono (eqToHom e.dst), e.w, comp_id, eqToHom_trans]⟩

theorem fiber_vertical {j : J} {x y : u.Fiber j} (f : x ⟶ y) :
    verticals u (fiberInclusion.map f) :=
  (verticals_iff ..).mpr ⟨_, fiber_edge f⟩

theorem inverts_verticals (u : I ⥤ J) (Y : J ⥤ C) :
    Inverts (verticals u) (u ⋙ Y) := by
  rintro _ _ f ⟨h, t⟩
  change WeakEq (Y.map (u.map f))
  rw [t]
  exact WeakEq.iso _

section

variable [ExtendsLeft C] [PointwiseConservative C] [Finality C] [FlatSections C]

theorem AsphericCover.lan_iff (h : AsphericCover u) (hX : Inverts (verticals u) X)
    (f : DerivedHom X (u ⋙ Y)) :
    IsLan u f ↔ IsIso f := by
  rw [h.asphericLifts.lan_iff, iso_iff_fiber u f]
  exact forall_congr' fun j => (h.aspheric j).cocone_iff
    (fun _ _ g _ => hX _ (fiber_vertical g)) _

theorem AsphericCover.descend (h : AsphericCover u) (hX : Inverts (verticals u) X) :
    ∃ (Y : J ⥤ C) (f : DerivedHom X (u ⋙ Y)), IsIso f := by
  obtain ⟨Y, f, hf⟩ := lan_exists u X
  exact ⟨Y, f, (h.lan_iff hX f).mp hf⟩

end

theorem AsphericLifts.of_cocartesian
    (h : ∀ (i : I) {j : J} (f : u.obj i ⟶ j),
      ∃ (k : I) (a : i ⟶ k), SameEdge (u.map a) f ∧
        ∀ {k' : I} (b : i ⟶ k'), SameEdge (u.map b) f →
          ∃! d, a ≫ d = b ∧ SameEdge (u.map d) (𝟙 j)) :
    AsphericLifts u := by
  intro i j f
  obtain ⟨k, a, e, l⟩ := h i f
  choose d hd un using fun x : LiftCat u i f => l x.arrow x.edge
  apply Aspheric.isInitial (i := LiftCat.mk a e)
  exact IsInitial.ofUniqueHom (fun x => LiftCat.homMk (d x) (hd x).2 (hd x).1)
    (fun x g => LiftCat.hom_ext (un x _ ⟨LiftCat.w g, LiftCat.leg_edge g⟩))

theorem AsphericCover.of_full_faithful (u : I ⥤ J) [u.Full] [u.Faithful]
    (s : Function.Surjective u.obj) : AsphericCover u := by
  have : u.IsEquivalence := ⟨inferInstance, inferInstance, essSurj_of_surj s⟩
  suffices c : AsphericLifts u from c.covers_iff.mpr (.left_adjoint _)
  apply AsphericLifts.of_cocartesian
  intro i j f
  obtain ⟨k, rfl⟩ := s j
  refine ⟨k, _, .of_eq (u.map_preimage f), ?_⟩
  intro k' b e
  obtain ⟨g, hg⟩ := SameEdge.adapt (𝟙 (u.obj k)) rfl e.dst.symm
  let d := u.preimage g
  have m : SameEdge (u.map d) (𝟙 (u.obj k)) :=
    (SameEdge.of_eq (u.map_preimage g)).trans hg.symm
  refine ⟨d, ⟨u.map_injective ?_, m⟩, fun _ h => u.map_injective (h.2.trans m.symm).eq⟩
  rw [u.map_comp, u.map_preimage]
  have n := (SameEdge.refl f).comp m
  rw [comp_id] at n
  exact (n.trans e.symm).eq

section
/- Product projections via pullback. -/
private def collapse (I : Type) [SmallCategory I] : I ⥤ Discrete Unit :=
  (const I).obj ⟨()⟩

private theorem collapse_asphericLifts (I : Type) [SmallCategory I] :
    AsphericLifts (collapse I) := by
  apply AsphericLifts.of_cocartesian
  intro i j f
  obtain ⟨⟨⟩⟩ := j
  exact ⟨i, 𝟙 i, .of_eq (Subsingleton.elim ..), fun b _ =>
    ⟨b, ⟨id_comp _, .refl _⟩, fun d h => (id_comp d).symm.trans h.1⟩⟩

private theorem collapse_covers (h : Aspheric I) : AsphericCover (collapse I) where
  asphericLifts := collapse_asphericLifts I
  aspheric j := by
    obtain ⟨⟨⟩⟩ := j
    have : (fiberInclusion (p := collapse I) (S := ⟨()⟩)).IsEquivalence :=
      { full := ⟨fun f => ⟨⟨f, .map f⟩, rfl⟩⟩
        essSurj := essSurj_of_surj (fun i => ⟨⟨i, rfl⟩, rfl⟩) }
    exact (aspheric_iff_of_equivalence fiberInclusion.asEquivalence).mpr h

private theorem square_prod (I J : Type) [SmallCategory I] [SmallCategory J] :
    IsStrictPullback (CategoryTheory.Prod.fst I J) (CategoryTheory.Prod.snd I J)
      (collapse I) (collapse J) where
  w := rfl
  surj i j _ := ⟨(i, j), rfl, rfl⟩
  inj := Prod.ext
  full a b _ := ⟨(a, b), rfl, rfl⟩
  faithful := Prod.hom_ext

theorem AsphericLifts.fst (I J : Type) [SmallCategory I] [SmallCategory J] :
    AsphericLifts (CategoryTheory.Prod.fst I J) :=
  (collapse_asphericLifts J).pull (square_prod I J).flip

theorem AsphericCover.fst (I : Type) [SmallCategory I] (h : Aspheric J) :
    AsphericCover (CategoryTheory.Prod.fst I J) :=
  (collapse_covers h).pull (square_prod I J).flip

end

theorem AsphericCover.surj_edge (h : AsphericCover u) {j j' : J} (f : j ⟶ j') :
    ∃ (i i' : I) (g : i ⟶ i'), SameEdge (u.map g) f := by
  obtain ⟨i, rfl⟩ := h.surj j
  obtain ⟨x⟩ := (h.asphericLifts i f).nonempty
  exact ⟨i, x.tgt, x.arrow, x.edge⟩

omit [Relative C] in
theorem SameEdge.prop_iff {x y x' y' : C} {f : x ⟶ y} {g : x' ⟶ y'}
    (h : SameEdge f g) (W : MorphismProperty C) : W f ↔ W g := by
  cases h.src; cases h.dst; cases h.eq; rfl

theorem AsphericCover.inverts_iff (h : AsphericCover u) (W : MorphismProperty J) (Y : J ⥤ C) :
    Inverts (W.inverseImage u) (u ⋙ Y) ↔ Inverts W Y := by
  refine ⟨?_, fun t => t.pre u le_rfl⟩
  intro t _ _ f hf
  obtain ⟨i, i', g, e⟩ := h.surj_edge f
  exact ((e.map Y).prop_iff (equivs C)).mp (t g ((e.prop_iff W).mpr hf))

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Functor Category Limits

set_option backward.isDefEq.respectTransparency false

universe w z

variable {C : Type z} [Category.{w} C] [Relative C]
variable {I J K : Type} [SmallCategory I] [SmallCategory J] [SmallCategory K]

private def fstTest (i : I) : J ⥤ CostructuredArrow (CategoryTheory.Prod.fst I J) i where
  obj j := CostructuredArrow.mk (Y := (i, j)) (𝟙 i)
  map f := CostructuredArrow.homMk ((Prod.sectR i J).map f) (comp_id _)
  map_id _ := CostructuredArrow.hom_ext _ _ rfl
  map_comp _ _ := CostructuredArrow.hom_ext _ _ ((Prod.sectR i J).map_comp ..)

private def fstAdj (i : I) :
    CostructuredArrow.proj _ _ ⋙ CategoryTheory.Prod.snd I J ⊣ fstTest i :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun x _ =>
        { toFun := fun f => CostructuredArrow.homMk (x.hom, f) (comp_id _)
          invFun := fun g => g.left.2
          left_inv := fun _ => rfl
          right_inv := fun g => CostructuredArrow.hom_ext _ _
            (Prod.hom_ext ((CostructuredArrow.w g).symm.trans (comp_id _)) rfl) }
      homEquiv_naturality_left_symm := by intros; rfl
      homEquiv_naturality_right := by
        intros
        exact CostructuredArrow.hom_ext _ _ (Prod.hom_ext (comp_id _).symm rfl) }

theorem lan_fst_iff [ExtendsLeft C] [PointwiseConservative C]
    {X : I × J ⥤ C} {Y : I ⥤ C} (p : DerivedHom X (CategoryTheory.Prod.fst I J ⋙ Y)) :
    IsLan (CategoryTheory.Prod.fst I J) p ↔
      ∀ i, IsHocolim (res (Prod.sectR i J) p ≫ ho (constComp J i Y).hom) := by
  rw [isLan_iff]
  refine forall_congr' fun i => ?_
  rw [leftAt_test_iff _ _ _ _ (PreservesHocolim.of_adjunction (fstAdj i) _)]
  have : whiskerLeft (fstTest i) (leftLeg (CategoryTheory.Prod.fst I J) i Y) =
      (constComp J i Y).hom := by
    ext j
    exact Y.map_id i
  rw [this]
  rfl

theorem IsHocolim.lan_fst [ExtendsLeft C] [PointwiseConservative C]
    {X : J ⥤ C} {x : C} {p : DerivedHom X ((const J).obj x)}
    (h : IsHocolim p) (I : Type) [SmallCategory I] :
    IsLan (CategoryTheory.Prod.fst I J) (Y := (const I).obj x)
      (res (CategoryTheory.Prod.snd I J) p) := by
  rw [lan_fst_iff]
  intro i
  erw [← res_comp]
  change IsHocolim (res (𝟭 _) p ≫ ho (𝟙 _))
  rw [res_id, ho_id, comp_id]
  exact h

private def sndTest (i : I) : J ⥤ CostructuredArrow (CategoryTheory.Prod.snd J I) i where
  obj j := CostructuredArrow.mk (Y := (j, i)) (𝟙 i)
  map f := CostructuredArrow.homMk ((Prod.sectL J i).map f) (comp_id _)
  map_id _ := CostructuredArrow.hom_ext _ _ rfl
  map_comp _ _ := CostructuredArrow.hom_ext _ _ ((Prod.sectL J i).map_comp ..)

private def sndAdj (i : I) :
    CostructuredArrow.proj _ _ ⋙ CategoryTheory.Prod.fst J I ⊣ sndTest i :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun x _ =>
        { toFun := fun f => CostructuredArrow.homMk (f, x.hom) (comp_id _)
          invFun := fun g => g.left.1
          left_inv := fun _ => rfl
          right_inv := fun g => CostructuredArrow.hom_ext _ _
            (Prod.hom_ext rfl ((CostructuredArrow.w g).symm.trans (comp_id _))) }
      homEquiv_naturality_left_symm := by intros; rfl
      homEquiv_naturality_right := by
        intros
        exact CostructuredArrow.hom_ext _ _ (Prod.hom_ext rfl (comp_id _).symm) }

theorem lan_snd_iff [ExtendsLeft C] [PointwiseConservative C]
    {X : J × I ⥤ C} {Y : I ⥤ C} (p : DerivedHom X (CategoryTheory.Prod.snd J I ⋙ Y)) :
    IsLan (CategoryTheory.Prod.snd J I) p ↔
      ∀ i, IsHocolim (res (Prod.sectL J i) p ≫ ho (constComp J i Y).hom) := by
  rw [isLan_iff]
  refine forall_congr' fun i => ?_
  rw [leftAt_test_iff _ _ _ _ (PreservesHocolim.of_adjunction (sndAdj i) _)]
  have : whiskerLeft (sndTest i) (leftLeg (CategoryTheory.Prod.snd J I) i Y) =
      (constComp J i Y).hom := by
    ext j
    exact Y.map_id i
  rw [this]
  rfl

section
omit [Relative C]

variable [HasTerminal C]

def constantTerminal : IsTerminal ((const I).obj (⊤_ C)) :=
  IsTerminal.ofUniqueHom (fun _ =>
    ⟨fun _ => terminal.from _, fun _ _ _ => terminal.hom_ext ..⟩)
    (fun _ _ => NatTrans.ext (funext fun _ => terminal.hom_ext ..))

end

variable {u : I ⥤ J} {X : I ⥤ SmallSSet} {Y : J ⥤ SmallSSet}

namespace ContractibleSections

theorem eq (h : ContractibleSections X) {A : SmallSSet}
    (a b : DerivedHom ((const I).obj A) X) : a = b := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨f, rfl⟩ := hp.exists_lift a
  obtain ⟨g, rfl⟩ := hp.exists_lift b
  rw [(terminalHo terminalIsTerminal).hom_ext f g]

theorem of_eq (p : DerivedHom ((const I).obj (⊤_ SmallSSet)) X)
    (h : ∀ {A}, ∀ a b : DerivedHom ((const I).obj A) X, a = b) :
    ContractibleSections X :=
  ⟨p,
    { exists_lift := fun _ => ⟨ho (terminal.from _), h _ _⟩
      ext := fun _ => (terminalHo terminalIsTerminal).hom_ext .. }⟩

theorem pull (h : ContractibleSections Y) (u : I ⥤ J)
    (k : ∀ A : SmallSSet, ∃ (B : SmallSSet) (a : DerivedHom ((const I).obj A) ((const I).obj B)),
      IsLan u (Y := (const J).obj B) a) :
    ContractibleSections (u ⋙ Y) := by
  refine of_eq (res u h.choose) ?_
  intro A a b
  obtain ⟨B, v, hv⟩ := k A
  obtain ⟨f, rfl⟩ := hv.exists_desc a
  obtain ⟨g, rfl⟩ := hv.exists_desc b
  rw [h.eq f g]

theorem fst (h : ContractibleSections X) (J : Type) [SmallCategory J] :
    ContractibleSections (CategoryTheory.Prod.fst I J ⋙ X) :=
  h.pull _ fun A => by
    obtain ⟨B, a, t⟩ := ExtendsLeft.cone ((const J).obj A)
    exact ⟨B, _, t.lan_fst I⟩

theorem iff {x : SmallSSet} {p : DerivedHom ((const I).obj x) X} (hp : IsHolim p) :
    ContractibleSections X ↔ WeakEq (terminal.from x) := by
  constructor
  · rintro ⟨q, hq⟩
    apply SimplicialHomotopy.sat
    rw [(terminalHo terminalIsTerminal).hom_ext (ho (terminal.from x)) (hq.lift p)]
    exact hq.isIso_lift hp
  · intro h
    exact ⟨_, hp.pre h.isoHo.inv⟩

end ContractibleSections

theorem HolimEquiv.unique_iff {f : DerivedHom (u ⋙ Y) X} (h : HolimEquiv u f) :
    ContractibleSections X ↔ ContractibleSections Y := by
  obtain ⟨x, p, hp⟩ := ExtendsRight.cone Y
  rw [ContractibleSections.iff hp, ContractibleSections.iff (h.cone hp)]

theorem ContractibleSections.iso_iff {Y : I ⥤ SmallSSet} (f : DerivedHom X Y) [IsIso f] :
    ContractibleSections X ↔ ContractibleSections Y :=
  (HolimEquiv.id_of_iso f).unique_iff.symm

theorem PreservesHolim.unique_iff (h : PreservesHolim u Y) :
    ContractibleSections (u ⋙ Y) ↔ ContractibleSections Y :=
  HolimEquiv.unique_iff h

theorem HomotopyInitial.unique_iff (h : HomotopyInitial u) (Y : J ⥤ SmallSSet) :
    ContractibleSections (u ⋙ Y) ↔ ContractibleSections Y :=
  (h.preservesHocolim Y).unique_iff

theorem AsphericCover.unique_iff (h : AsphericCover u) (Y : J ⥤ SmallSSet) :
    ContractibleSections (u ⋙ Y) ↔ ContractibleSections Y :=
  h.homotopyInitial.unique_iff Y

theorem AsphericLifts.covers_iff_lan (h : AsphericLifts u) :
    AsphericCover u ↔ IsLan u (Y := (const J).obj (⊤_ SmallSSet)) (𝟙 _) := by
  rw [h.covers_iff, isLan_iff]
  refine forall_congr' fun j => ?_
  rw [leftAt, HoAction.id, id_comp]
  change Aspheric _ ↔ IsHocolim (ho (𝟙 _))
  rw [ho_id]
  exact SimplicialHomotopy.aspheric_iff_point _

theorem IsLan.covers_iff {p : DerivedHom ((const I).obj (⊤_ SmallSSet)) (u ⋙ Y)}
    (hp : IsLan u p) (h : AsphericLifts u) :
    AsphericCover u ↔ ∀ j, WeakEq (terminal.from (Y.obj j)) := by
  let f : Y ⟶ (const J).obj (⊤_ SmallSSet) := constantTerminal.from _
  have e : p ≫ res u (ho f) = 𝟙 _ :=
    (terminalHo (constantTerminal (I := I))).hom_ext ..
  erw [h.covers_iff_lan, ← e, IsLan, hp.post_iff]
  exact show IsIso (ho f) ↔ WeakEq f from ⟨CofCategory.sat _, WeakEq.isIso⟩

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Functor Category Limits

set_option backward.isDefEq.respectTransparency false

universe w z

variable {C : Type z} [Category.{w} C] [Relative C]
variable {I J K : Type} [SmallCategory I] [SmallCategory J] [SmallCategory K]

omit [Relative C]

private def connected_cocone [IsConnected I] {X : I ⥤ C} (c : Cocone X)
    (t : ∀ i, IsIso (c.ι.app i)) : IsColimit c :=
  have : IsIso c.ι := NatIso.isIso_of_isIso_app _
  (IsColimit.equivOfNatIsoOfIso (asIso c.ι).symm (constCocone I c.pt) c
    (Cocone.ext (Iso.refl _) (fun i => by
      change (c.ι.app i ≫ 𝟙 _) ≫ 𝟙 _ = c.ι.app i
      simp))) (isColimitConstCocone I c.pt)

namespace Aspheric

/-- The groupoid completion of an aspheric category is chaotic. -/
theorem unique_path (h : Aspheric I) (x y : FreeGroupoid I) :
    Nonempty (Unique (x ⟶ y)) := by
  let : Groupoid (Discrete Unit) := Groupoid.ofIsGroupoid
  let F : I ⥤ Discrete Unit := (const I).obj ⟨()⟩
  let G := FreeGroupoid.lift F
  have e : G.IsEquivalence :=
    AlgebraicTopology.SimplicialSet.GroupoidCompletion.isEquivalence_lift F (h.nerveMap_weakEq (.terminal _) F)
  have g : G.obj x ⟶ G.obj y :=
    eqToHom (Subsingleton.elim ..)
  exact ⟨⟨⟨G.preimage g⟩, fun _ => G.map_injective (Subsingleton.elim ..)⟩⟩

/-- In any ordinary category, diagrams sending all arrows of an aspheric category to isos are
constant up to iso. -/
theorem ordinary_constant (h : Aspheric I) (X : I ⥤ C)
    (hX : ∀ ⦃i j⦄ (f : i ⟶ j), IsIso (X.map f)) :
    ∃ c, Nonempty (X ≅ (const I).obj c) := by
  let Q := FreeGroupoid.of I
  have hx : MorphismProperty.IsInvertedBy ⊤ X := fun _ _ f _ => hX f
  let T := Localization.lift X hx Q
  obtain ⟨i⟩ := h.nonempty
  let v := Q.obj i
  let : ∀ x y : FreeGroupoid I, Unique (x ⟶ y) :=
    fun _ _ => (h.unique_path _ _).some
  let e : Q ⟶ (const I).obj v :=
    ⟨fun _ => default, fun _ _ _ => Subsingleton.elim ..⟩
  have : IsIso e := NatIso.isIso_of_isIso_app _
  exact ⟨T.obj v, ⟨(Localization.fac X hx Q).symm ≪≫
    isoWhiskerRight (asIso e) T ≪≫ constComp _ _ T⟩⟩

theorem ordinary_colimit (h : Aspheric I) (X : I ⥤ C)
    (hX : ∀ ⦃i j⦄ (f : i ⟶ j), IsIso (X.map f)) :
    HasColimit X ∧ ∀ (c : Cocone X), IsColimit c → ∀ i, IsIso (c.ι.app i) := by
  obtain ⟨x, ⟨e⟩⟩ := h.ordinary_constant X hX
  have := h.connected
  let d : Cocone X := ⟨x, e.hom⟩
  let hd : IsColimit d := connected_cocone d (fun i => show IsIso (e.hom.app i) from inferInstance)
  refine ⟨⟨d, hd⟩, fun c hc i => ?_⟩
  rw [← hd.comp_coconePointUniqueUpToIso_hom hc i]
  have : IsIso (d.ι.app i) := show IsIso (e.hom.app i) from inferInstance
  infer_instance

end Aspheric

namespace AsphericCover

open Fiber LeftExtension

variable {u : I ⥤ J} (h : AsphericCover u)
include h

def pointwise_iso {X : I ⥤ C} {Y : J ⥤ C}
    (a : X ⟶ u ⋙ Y) [IsIso a] :
    (LeftExtension.mk Y a).IsPointwiseLeftKanExtension := fun j => by
  have := (h.asphericLifts.homotopyFinal j).final
  refine Final.isColimitWhiskerEquiv (fiberTest u j)
    ((LeftExtension.mk Y a).coconeAt j) ?_
  have := (h.aspheric j).connected
  apply connected_cocone
  intro x
  change IsIso (a.app x.1 ≫ Y.map (eqToHom x.2))
  infer_instance

/-- Full faithfulness on ordinary functor categories. -/
theorem ordinary_ff (Y Z : J ⥤ C) :
    Function.Bijective (fun a : Y ⟶ Z => whiskerLeft u a) := by
  constructor
  · intro a b e
    ext j
    obtain ⟨i, rfl⟩ := h.surj j
    exact NatTrans.congr_app e i
  · intro t
    let f := (pointwise_iso h (Y := Y) (𝟙 (u ⋙ Y))).homFrom
      (LeftExtension.mk Z t)
    exact ⟨f.right, (id_comp _).symm.trans (StructuredArrow.w f)⟩

/-- Essential image on ordinary functor categories. -/
theorem ordinary_descend (X : I ⥤ C) (hX : (verticals u).IsInvertedBy X) :
    ∃ Y : J ⥤ C, Nonempty (X ≅ u ⋙ Y) := by
  have finals (j) := (h.asphericLifts.homotopyFinal j).final
  have fiber (j) := (h.aspheric j).ordinary_colimit (fiberInclusion ⋙ X)
    (fun _ _ g => hX _ (fiber_vertical g))
  have : u.HasPointwiseLeftKanExtension X := fun j =>
    (Final.hasColimit_comp_iff (fiberTest u j)).mp (fiber j).1
  let Y := u.pointwiseLeftKanExtension X
  let a := u.pointwiseLeftKanExtensionUnit X
  have ha (i : I) : IsIso (a.app i) := by
    let j := u.obj i
    let c := (LeftExtension.mk Y a).coconeAt j
    let hc : IsColimit c := u.pointwiseLeftKanExtensionIsPointwiseLeftKanExtension X j
    have t := (fiber j).2 _ ((Final.isColimitWhiskerEquiv (fiberTest u j) c).symm hc)
      (⟨i, rfl⟩ : u.Fiber j)
    change IsIso (a.app i ≫ Y.map (eqToHom rfl)) at t
    erw [eqToHom_refl, Y.map_id, comp_id] at t
    exact t
  have : IsIso a := NatIso.isIso_of_isIso_app _
  exact ⟨Y, ⟨asIso a⟩⟩

def fullyFaithful (C : Type z) [Category.{w} C] :
    ((whiskeringLeft I J C).obj u).FullyFaithful :=
  let F := (whiskeringLeft I J C).obj u
  have : F.Faithful := ⟨fun {Y Z} => (h.ordinary_ff Y Z).1⟩
  have : F.Full := ⟨fun {Y Z} => (h.ordinary_ff Y Z).2⟩
  FullyFaithful.ofFullyFaithful F

theorem isLocalization : u.IsLocalization (verticals u) := by
  let W := verticals u
  let Q := W.Q
  have hu : W.IsInvertedBy u := by
    rintro _ _ f ⟨e, t⟩
    rw [t]
    infer_instance
  let F := Localization.lift u hu Q
  let e : Q ⋙ F ≅ u := Localization.fac u hu Q
  obtain ⟨G, ⟨d⟩⟩ := h.ordinary_descend Q (Localization.inverts Q W)
  let η : 𝟭 W.Localization ≅ F ⋙ G :=
    Localization.liftNatIso Q W (Q ⋙ 𝟭 _) (Q ⋙ F ⋙ G) _ _
      (d ≪≫ isoWhiskerRight e.symm G)
  let ε : G ⋙ F ≅ 𝟭 J :=
    (h.fullyFaithful J).preimageIso (isoWhiskerRight d.symm F ≪≫ e)
  exact IsLocalization.of_equivalence_target Q W u
    (CategoryTheory.Equivalence.mk F G η ε) e

end AsphericCover

end

end OAI.CategoryTheory.DG
