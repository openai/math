import OAI.CategoryTheory.DG.DerivedTensor

/-!
We compare derived Kan extensions of diagrams with their restrictions at each parameter.
-/

/-! ## Pasting and Fubini rules for derivator Kan extensions -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Functor Category Limits

set_option backward.isDefEq.respectTransparency false

universe w z

variable {C : Type z} [Category.{w} C] [Relative C]
variable {I J K : Type} [SmallCategory I] [SmallCategory J] [SmallCategory K]

section

variable {L : Type} [SmallCategory L]
variable {X : I ⥤ C} {Y : J ⥤ C} {Z : K ⥤ C} {B : L ⥤ C}

private theorem isLan_comp_spec (u : I ⥤ J) (v : J ⥤ K) (f : DerivedHom X (u ⋙ v ⋙ Z)) :
    IsLan (u ⋙ v) (Y := Z) f ↔ UniversalArrow ((res v).trans (res u)) f := by
  have e : (res (u ⋙ v) (C := C)) = (res v).trans (res u) :=
    HoAction.ext fun _ => res_comp _ _ _
  rw [IsLan, e]

/-- Pasting and cancellation for Kan extension. -/
theorem IsLan.then_iff {u : I ⥤ J} {f : DerivedHom X (u ⋙ Y)}
    (hf : IsLan u f) (v : J ⥤ K) (g : DerivedHom Y (v ⋙ Z)) :
    IsLan (u ⋙ v) (f ≫ res u g) ↔ IsLan v g :=
  (isLan_comp_spec ..).trans (hf.trans_iff (res v) g)

theorem IsLan.trans {u : I ⥤ J} {f : DerivedHom X (u ⋙ Y)} {v : J ⥤ K} {g : DerivedHom Y (v ⋙ Z)}
    (hf : IsLan u f) (hg : IsLan v g) :
    IsLan (u ⋙ v) (f ≫ res u g) :=
  (hf.then_iff v g).mpr hg

theorem leftAt_test_iff (u : I ⥤ J) (f : DerivedHom X (u ⋙ Y)) (j : J)
    (r : K ⥤ CostructuredArrow u j)
    (hr : PreservesHocolim r (CostructuredArrow.proj u j ⋙ X)) :
    IsHocolim (leftAt u f j) ↔
      IsHocolim (res (r ⋙ CostructuredArrow.proj u j) f ≫ ho (whiskerLeft r (leftLeg u j Y))) := by
  erw [← hr.cocone_iff, leftAt, HoAction.comp, res_ho, res_comp]

theorem hoEval_leftAt (u : I ⥤ J) (f : DerivedHom X (u ⋙ Y)) (j : J)
    (a : CostructuredArrow u j) :
    hoEval a (leftAt u f j) = hoEval a.left f ≫ ho (Y.map a.hom) := by
  erw [leftAt, HoAction.comp, hoEval_res, hoEval_ho]; rfl

theorem hoEval_leftAt_self (u : I ⥤ J) (f : DerivedHom X (u ⋙ Y)) (i : I) :
    hoEval (CostructuredArrow.mk (𝟙 _)) (leftAt u f (u.obj i)) = hoEval i f := by
  erw [hoEval_leftAt]
  have h : Y.map ((𝟙 (u.obj i))) = _ := Y.map_id _
  erw [h, ho_id, comp_id]
  rfl

private theorem terminalOfFullyFaithful (u : I ⥤ J) [u.Full] [u.Faithful] (i : I) :
    Nonempty (IsTerminal (CostructuredArrow.mk (𝟙 (u.obj i)))) := by
  refine ⟨IsTerminal.ofUniqueHom
    (fun a => CostructuredArrow.homMk (u.preimage a.hom)
      (by erw [u.map_preimage, comp_id]))
    (fun a f => CostructuredArrow.hom_ext _ _ (u.map_injective ?_))⟩
  change _ = u.map (u.preimage a.hom)
  erw [u.map_preimage]
  exact (comp_id _).symm.trans (CostructuredArrow.w f)

theorem leftAt_ff_iff (u : I ⥤ J) [u.Full] [u.Faithful]
    (f : DerivedHom X (u ⋙ Y)) (i : I) :
    IsHocolim (leftAt u f (u.obj i)) ↔ IsIso (hoEval i f) := by
  obtain ⟨t⟩ := terminalOfFullyFaithful u i
  rw [isHocolim_tip_iff t, hoEval_leftAt_self]

theorem IsLan.iso_ff [PointwiseConservative C] [ExtendsLeft C]
    {u : I ⥤ J} [u.Full] [u.Faithful] {f : DerivedHom X (u ⋙ Y)}
    (hf : IsLan u f) : IsIso f :=
  PointwiseConservative.pointwise _ fun i => (leftAt_ff_iff u f i).mp (hf.pointwise _)

/-- Beck–Chevalley on a square. -/
theorem IsLan.square_iff [ExtendsLeft C] [PointwiseConservative C]
    {q : J ⥤ L} {g : DerivedHom Y (q ⋙ B)} (hg : IsLan q g)
    (u : I ⥤ J) (v : K ⥤ L) (p : I ⥤ K)
    (α : u ⋙ q ⟶ p ⋙ v) :
    IsLan p (Y := v ⋙ B)
      (res u g ≫ ho (whiskerRight α B)) ↔
      ∀ k, PreservesHocolim (CostructuredArrow.map₂ α (𝟙 (v.obj k)))
        (CostructuredArrow.proj q (v.obj k) ⋙ Y) := by
  rw [isLan_iff]; apply forall_congr'
  intro k
  let r := CostructuredArrow.map₂ α (𝟙 (v.obj k))
  have e : leftAt p (Y := v ⋙ B)
      (res u g ≫ ho (whiskerRight α B)) k =
      res r (leftAt q g (v.obj k)) := by
    let π := CostructuredArrow.proj p k
    have h : res π (res u g) = res r (res (CostructuredArrow.proj q (v.obj k)) g) := by
      erw [← res_comp, ← res_comp]
      rfl
    erw [leftAt, leftAt, HoAction.comp, h, HoAction.comp, res_ho, res_ho, assoc,
      ← ho_comp]
    congr 2
    ext a
    change B.map _ ≫ B.map (v.map a.hom) =
      B.map (α.app a.left ≫ v.map a.hom ≫ 𝟙 _)
    erw [← B.map_comp, comp_id]
    rfl
  rw [e, PreservesHocolim, HocolimEquiv.test _ _ (hg.pointwise _), HocolimEquiv.pull, id_comp]

end

variable {L : Type} [SmallCategory L]
variable {X : I ⥤ C} {Y : J ⥤ C} {Z : K ⥤ C} {B : L ⥤ C}

theorem hoEval_rightAt (u : I ⥤ J) (f : DerivedHom (u ⋙ Y) X) (j : J)
    (a : StructuredArrow j u) :
    hoEval a (rightAt u f j) = ho (Y.map a.hom) ≫ hoEval a.right f := by
  erw [rightAt, HoAction.comp, hoEval_res, hoEval_ho]; rfl

theorem hoEval_rightAt_self (u : I ⥤ J) (f : DerivedHom (u ⋙ Y) X) (i : I) :
    hoEval (StructuredArrow.mk (𝟙 _)) (rightAt u f (u.obj i)) = hoEval i f := by
  erw [hoEval_rightAt]
  have h : Y.map ((𝟙 (u.obj i))) = _ := Y.map_id _
  erw [h, ho_id, id_comp]
  rfl

private theorem initialOfFullyFaithful (u : I ⥤ J) [u.Full] [u.Faithful] (i : I) :
    Nonempty (IsInitial (StructuredArrow.mk (𝟙 (u.obj i)))) := by
  refine ⟨IsInitial.ofUniqueHom
    (fun a => StructuredArrow.homMk (u.preimage a.hom)
      (by erw [u.map_preimage, id_comp]))
    (fun a f => StructuredArrow.hom_ext _ _ (u.map_injective ?_))⟩
  change _ = u.map (u.preimage a.hom)
  erw [u.map_preimage]
  exact (id_comp _).symm.trans (StructuredArrow.w f)

theorem rightAt_ff_iff (u : I ⥤ J) [u.Full] [u.Faithful]
    (f : DerivedHom (u ⋙ Y) X) (i : I) :
    IsHolim (rightAt u f (u.obj i)) ↔ IsIso (hoEval i f) := by
  obtain ⟨t⟩ := initialOfFullyFaithful u i
  rw [isHolim_root_iff t, hoEval_rightAt_self]

theorem IsRan.iso_ff [PointwiseConservative C] [ExtendsRight C]
    {u : I ⥤ J} [u.Full] [u.Faithful] {f : DerivedHom (u ⋙ Y) X}
    (hf : IsRan u f) : IsIso f :=
  PointwiseConservative.pointwise _ fun i => (rightAt_ff_iff u f i).mp (hf.pointwise _)

theorem rightAt_trans (u : I ⥤ J) (v : J ⥤ K) (f : DerivedHom (u ⋙ Y) X)
    (g : DerivedHom (v ⋙ Z) Y) (k : K) :
    rightAt (u ⋙ v) (res u g ≫ f) k =
      res (StructuredArrow.pre k u v) (rightAt v g k) ≫
          res (StructuredArrow.proj k (u ⋙ v)) f := by
  have h : res (StructuredArrow.proj k (u ⋙ v)) (res u g) =
      res (StructuredArrow.pre k u v) (res (StructuredArrow.proj k v) g) := by
    erw [← res_comp, ← res_comp]; rfl
  erw [rightAt, rightAt, HoAction.comp, h, HoAction.comp, assoc, res_ho]
  rfl

/-- Extend along $v$ and compose with a map over $u$. -/
theorem IsRan.before_iff [ExtendsRight C] [PointwiseConservative C]
    {v : J ⥤ K} {g : DerivedHom (v ⋙ Z) Y}
    (hg : IsRan v g) (u : I ⥤ J) (f : DerivedHom (u ⋙ Y) X) :
    IsRan (u ⋙ v) (res u g ≫ f) ↔
      ∀ k, HolimEquiv (StructuredArrow.pre k u v)
        (Y := StructuredArrow.proj k v ⋙ Y)
        (res (StructuredArrow.proj k (u ⋙ v)) f) := by
  rw [isRan_iff]; apply forall_congr'
  intro k
  rw [rightAt_trans, HolimEquiv.test _ _ (hg.pointwise k)]
  rfl

theorem HolimEquiv.over [ExtendsRight C] [PointwiseConservative C]
    (u : I ⥤ J) (f : DerivedHom (u ⋙ Y) X) (v : J ⥤ K)
    (h : ∀ k, HolimEquiv (StructuredArrow.pre k u v)
        (Y := StructuredArrow.proj k v ⋙ Y)
        (res (StructuredArrow.proj k (u ⋙ v)) f)) :
    HolimEquiv u f := by
  obtain ⟨Z, g, hg⟩ := ran_exists v Y
  exact (hg.hocolimEquiv.before_iff u f).mp ((hg.before_iff u f).mpr h).hocolimEquiv

theorem PreservesHolim.over [ExtendsRight C] [PointwiseConservative C]
    (u : I ⥤ J) (Y : J ⥤ C) (v : J ⥤ K)
    (h : ∀ k, PreservesHolim (StructuredArrow.pre k u v)
      (StructuredArrow.proj k v ⋙ Y)) : PreservesHolim u Y := by
  unfold PreservesHolim
  exact HolimEquiv.over u _ v fun k => (h k).hocolimEquiv _

theorem res_rightAt (u : I ⥤ J) (f : DerivedHom (u ⋙ Y) X) {j j' : J}
    (b : j' ⟶ j) :
    res (StructuredArrow.map b) (rightAt u f j') =
      hoConst _ (ho (Y.map b)) ≫ rightAt u f j := by
  erw [rightAt, rightAt, HoAction.comp, ← res_comp, res_ho, hoConst_ho,
    ← assoc, ← ho_comp]
  congr 2
  ext a
  exact Y.map_comp _ _

theorem IsRan.map_iso_iff [ExtendsRight C]
    {u : I ⥤ J} {f : DerivedHom (u ⋙ Y) X} (hf : IsRan u f)
    {j j' : J} (b : j' ⟶ j) :
    IsIso (ho (Y.map b)) ↔
      PreservesHolim (StructuredArrow.map b) (StructuredArrow.proj j' u ⋙ X) := by
  rw [PreservesHolim, HolimEquiv.test _ _ (hf.pointwise j'), HolimEquiv.pull, comp_id, res_rightAt]
  exact ((hf.pointwise j).pre_iff _).symm

end

end OAI.CategoryTheory.DG

/-!
## Shifting a derivator by parameters

If $C$ is a left derivator, so is $C^K$ for any small $K$, and Kan extensions are computed
pointwise (in $K$).
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Functor Category Limits

set_option backward.isDefEq.respectTransparency false

universe w z

variable {C : Type z} [Category.{w} C] [Relative C]
variable {I J K : Type} [SmallCategory I] [SmallCategory J] [SmallCategory K]

namespace Homotopical

theorem equivalence {D : Type*} [Category* D] [Relative D]
    (e : C ≌ D) (d : Homotopical e.functor) (g : Homotopical e.inverse) :
    d.lift.IsEquivalence :=
  Functor.IsEquivalence.mk' g.lift
    (NatIso.ofComponents (fun x => (localizationFunctor C).mapIso (e.unitIso.app x.obj)) (by
      intro _ _ f
      refine Ho.naturality (𝟭 _) (d.lift ⋙ g.lift) (fun x => ho (e.unit.app x)) ?_ f
      intro _ _ a
      rw [Functor.comp_map, Functor.id_map, lift_map, lift_map, map_ho, map_ho,
        ← ho_comp, ← ho_comp]
      exact congrArg ho (e.unit.naturality a)))
    (NatIso.ofComponents (fun x => (localizationFunctor D).mapIso (e.counitIso.app x.obj)) (by
      intro _ _ f
      refine Ho.naturality (g.lift ⋙ d.lift) (𝟭 _) (fun x => ho (e.counit.app x)) ?_ f
      intro _ _ a
      rw [Functor.comp_map, Functor.id_map, lift_map, lift_map, map_ho, map_ho,
        ← ho_comp, ← ho_comp]
      exact congrArg ho (e.counit.naturality a)))

end Homotopical

theorem homotopical_eval (k : K) : Homotopical ((evaluation K C).obj k) :=
  fun _ _ _ w => w k

theorem homotopical_uncurry : Homotopical (uncurry : (I ⥤ K ⥤ C) ⥤ _) :=
  fun _ _ _ w p => w p.1 p.2

theorem homotopical_curry : Homotopical (curry : (I × K ⥤ C) ⥤ _) :=
  fun _ _ _ w i k => w (i, k)

def hoUncurry : HoAction (fun X : I ⥤ K ⥤ C => uncurry.obj X) :=
  homotopical_uncurry.hoAction

variable {X : I ⥤ K ⥤ C} {Y : J ⥤ K ⥤ C} {Z : I ⥤ K ⥤ C}

theorem join_ho (f : X ⟶ Z) : hoUncurry (ho f) = ho (uncurry.map f) :=
  homotopical_uncurry.map_ho f

local instance : (hoUncurry (I := I) (K := K) (C := C)).functor.IsEquivalence :=
  Homotopical.equivalence currying homotopical_uncurry homotopical_curry

theorem join_bijective : Function.Bijective (fun f : DerivedHom X Z => hoUncurry f) :=
  ⟨hoUncurry.functor.map_injective, hoUncurry.functor.map_surjective⟩

theorem join_res (u : J ⥤ I) (f : DerivedHom X Z) :
    res (u.prod (𝟭 K)) (hoUncurry f) = hoUncurry (res u f) :=
  HoAction.same (hoUncurry.trans (res (u.prod (𝟭 K)))) ((res u).trans hoUncurry) (by
    intro _ _ a
    rw [HoAction.trans_apply, HoAction.trans_apply, join_ho, res_ho, res_ho, join_ho]; rfl) f

theorem hoEval_join (f : DerivedHom X Z) (i : I) (k : K) :
    hoEval (i, k) (hoUncurry f) = hoEval k (hoEval i f) :=
  HoAction.same (hoUncurry.trans (hoEval (i, k))) ((hoEval i).trans (hoEval k)) (by
    intro _ _ a
    rw [HoAction.trans_apply, HoAction.trans_apply, join_ho, hoEval_ho, hoEval_ho, hoEval_ho]; rfl) f

def rowsIso (k : K) (X : I ⥤ K ⥤ C) :
    Prod.sectL I k ⋙ uncurry.obj X ≅ X ⋙ (evaluation K C).obj k :=
  NatIso.ofComponents (fun i => Iso.refl _) (by
    intro i j f
    change ((X.map f).app k ≫ (X.obj j).map (𝟙 k)) ≫ 𝟙 _ = 𝟙 _ ≫ (X.map f).app k
    rw [(X.obj j).map_id, comp_id, comp_id, id_comp])

theorem rows_join (f : DerivedHom X Z) (k : K) :
    res (Prod.sectL I k) (hoUncurry f) ≫ ho (rowsIso k Z).hom =
      ho (rowsIso k X).hom ≫ (homotopical_eval k).post f :=
  HoAction.natural (hoUncurry.trans (res _)) (homotopical_eval k).post
    (fun X => ho (rowsIso k X).hom)
    (by
      intro _ _ a
      rw [HoAction.trans_apply, join_ho, res_ho, Homotopical.post_ho, ← ho_comp, ← ho_comp]
      congr 1
      ext
      exact (comp_id _).trans (id_comp _).symm) f

theorem shift_detects [PointwiseConservative C] : PointwiseConservative (K ⥤ C) where
  pointwise f hf := by
    have e : IsIso (hoUncurry f) := PointwiseConservative.pointwise _ (by
      rintro ⟨i, k⟩
      rw [hoEval_join]; infer_instance)
    exact @isIso_of_reflects_iso _ _ _ _ _ _ f hoUncurry.functor e _

theorem IsLan.pre_iso_iff (u : I ⥤ J) {X T : I ⥤ C} {Y : J ⥤ C}
    (a : DerivedHom X T) [IsIso a] (f : DerivedHom T (u ⋙ Y)) :
    IsLan u (a ≫ f) ↔ IsLan u f := by
  simpa only [res_id] using! (isLan_id a).then_iff u f

theorem IsLan.post_iso_iff (u : I ⥤ J) {X : I ⥤ C} {Y Z : J ⥤ C}
    (f : DerivedHom X (u ⋙ Y)) (b : DerivedHom Y Z) [IsIso b] :
    IsLan u (f ≫ res u b) ↔ IsLan u f := by
  refine ⟨fun hf => ?_, fun hf => hf.post b⟩
  have h := hf.post (inv b)
  rwa [assoc, ← HoAction.comp, IsIso.hom_inv_id, HoAction.id, comp_id] at h

theorem of_join_Lan {u : I ⥤ J} {f : DerivedHom X (u ⋙ Y)}
    (hf : IsLan (u.prod (𝟭 K)) (Y := uncurry.obj Y) (hoUncurry f)) :
    IsLan u f where
  exists_desc {Z} g := by
    obtain ⟨b, hb⟩ := hf.exists_desc (z := uncurry.obj Z) (hoUncurry g)
    obtain ⟨a, rfl⟩ := (join_bijective  (X := Y) (Z := Z)).2 b
    refine ⟨a, join_bijective.1 ?_⟩
    beta_reduce
    rw [HoAction.comp, ← join_res]
    exact hb
  ext {Z} {a b} h := by
    apply join_bijective.1
    apply hf.ext (z := uncurry.obj Z)
    erw [join_res, join_res, ← HoAction.comp, ← HoAction.comp]
    rw [h]

theorem join_Lan_exists [ExtendsLeft C]
    (u : I ⥤ J) (X : I ⥤ K ⥤ C) :
    ∃ (Y : J ⥤ K ⥤ C) (f : DerivedHom X (u ⋙ Y)),
      IsLan (u.prod (𝟭 K)) (Y := uncurry.obj Y) (hoUncurry f) := by
  obtain ⟨W, a, ha⟩ := lan_exists (u.prod (𝟭 K)) (uncurry.obj X)
  let Y := curry.obj W
  let b : DerivedHom W (uncurry.obj Y) :=
    ho (currying.counitIso.app W).inv
  have ib : IsIso b := (WeakEq.iso _).isIso
  obtain ⟨f, hf⟩ := (join_bijective (X := X) (Z := u ⋙ Y)).2
    (a ≫ res (u.prod (𝟭 K)) b)
  refine ⟨Y, f, ?_⟩
  beta_reduce at hf
  erw [hf]
  exact ha.post b

theorem IsLan.join [ExtendsLeft C]
    {u : I ⥤ J} {f : DerivedHom X (u ⋙ Y)} (hf : IsLan u f) :
    IsLan (u.prod (𝟭 K)) (Y := uncurry.obj Y) (hoUncurry f) := by
  obtain ⟨W, a, ha⟩ := join_Lan_exists u X
  have ka := of_join_Lan ha
  have := ka.isIso_desc hf
  erw [← ka.fac f, HoAction.comp, ← join_res]
  exact ha.post _

private def toTip {k : K} (hk : IsTerminal k) :
    CategoryTheory.Prod.fst I K ⊣ Prod.sectL I k :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun x y =>
          { toFun := fun f => Prod.mkHom f (hk.from x.2)
            invFun := fun f => f.1
            left_inv := fun _ => rfl
            right_inv := fun f => by
              ext
              · rfl
              · exact hk.hom_ext _ _ }
      homEquiv_naturality_left_symm := by
        intros
        rfl
      homEquiv_naturality_right := by
        intros
        ext
        · rfl
        · exact hk.hom_ext _ _ }

theorem prod_Lan_iff [ExtendsLeft C] [PointwiseConservative C]
    (u : I ⥤ J) {X : I × K ⥤ C} {Y : J × K ⥤ C}
    (f : DerivedHom X (u.prod (𝟭 K) ⋙ Y)) :
    IsLan (u.prod (𝟭 K)) f ↔
      ∀ k, IsLan u (Y := Prod.sectL J k ⋙ Y) (res (Prod.sectL I k) f) := by
  rw [isLan_iff, Prod.forall]
  rw [forall_comm]
  apply forall_congr'; intro k
  rw [isLan_iff]
  apply forall_congr'; intro j
  let r := Prod.sectL (CostructuredArrow u j)
    (CostructuredArrow.mk (𝟙 k)) ⋙ CostructuredArrow.prodInverse u (𝟭 K) j k
  have h := (CostructuredArrow.prodEquivalence u (𝟭 K) j k).toAdjunction
  have a := toTip (I := CostructuredArrow u j)
    (CostructuredArrow.mkIdTerminal (Y := k) (S := 𝟭 K))
  have hr (D : CostructuredArrow (u.prod (𝟭 K)) (j, k) ⥤ C) :
      PreservesHocolim r D :=
    PreservesHocolim.of_adjunction (h.comp a) D
  rw [leftAt_test_iff _ _ _ _ (hr _), leftAt, ← res_comp]
  rfl

theorem param_Lan_iff [ExtendsLeft C] [PointwiseConservative C]
    (u : I ⥤ J) (f : DerivedHom X (u ⋙ Y)) :
    IsLan u f ↔
      ∀ k, IsLan u (Y := Y ⋙ (evaluation K C).obj k) ((homotopical_eval k).post f) := by
  have e : IsLan u f ↔ IsLan (u.prod (𝟭 K)) (Y := uncurry.obj Y) (hoUncurry f) :=
    ⟨IsLan.join, of_join_Lan⟩
  rw [e, prod_Lan_iff]
  apply forall_congr'
  intro k
  let a := ho (rowsIso k X).hom
  let b := ho (rowsIso k Y).hom
  let U := Prod.sectL J k ⋙ uncurry.obj Y
  let V := Y ⋙ (evaluation K C).obj k
  let g := res (Prod.sectL I k) (hoUncurry f)
  let h := (homotopical_eval k).post f
  have sq : g ≫ res u b = a ≫ h := by
    unfold b
    rw [res_ho]
    exact rows_join f k
  have ia : IsIso a := (WeakEq.iso _).isIso
  have ib : IsIso b := (WeakEq.iso _).isIso
  change IsLan u (Y := U) g ↔ IsLan u (Y := V) h
  erw [← IsLan.post_iso_iff u (Y := U) g b,
    sq, IsLan.pre_iso_iff u a (Y := V) h]

private theorem param_cocone_exists [ExtendsLeft C] [PointwiseConservative C]
    (X : I ⥤ K ⥤ C) :
    ∃ (y : K ⥤ C) (p : DerivedHom X ((const I).obj y)),
      IsHocolim p ∧ ∀ k : K, IsHocolim ((homotopical_eval k).mapCocone p) := by
  let j : Discrete Unit := ⟨()⟩
  let t : IsTerminal j := IsTerminal.ofUniqueHom
    (fun _ => Discrete.eqToHom (Subsingleton.elim _ _)) (fun _ _ => Subsingleton.elim _ _)
  let u := (const I).obj j
  obtain ⟨Y, f, h⟩ := join_Lan_exists u X
  have hf := of_join_Lan h
  let q := ho (tipLeg t Y)
  refine ⟨_, HocolimEquiv.pull u f q,
    hf.hocolimEquiv.cocone (isHocolim_tip t Y), fun k => ?_⟩
  rw [Homotopical.mapCocone_pull]
  exact ((param_Lan_iff u f).mp hf k).hocolimEquiv.cocone (by
    unfold q
    erw [isHocolim_tip_iff t, Homotopical.hoEval_mapCocone,
      tipLeg_self, Homotopical.map_id]
    exact inferInstanceAs (IsIso (𝟙 (Ho.of ((Y.obj j).obj k)))))

theorem param_cocone_iff [ExtendsLeft C] [PointwiseConservative C]
    {y : K ⥤ C} (p : DerivedHom X ((const I).obj y)) :
    IsHocolim p ↔ ∀ k : K, IsHocolim ((homotopical_eval k).mapCocone p) := by
  obtain ⟨z, q, h, hk⟩ := param_cocone_exists X
  rw [← h.fac p]
  unfold IsHocolim
  rw [h.post_iff, iso_iff_hoEval]
  apply forall_congr'
  intro k
  rw [Homotopical.mapCocone_natural, (hk k).post_iff]
  rfl

theorem shift_extends_left [ExtendsLeft C] [PointwiseConservative C] :
    ExtendsLeft (K ⥤ C) where
  local_lan u X := by
    obtain ⟨Y, f, h⟩ := join_Lan_exists u X
    have hf := of_join_Lan h
    refine ⟨Y, f, hf, fun j => ?_⟩
    rw [param_cocone_iff]
    intro k
    rw [← Homotopical.post_leftAt]
    exact ((param_Lan_iff _ _).mp hf k).pointwise j
  cone X := by
    obtain ⟨z, q, h, -⟩ := param_cocone_exists X
    exact ⟨z, q, h⟩

theorem param_HocolimEquiv_iff [ExtendsLeft C] [PointwiseConservative C]
    (u : I ⥤ J) (f : DerivedHom X (u ⋙ Y)) :
    HocolimEquiv u f ↔
      ∀ k : K, HocolimEquiv u (Y := Y ⋙ (evaluation K C).obj k)
        ((homotopical_eval k).post f) := by
  obtain ⟨z, q, h, hk⟩ := param_cocone_exists Y
  rw [HocolimEquiv.test _ _ h, param_cocone_iff]
  apply forall_congr'
  intro k
  rw [HocolimEquiv.test _ _ (hk k), Homotopical.mapCocone_pull]

theorem param_PreservesHocolim_iff [ExtendsLeft C] [PointwiseConservative C]
    (u : I ⥤ J) (Y : J ⥤ K ⥤ C) :
    PreservesHocolim u Y ↔ ∀ k : K, PreservesHocolim u (Y ⋙ (evaluation K C).obj k) := by
  rw [PreservesHocolim, param_HocolimEquiv_iff]
  apply forall_congr'
  intro k
  rw [HoAction.id]
  rfl

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Functor Category Limits

set_option backward.isDefEq.respectTransparency false

universe w z

variable {C : Type z} [Category.{w} C] [Relative C]
variable {I J K : Type} [SmallCategory I] [SmallCategory J] [SmallCategory K]

namespace Homotopical

variable {D : Type*} [Category* D] [Relative D] {T : C ⥤ D} {d : Homotopical T}

/-- Link two diagrams through T up to derived iso. -/
structure Link (_d : Homotopical T) (X : I ⥤ C) (X' : I ⥤ D) where
  edge : DerivedHom (X ⋙ T) X'
  iso : IsIso edge

attribute [instance] Link.iso

namespace Link

variable {X Y Z : I ⥤ C} {X' Y' Z' : I ⥤ D}
  {a : d.Link X X'} {b : d.Link Y Y'} {c : d.Link Z Z'}

def pre (a : d.Link X X') (u : J ⥤ I) : d.Link (u ⋙ X) (u ⋙ X') :=
  ⟨res u a.edge, inferInstanceAs (IsIso (res u a.edge))⟩

@[ext]
theorem ext {e : d.Link X X'} (h : a.edge = e.edge) : a = e := by
  cases a; cases e; congr

theorem pre_pre (a : d.Link X X') (u : J ⥤ I) (v : K ⥤ J) :
    (a.pre u).pre v = a.pre (v ⋙ u) :=
  ext (res_comp v u a.edge).symm

def Cross (a : d.Link X X') (b : d.Link Y Y') (f : DerivedHom X Y) (f' : DerivedHom X' Y') : Prop :=
  d.post f ≫ b.edge = a.edge ≫ f'

theorem whisker (a : d.Link X X') {u v : J ⥤ I} (α : u ⟶ v) :
    (a.pre u).Cross (a.pre v)
      (ho (whiskerRight α X)) (ho (whiskerRight α X')) := by
  rw [Cross, post_ho]
  exact (res_natural α a.edge).symm

variable {f : DerivedHom X Y} {f' : DerivedHom X' Y'}

namespace Cross

@[reassoc]
theorem eqn (h : a.Cross b f f') : d.post f ≫ b.edge = a.edge ≫ f' := h

end Cross

end Link

variable {u : I ⥤ J} {X : I ⥤ C} {Y : J ⥤ C} {X' : I ⥤ D} {Y' : J ⥤ D}
  {a : d.Link X X'} {b : d.Link Y Y'} {f : DerivedHom X (u ⋙ Y)} {f' : DerivedHom X' (u ⋙ Y')}

theorem Link.Cross.hocolimEquiv_iff (h : a.Cross (b.pre u) f f') :
    HocolimEquiv u (Y := Y ⋙ T) (d.post f) ↔ HocolimEquiv u f' := by
  erw [← HocolimEquiv.post_iff u _ b.edge, h.eqn, HocolimEquiv.pre_iff]

theorem Link.Cross.hocolimEquiv_post [ExtendsLeft C] (h : a.Cross (b.pre u) f f')
    (k : d.KeepsColimits) (hf : HocolimEquiv u f) : HocolimEquiv u f' :=
  h.hocolimEquiv_iff.mp (k.hocolimEquiv hf)

variable [ExtendsLeft C] [PointwiseConservative D] [ExtendsLeft D]

theorem KeepsColimits.link_lan
    (k : d.KeepsColimits) (a : d.Link X X')
    (hf : IsLan u f) (hf' : IsLan u f') :
    ∃ b : d.Link Y Y', a.Cross (b.pre u) f f' :=
  ⟨⟨(k.lan hf).desc (a.edge ≫ f'),
    (k.lan hf).isIso_desc (hf'.pre a.edge)⟩,
    (k.lan hf).fac _⟩

end Homotopical

open Homotopical

theorem param_iso_iff [PointwiseConservative C] {A B : I ⥤ K ⥤ C} (e : DerivedHom A B) :
    IsIso e ↔ ∀ i, IsIso ((homotopical_eval i).post e) := by
  refine ⟨fun _ _ => inferInstance, fun h => ?_⟩
  have : PointwiseConservative (K ⥤ C) := shift_detects
  refine PointwiseConservative.pointwise e fun x => PointwiseConservative.pointwise _ fun i => ?_
  change IsIso ((homotopical_eval i).map (hoEval x e))
  rw [← hoEval_post]
  have := h i
  infer_instance

end

end OAI.CategoryTheory.DG
