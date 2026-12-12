import OAI.CategoryTheory.DG.DGCat.OppositeEquivalences
import OAI.CategoryTheory.DG.DGGrothendieck.Coinduction
import OAI.CategoryTheory.DG.LaxCocones
import OAI.CategoryTheory.DG.LocalizationModels
import OAI.CategoryTheory.DG.PreserveHomotopyColimits
import OAI.CategoryTheory.DG.TensorLocalization

/-!
We compare Morita homotopy colimits with localization of the DG Grothendieck construction at
transition arrows.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory OAI.Algebra.BigradedComplex BigradedDG

set_option backward.isDefEq.respectTransparency false

/-! Pointwise `BeckChevalley` implies colimit `BeckChevalley`. -/

open Category DGModule Descent Limits

variable {A X Y Z : DG.DGCat}

/-- Formal criterion for localization square to be `BeckChevalley`. -/
theorem BeckChevalley.of_local
    {s : A ⟶ X} {t : A ⟶ Y} {u : X ⟶ Z} {v : Y ⟶ Z} (w : CommSq s t u v)
    [(derivedRestrict s).functor.Faithful] [(derivedRestrict s).functor.Full]
    [(derivedRestrict v).functor.Faithful] [(derivedRestrict v).functor.Full]
    (h : ∀ M : DGModule X, ∃ (N : DGModule Y) (k : DerivedHom (restrict s M) (restrict t N)),
      UniversalArrow (derivedRestrict t) k ∧ (derivedRestrict v).functor.essImage (.of N)) :
    BeckChevalley s t u v := by
  apply of_arrows w
  intro M
  obtain ⟨N, k, hk, ⟨⟨P⟩, ⟨e⟩⟩⟩ := h M
  change Ho.of (restrict v P) ≅ Ho.of N at e
  have hs := universalArrow_iso s (𝟙 (Ho.of (restrict s M)))
  obtain ⟨d, hd⟩ :=
    hs.exists_desc (z := restrict u P) ((k ≫ derivedRestrict t e.inv) ≫ derivedCast w.w.symm P)
  have hsq : square w d = k ≫ derivedRestrict t e.inv := by
    unfold square
    rw [id_comp] at hd
    erw [hd, Category.assoc (k ≫ _), ← derivedCast_trans, derivedCast_rfl, comp_id]
  refine ⟨P, d, ?_, hsq.symm ▸ hk.post e.inv⟩
  apply (universalArrow_trans s u hs d).mp
  rw [hd]
  exact universalArrow_derivedCast w.w.symm ((universalArrow_trans t v hk e.inv).mpr
      (universalArrow_iso v _))

namespace DGGrothendieck

variable {I : Type} [SmallCategory I] {D E : I ⥤ DG.DGCat} {i j : I}

private theorem moduleAction_iff {x y} {f : homComplex A x y} (M : DGModule A) (hf : Closed f) :
    WeakEq (moduleAction M hf) ↔
      Function.Bijective ((M.act hf.den.src hf.den.tgt).H.e hf.den.cls) := by
  change _ ↔ Function.Bijective ((M.act x y).H.e hf.den.cls)
  have he : ∀ v, mapH (moduleAction M hf) v = (M.act x y).H.e hf.den.cls v := by
    intro v
    obtain ⟨m, hm, rfl⟩ := (M.C x).surj v
    dsimp only [Closed.den]
    rw [Pairing.H_cl]
    rfl
  change (moduleAction M hf).QuasiIso ↔ _
  rw [quasi_iff_total, funext he]

/-- Step action on a module, as a map of modules. -/
def moduleTransition (M : DGModule (DGGrothendieck D)) (a : i ⟶ j) :
    restrict (fiberIncl D i) M ⟶ restrict (D.map a) (restrict (fiberIncl D j) M) where
  app x := moduleAction M (transition_closed D (refl (D.map a) x))
  linear := by
    intro x y f v
    change (M.act _ _).e (transition D (refl (D.map a) y))
        ((M.act _ _).e ((fiberIncl D i).map _ _ f) v) =
      (M.act _ _).e ((fiberIncl D j).map _ _ ((D.map a).map _ _ f))
        ((M.act _ _).e (transition D (refl _ _)) v)
    rw [M.assoc', M.assoc']
    exact congrArg (fun u => (M.act _ _).e u v)
      (transition_natural D (refl (D.map a) x) (refl (D.map a) y) f)

theorem inverts_moduleTransition (M : DGModule (DGGrothendieck D)) :
    M.InvertsDenominators (transitions D) ↔ ∀ {i j : I} (a : i ⟶ j),
      WeakEq (moduleTransition M a) := by
  constructor
  · intro h i j a x
    exact (moduleAction_iff M (transition_closed D (refl (D.map a) x))).mpr (
      h (transition_closed D (refl (D.map a) x)).den (IsTransition.of (refl (D.map a) x)))
  · rintro h _ (@⟨i, j, a, x, y, e⟩)
    cases e
    exact (moduleAction_iff M (transition_closed D (refl (D.map a) x))).mp (h a x)

theorem moduleTransition_at (M : DGModule (DGGrothendieck D)) {a : i ⟶ j} {x y}
    (h : ObjEq (D.map a) x y) (v) :
    HEq ((moduleTransition M a).app x v) ((M.act _ _).e (transition D h) v) := by cases h; rfl

variable (p : D ⟶ E)

theorem naturalSq (a : i ⟶ j) :
    CommSq (D.map a) (p.app i) (p.app j) (E.map a) :=
  ⟨p.naturality a⟩

private theorem moduleTransition_leg {M : DGModule (DGGrothendieck D)}
    {N : DGModule (DGGrothendieck E)}
    (u : M ⟶ restrict (map p) N) (a : i ⟶ j) :
    atLeg p i u ≫ (pull (p.app i)).map (moduleTransition N a) =
      moduleTransition M a ≫ (pull (D.map a)).map (atLeg p j u) ≫
        restrictCast (p.naturality a) (restrict (fiberIncl E j) N) := by
  apply hom_ext
  intro x v
  change (moduleTransition N a).app ((p.app i).obj x) ((atLeg p i u).app x v) =
    (restrictCast (p.naturality a) (restrict (fiberIncl E j) N)).app x ((atLeg p j u).app ((D.map a).obj x) ((moduleTransition M a).app x v))
  rw [atLeg_value, atLeg_value]
  apply eq_of_heq
  refine (moduleTransition_at N (over p (refl (D.map a) x)) _).trans ?_
  refine HEq.trans ?_ (swapped _ _ _ _).symm
  have lin := u.linear (transition D (refl (D.map a) x)) v
  change u.app ⟨j, (D.map a).obj x⟩ ((moduleTransition M a).app x v) =
    (N.act _ _).e ((map p).map _ _ (transition D (refl (D.map a) x))) _ at lin
  rw [map_transition] at lin
  exact heq_of_eq lin.symm

theorem induced_inverts
    (h : ∀ {i j : I} (a : i ⟶ j), BeckChevalley (D.map a) (p.app i) (p.app j) (E.map a))
    {M : DGModule (DGGrothendieck D)} {N : DGModule (DGGrothendieck E)} {u : M ⟶ restrict (map p) N}
    (hu : UniversalArrow (derivedRestrict (map p)) (ho u))
    (invM : M.InvertsDenominators (transitions D)) :
    N.InvertsDenominators (transitions E) := by
  have he (i : I) : UniversalArrow (derivedRestrict (p.app i)) (ho (atLeg p i u)) := by
    have := (fiberIncl_BC p i).exact hu
    rw [square_ho] at this
    exact this
  rw [inverts_moduleTransition] at invM ⊢
  intro i j a
  apply CofCategory.sat
  apply ((he i).post_iff (ho (moduleTransition N a))).mp
  have := (invM a).isIso
  rw [derivedRestrict_ho, ← ho_comp, moduleTransition_leg, ho_comp]
  apply UniversalArrow.pre
  rw [← square_ho (naturalSq p a)]
  exact (h a).exact (he j)

variable (h : ∀ {i j : I} (a : i ⟶ j), BeckChevalley (D.map a) (p.app i) (p.app j) (E.map a))
variable {c : Cocone D} {d : Cocone E}
variable (hc : LocalizesModules (transitions D) (desc c))
variable (hd : LocalizesModules (transitions E) (desc d))
variable (g : c.pt ⟶ d.pt)
variable (w : ∀ i, CommSq (c.ι.app i) (p.app i) g (d.ι.app i))

include h hc hd w

theorem bc_desc : BeckChevalley (desc c) (map p) g (desc d) := by
  have : (derivedRestrict (desc c)).functor.Full := hc.full
  have : (derivedRestrict (desc c)).functor.Faithful := hc.faithful
  have : (derivedRestrict (desc d)).functor.Full := hd.full
  have : (derivedRestrict (desc d)).functor.Faithful := hd.faithful
  apply BeckChevalley.of_local ⟨(desc_map p g (fun i => (w i).w.symm)).symm⟩
  intro M
  let R := restrict (desc c) M
  have e := asIso (ho (augment.app R))
  have un := ProjectivelyCofibrant.universalArrow (map p) (projCof_resolve R)
  refine ⟨_, _, un.pre e.inv, ?_⟩
  exact (hd.ess _).mpr (induced_inverts p h un ((hc.ess _).mp ⟨.of M, ⟨e.symm⟩⟩))

theorem bc_cocone (i : I) : BeckChevalley (c.ι.app i) (p.app i) g (d.ι.app i) := by
  rw [← desc_fiberIncl, ← desc_fiberIncl]
  exact (fiberIncl_BC p i).horiz (bc_desc p h hc hd g w)

end DGGrothendieck

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory OAI.Algebra.BigradedComplex BigradedDG

set_option backward.isDefEq.respectTransparency false

/-!
## Tensor compatibility of `DGGrothendieck`

The comparison `tensorComparison` from `DGGrothendieck` of a left tensor to the tensor of
`DGGrothendieck` is an isomorphism. It carries the steps precisely onto the steps whiskered
by points of the tensor factor.
-/

open Descent Limits MonoidalCategory

namespace DGGrothendieck

section
variable {A B C : DG.DGCat}
variable {a a' a'' : A.Obj} {b b' b'' : B.Obj}

abbrev tensorElem (p : homComplex A a a') (q : homComplex B b b') :
    homComplex (A ⊗ B) (a, b) (a', b') :=
  (product (homComplex A a a') (homComplex B b b')).e p q

theorem tensorElem_join {p : homComplex A a a'} {r : homComplex A a' a''}
    {q : homComplex B b b'} {s : homComplex B b' b''} {i j}
    (hs : s ∈ (homComplex B b' b'').G i) (hp : p ∈ (homComplex A a a').G j) :
    tensorElem p q ≫ₑ tensorElem r s = koszulSign i j • tensorElem (p ≫ₑ r) (q ≫ₑ s) :=
  DGCat.DGCategory.comp_prod (a, b) (a', b') (a'', b'') hs hp r q

theorem tensorElem_pre {p : homComplex A a a'} {q : homComplex B b b'} {s : homComplex B b' b''} {i}
    (hs : s ∈ (homComplex B b' b'').G i) :
    tensorElem (A.unit a) q ≫ₑ tensorElem p s = tensorElem p (q ≫ₑ s) := by
  rw [tensorElem_join hs A.unit_deg, koszulSign_zero, one_smul, unit_compose]

theorem tensorElem_unit (a : A.Obj) (q : homComplex B b b') :
    tensorElem (A.unit a) q = (DGCat.leftPt a B).map b b' q := by
  let U := 𝟙_ DG.DGCat
  change _ = (DGCat.point a ⊗ₘ 𝟙 B).map _ _ (tensorElem (U.unit ()) q)
  calc
    _ = tensorElem ((DGCat.point a).map () () (U.unit ())) q := by
      rw [(DGCat.point a).map_unit]
      rfl
    _ = _ := (DGCat.DGFunctor.tensor_apply (DGCat.point a) (𝟙 B) ((), b) ((), b') (U.unit ()) q).symm

end

variable {I : Type} [SmallCategory I] (T : DG.DGCat) (X : I ⥤ DG.DGCat)

abbrev tensorDiagram := X ⋙ tensorLeft T

variable {i j : I} {a : i ⟶ j}

def tensorTransition {x y} (h : ObjEq ((tensorDiagram T X).map a) x y) :
    homComplex (T ⊗ DGGrothendieck X) (x.1, ⟨i, x.2⟩) (y.1, ⟨j, y.2⟩) :=
  tensorElem (eqUnit (congrArg Prod.fst h))
    (transition X (show ObjEq (X.map a) x.2 y.2 from congrArg Prod.snd h))

theorem tensorTransition_std (a : i ⟶ j) (x) :
    tensorTransition T X (refl ((tensorDiagram T X).map a) x) =
      tensorElem (T.unit x.1) (transition X (refl (X.map a) x.2)) := rfl

def tensorComparisonLax : Lax (tensorDiagram T X) (T ⊗ DGGrothendieck X) where
  leg i := T ◁ fiberIncl X i
  component := tensorTransition T X
  closed := by
    rintro i j a x _ rfl
    rw [tensorTransition_std, tensorElem_unit]
    exact ((DGCat.leftPt _ _).map _ _).maps_cycles (transition_closed _ _)
  id_objEq _ := rfl
  comp_objEq := by
    rintro i j k a b x _ _ rfl rfl
    rw [tensorTransition_std, tensorTransition_std, tensorElem_join (transition_closed _ _).1
        T.unit_deg,
        koszulSign_zero, one_smul, unit_compose, transition_comp]
    rfl
  nat := by
    rintro i j a ⟨t, x⟩ ⟨u, y⟩ _ _ rfl rfl f
    erw [refl_mapHom, tensorTransition_std, tensorTransition_std]
    induction f using Tensor.ind with
    | ha _ _ h k =>
      unfold Descent.compose at *
      erw [CochainMap.map_add, CochainMap.map_add, CochainMap.map_add, map_add, map_add,
          LinearMap.add_apply, h, k]
    | hp p q _ _ hp hq =>
      change tensorElem p ((fiberIncl X i).map x y q) ≫ₑ tensorElem _ _ =
        tensorElem _ _ ≫ₑ tensorElem p ((fiberIncl X j).map _ _ ((X.map a).map x y q))
      rw [tensorElem_join (transition_closed _ _).1 hp, zero_koszulSign, one_smul,
        compose_unit, transition_natural X (refl (X.map a) x)]
      symm
      exact tensorElem_pre (((fiberIncl X j).map _ _).preservesDegree
          (((X.map a).map _ _).preservesDegree hq))

def tensorComparison : DGGrothendieck (tensorDiagram T X) ⟶ T ⊗ DGGrothendieck X :=
  (tensorComparisonLax T X).lift

theorem tensorComparison_leg (i : I) :
    fiberIncl (tensorDiagram T X) i ≫ tensorComparison T X = T ◁ fiberIncl X i :=
  (tensorComparisonLax T X).lift_leg i

theorem tensorComparison_transition (a : i ⟶ j) (t : T.Obj) (x : (X.obj i).Obj) :
    (tensorComparison T X).map _ _ (transition _ (refl ((tensorDiagram T X).map a) (t, x))) =
      tensorElem (T.unit t) (transition _ (refl (X.map a) x)) :=
  (tensorComparisonLax T X).lift_transition _

private theorem tensor_ext (A B C : Cochain) {f g : A ⊗ B ⟶ C}
    (h : ∀ {q : B} {k}, q ∈ B.G k → ∀ p : A,
      f ((product A B).e p q) = g ((product A B).e p q)) : f = g := by
  refine CochainMap.eq_of_apply_eq ?_
  intro x
  induction x using Tensor.ind with
  | ha _ _ h k => rw [CochainMap.map_add,CochainMap.map_add,h,k]
  | hp p q _ _ hp hq => exact h hq p

theorem tensorComparison_incl (a : i ⟶ j)
    (t u : T.Obj) (x : (X.obj i).Obj) (y : (X.obj j).Obj) :
    Sigma.ι (homSummand (tensorDiagram T X) ⟨i, (t, x)⟩ ⟨j, (u, y)⟩) a ≫
      (tensorComparison T X).map _ _ =
      homComplex T t u ◁ Sigma.ι (homSummand X ⟨i, x⟩ ⟨j, y⟩) a := by
  refine tensor_ext (homComplex T t u) (homComplex (X.obj j) ((X.map a).obj x) y)
    (homComplex T t u ⊗ homSum X ⟨i, x⟩ ⟨j, y⟩) ?_
  · intro q k hq p
    refine ((tensorComparisonLax T X).action_incl (refl ((tensorDiagram T X).map a) (t, x))
        (y := (u, y)) _).trans ?_
    change tensorElem (T.unit t) (transition X (refl (X.map a) x)) ≫ₑ tensorElem p
      ((fiberIncl X j).map _ _ q) =
      tensorElem p (incl X (refl (X.map a) x) y q)
    exact (tensorElem_pre (p := p) (q := transition X (refl (X.map a) x))
      (s := (fiberIncl X j).map _ _ q)
      (((fiberIncl X j).map _ _).preservesDegree hq)).trans
      (congrArg (tensorElem p) (transition_fiberIncl X (refl (X.map a) x) q))

private theorem iso_cocone {F : I ⥤ Cochain} {c d : Cocone F}
    (hc : IsColimit c) (hd : IsColimit d)
    (f : c.pt ⟶ d.pt) (h : ∀ i, c.ι.app i ≫ f = d.ι.app i) : IsIso f := by
  rw [hc.uniq d f h]
  exact (hc.coconePointUniqueUpToIso hd).isIso_hom

instance tensorComparison_iso : IsIso (tensorComparison T X) := by
  refine DGCat.iso_of _ ⟨?_, ?_⟩ ?_
  · rintro ⟨i, t, x⟩ ⟨j, u, y⟩ h
    cases h
    rfl
  · rintro ⟨t, i, x⟩
    exact ⟨⟨i, t, x⟩, rfl⟩
  · rintro ⟨i, t, x⟩ ⟨j, u, y⟩ _ _ rfl rfl
    exact iso_cocone (colimit.isColimit _)
      (isColimitOfHasCoproductOfPreservesColimit (tensorLeft (homComplex T t u))
        (homSummand X ⟨i, x⟩ ⟨j, y⟩)) _
      (fun a => tensorComparison_incl T X a.as t u x y)

private theorem same_den {A : DG.DGCat} {x y : A.Obj} {p q : homComplex A x y}
    (hp : Closed p) (hq : Closed q) (e : p = q) :
    hp.den = hq.den := by cases e; rfl

theorem tensorComparison_den (a : i ⟶ j) (t : T.Obj) (x : (X.obj i).Obj) :
    (transition_closed _ (refl ((tensorDiagram T X).map a) (t, x))).den.map (tensorComparison T X)
      = (transition_closed _ (refl (X.map a) x)).den.map (DGCat.leftPt t _) := by
  rw [← den_map, ← den_map]
  exact same_den _ _ ((tensorComparison_transition T X a t x).trans (tensorElem_unit t _))

theorem tensorComparison_marks :
    (transitions (tensorDiagram T X)).image (tensorComparison T X)
      = ⋃ t, (transitions X).image (DGCat.leftPt t _) := by
  ext s
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨_, @⟨i, j, a, ⟨t, x⟩, _, rfl⟩, rfl⟩
    exact ⟨t, _, IsTransition.of (refl (X.map a) x), (tensorComparison_den T X a t x).symm⟩
  · rintro ⟨t, _, @⟨i, j, a, x, _, rfl⟩, rfl⟩
    exact ⟨_, IsTransition.of _, tensorComparison_den T X a t x⟩

theorem tensorComparison_invertsTransitions (c : Cocone X) :
    InvertsTransitions (tensorComparison T X ≫ (T ◁ desc c)) := by
  rintro i j a ⟨t, x⟩ _ rfl
  change IsEqUnit ((T ◁ desc c).map _ _ ((tensorComparison T X).map _ _ _))
  rw [tensorComparison_transition]
  change IsEqUnit (tensorElem (T.unit t) ((desc c).map _ _ (transition X (refl (X.map a) x))))
  rw [tensorElem_unit]
  exact (desc_invertsTransitions c _).map _

theorem tensorComparison_desc (c : Cocone X) :
    tensorComparison T X ≫ (T ◁ desc c) =
      desc ((tensorLeft T).mapCocone c) := by
  refine (tensorComparison_invertsTransitions T X c).ext (desc_invertsTransitions _) ?_
  intro i
  erw [← Category.assoc, tensorComparison_leg, ← whiskerLeft_comp, desc_fiberIncl, desc_fiberIncl]
  rfl

end DGGrothendieck

namespace DGGrothendieck

variable [Relative DG.DGCat]

/-- Tensor preserves strict representatives of homotopy colimits. -/
def PreservesTensorHocolim : Prop :=
  ∀ (T : DG.DGCat) {I : Type} [SmallCategory I] {X : I ⥤ DG.DGCat} {c : Cocone X},
    IsHocolim (ho c.ι) → IsHocolim (ho ((tensorLeft T).mapCocone c).ι)

/-- If tensor preserves localization (at denominators tensored pointwise), it preserves homotopy
colimits. -/
theorem preservesTensorHocolim_of_localization
    [HasCofFactorization DG.DGCat] [HasColimitsOfSize.{0, 0} DG.DGCat] [HasPullbacks DG.DGCat]
    [CofCategory DG.DGCat] [LeftProper DG.DGCat] [HasDGLocalization] [GrothendieckDescent]
    (k : ∀ {A B : DG.DGCat} (T : DG.DGCat) {S : Denominators A} {f : A ⟶ B},
      Localizes S (ho f) →
        Localizes (⋃ t, S.image (DGCat.leftPt t A)) (ho (T ◁ f))) :
    PreservesTensorHocolim := by
  intro T I _ X c h
  have := (WeakEq.iso (tensorComparison T X)).isIso
  rw [localization] at h ⊢
  rw [← tensorComparison_desc, ho_comp, localizes_comp_of_iso, tensorComparison_marks]
  exact k T h

end DGGrothendieck

open Descent Descent.Path _root_.OAI.CategoryTheory.DG.DGCat BigradedDG.Morita.BundledCategory Limits MonoidalCategory

theorem Descent.Path.dst_trivialFib (A : DG.DGCat) : trivialFib DG.DGCat (dst (A := A)) :=
  ⟨dstSurj, fun x y => (Chains.trivialFib_iff _).mpr
    ⟨(Chains.epi_iff _).mpr (dstOn x y), dstDK.1 x y⟩⟩

namespace DGGrothendieck

variable {I : Type} [SmallCategory I] {X Y : I ⥤ DG.DGCat}

abbrev MoritaHocolim (c : Cocone X) := IsHocolim (ho c.ι)

instance descent_moritaHocolim : GrothendieckDescent where
  dk h := h.morita
  surj h := h.1
  dst := dst_trivialFib

section Morita
variable [@CofCategory DG.DGCat _ _ relativeMorita]

private theorem moritaHocolim_test (p : X ⟶ Y) (hp : trivialFib _ p) (hX : Cofibrant X)
    {c : Cocone X} (hc : IsColimit c) (d : Cocone Y) :
    MoritaHocolim d ↔ MoritaEquivalence (colimDesc p hc d) :=
  colimDesc_test p (trivialFib_weakEq hp) hX hc d

abbrev Range (d : Cocone Y) : Set d.pt.Obj :=
  { y | ∃ i x, (d.ι.app i).obj x = y }

omit [CofCategory DG.DGCat] in
theorem range_coneArrow (p : X ⟶ Y) (hp : trivialFib _ p)
    {c : Cocone X} (hc : IsColimit c) (d : Cocone Y) :
    Set.range (colimDesc p hc d).obj = Range d := by
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨i, x, rfl⟩ := lift_obj hc z
    exact ⟨i, (p.app i).obj x, obj_congr (colimDesc_at p hc d i).symm x⟩
  · rintro ⟨i, x, rfl⟩
    obtain ⟨w, rfl⟩ := (((trivialFib_iff_app _).mp hp) i).1 x
    exact ⟨(c.ι.app i).obj w, obj_congr (colimDesc_at p hc d i) w⟩

theorem MoritaHocolim.generates {d : Cocone Y} (h : MoritaHocolim d) :
    d.pt.bundled.Generates
      (fun x : Σ i, (Y.obj i).Obj => (d.ι.app x.1).obj x.2) := by
  have hd := (moritaHocolim_test _ (trivialFib_augment Y) (cofibrant_replacement Y)
    (colimit.isColimit _) d).mp h
  intro M k
  have e : ∀ y ∈ Range d, Subsingleton (Morita.Bimodule.cohomology M () y) := by
    rintro _ ⟨i, x, rfl⟩; exact k ⟨i, x⟩
  exact hd.2 M (fun x => e _
    ((range_coneArrow _ (trivialFib_augment Y) (colimit.isColimit _) d).le ⟨x, rfl⟩))

def Covers (d : Cocone Y) : Prop :=
  ∀ y : d.pt.Obj, ∃ i x, d.pt.bundled.Isomorphic ((d.ι.app i).obj x) y

omit [CofCategory DG.DGCat] in
theorem covers_iff {A : DG.DGCat} {d : Cocone Y} (f : A ⟶ d.pt)
    (h : Set.range f.obj = Range d) :
    Covers d ↔ EssSurjH₀ f := by
  constructor
  · intro k y
    obtain ⟨i, x, l⟩ := k y
    have e : (d.ι.app i).obj x ∈ Set.range f.obj := by rw [h]; exact ⟨_,_,rfl⟩
    obtain ⟨a, ea⟩ := e
    exact ⟨a, ea.symm ▸ l⟩
  · intro k y
    obtain ⟨a, l⟩ := k y
    have e : f.obj a ∈ Range d := by rw [← h]; exact ⟨_,rfl⟩
    obtain ⟨i, x, ex⟩ := e
    exact ⟨i, x, ex.symm ▸ l⟩

omit [CofCategory DG.DGCat] in
theorem desc_ess (d : Cocone Y) : Covers d ↔ EssSurjH₀ (desc d) :=
  covers_iff _ (Set.ext fun _ =>
    ⟨by rintro ⟨⟨i,x⟩,rfl⟩; exact ⟨i,x,rfl⟩,
      by rintro ⟨i,x,rfl⟩; exact ⟨⟨i,x⟩,rfl⟩⟩)

theorem moritaHocolim_iff [LeftProper DG.DGCat] [HasDGLocalization] (c : Cocone X)
    (s : InvertsClasses (transitions X) (𝟙 _)) :
    MoritaHocolim c ↔ MoritaEquivalence (desc c) := by
  rw [MoritaHocolim, localization]
  constructor
  · intro h
    exact CofCategory.sat _ (h.isIso_of_inverts s)
  · intro h
    have := WeakEq.isIso (f := desc c) h
    exact Localizes.of_iso (invertsDerived_ho.mpr (desc_invertsTransitions c).inverts)

end Morita
attribute [local instance] relativeDK

abbrev DkHocolim (c : Cocone X) := IsHocolim (ho c.ι)

instance descent_dkHocolim : GrothendieckDescent where
  dk h := h
  surj h := h.1
  dst := dst_trivialFib

private theorem dkHocolim_test (p : X ⟶ Y) (hp : trivialFib _ p) (hX : Cofibrant X)
    {c : Cocone X} (hc : IsColimit c) (d : Cocone Y) :
    DkHocolim d ↔ MoritaHocolim d ∧ Covers d := by
  rw [DkHocolim, colimDesc_test p (trivialFib_weakEq hp) hX hc,
    moritaHocolim_test p hp hX hc d, covers_iff _ (range_coneArrow p hp hc d), weakEq_dk]
  exact ⟨fun h => ⟨h.morita, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩

theorem dkHocolim_iff (d : Cocone Y) :
    DkHocolim d ↔ MoritaHocolim d ∧ Covers d :=
  dkHocolim_test _ (trivialFib_augment Y) (cofibrant_replacement Y) (colimit.isColimit _) d

theorem DkHocolim.moritaHocolim {d : Cocone Y} (h : DkHocolim d) : MoritaHocolim d :=
  ((dkHocolim_iff d).mp h).1

theorem tensorComparison_dkHocolim
    (b : @PreservesTensorHocolim relativeMorita) : PreservesTensorHocolim := by
  intro T I _ X c h
  obtain ⟨g, k⟩ := (dkHocolim_iff c).mp h
  refine (dkHocolim_iff _).mpr ⟨b T g, ?_⟩
  rintro ⟨t, y⟩
  obtain ⟨i, x, l⟩ := k y
  exact ⟨i, (t, x), l.map (quasiFunctor (leftPt t _))⟩

theorem dkHocolim_desc
    [@LeftProper DG.DGCat _ _ relativeMorita] [@HasDGLocalization relativeMorita _ _]
    (c : Cocone X) (s : InvertsClasses (transitions X) (𝟙 _)) :
    DkHocolim c ↔ DKEquivalence (desc c) := by
  rw [dkHocolim_iff, moritaHocolim_iff c s, desc_ess]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨h.morita, h.2⟩⟩

end DGGrothendieck

theorem DGGrothendieck.PreservesTensorHocolim.continuous
    [Relative DG.DGCat] [RelativeTensor DG.DGCat] [CofCategory DG.DGCat]
    (h : PreservesTensorHocolim) :
    ContinuousTensor DG.DGCat where
  left T := by
    intro I _ X x f hf
    exact Homotopical.preservesHocolim_of_cofibrant _ (fun _ hy => h T hy.colimit) hf

namespace Descent

theorem HomotopyEquiv.of_unit {A : DG.DGCat} {x y : A.Obj}
    {p : Descent.homComplex A x y} {q : Descent.homComplex A y x} (hp : Closed p) (hq : Closed q)
    (h : p ≫ₑ q = A.unit x) (k : q ≫ₑ p = A.unit y) : HomotopyEquiv p := by
  refine ⟨hp, (denInv_iff hp).mpr fun z => ?_⟩
  have : IsIso (show Descent.homComplex A y z ⟶ Descent.homComplex A x z from pre hp z) := by
    refine ⟨pre hq z, CochainMap.eq_of_apply_eq ?_, CochainMap.eq_of_apply_eq ?_⟩
    · intro f
      change q ≫ₑ p ≫ₑ f = f
      rw [← compose_assoc, k, unit_compose]
    · intro f
      change p ≫ₑ q ≫ₑ f = f
      rw [← compose_assoc, h, unit_compose]
  exact WeakEq.iso (show Descent.homComplex A y z ⟶ Descent.homComplex A x z from pre hp z)

end Descent

namespace DGGrothendieck

section

variable {I : Type} [SmallCategory I] (X : I ⥤ DG.DGCat)
variable {i j : I} {a : i ⟶ j} {b : j ⟶ i}

theorem transition_cancel {x y}
    (h : ObjEq (X.map a) x y) (k : ObjEq (X.map b) y x)
    (e : a ≫ b = 𝟙 i) :
    transition X h ≫ₑ transition X k = (DGGrothendieck X).unit _ := by
  rw [transition_comp]
  refine Eq.trans ?_ (transition_idObjEq X x)
  unfold transition
  rw [incl_congr X e _ (id_objEq X x)]

theorem transition_homotopyEquiv [IsIso a] {x y} (h : ObjEq (X.map a) x y) :
    HomotopyEquiv (transition X h) := by
  have k : ObjEq (X.map (inv a)) y x := by
    cases h
    exact obj_congr (show X.map a ≫ X.map (inv a) = 𝟙 _ by
      rw [← X.map_comp, IsIso.hom_inv_id, X.map_id]) x
  exact HomotopyEquiv.of_unit (transition_closed X h) (transition_closed X k)
    (transition_cancel X h k (IsIso.hom_inv_id _)) (transition_cancel X k h (IsIso.inv_hom_id _))

end

theorem inverts_groupoid {I : Type} [Groupoid.{0} I] (X : I ⥤ DG.DGCat)
    {A : DG.DGCat} (q : DGGrothendieck X ⟶ A) :
    InvertsClasses (transitions X) q := by
  rintro _ ⟨h⟩
  exact (transition_homotopyEquiv X h).invertible.map _

end DGGrothendieck

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory OAI.Algebra.BigradedComplex BigradedDG

set_option backward.isDefEq.respectTransparency false

/-! ## Consequences of descent -/

open Limits MonoidalCategory
open _root_.OAI.CategoryTheory.DG.DGCat

namespace DGGrothendieck

variable {I : Type} [SmallCategory I] {D E : I ⥤ DG.DGCat}
    {c : Cocone D} {d : Cocone E}

theorem MoritaHocolim.opposite (h : MoritaHocolim c) : MoritaHocolim (opp.mapCocone c) := by
  have p : PreservesCof opp := fun _ _ f hf => (cof_opp _).mpr hf
  have m := homotopicalOppMorita.keeps_of_preserves p h
  rw [Homotopical.mapCocone, Homotopical.post_ho, ← ho_comp] at m
  have e : Functor.whiskerRight c.ι opp ≫ (Functor.constComp I _ opp).hom =
      (opp.mapCocone c).ι := by
    ext; exact Category.comp_id _
  rw [e] at m
  exact m

theorem moritaHocolim_modules (c : Cocone D) :
    MoritaHocolim c ↔ LocalizesModules (transitions D) (desc c) := by
  rw [MoritaHocolim, localization, localizes_iff_modules]

theorem moritaHocolim_bc
    (p : D ⟶ E)
    (h : ∀ ⦃i j : I⦄ (a : i ⟶ j), BeckChevalley (D.map a) (p.app i) (p.app j) (E.map a))
    (hc : MoritaHocolim c) (hd : MoritaHocolim d)
    (g : c.pt ⟶ d.pt)
    (w : ∀ i, CommSq (c.ι.app i) (p.app i) g (d.ι.app i))
    (i : I) :
    BeckChevalley (c.ι.app i) (p.app i) g (d.ι.app i) :=
  bc_cocone p @h ((moritaHocolim_modules _).mp hc) ((moritaHocolim_modules _).mp hd) g w i

theorem moritaHocolim_bc_flip
    (p : D ⟶ E)
    (h : ∀ ⦃i j : I⦄ (a : i ⟶ j), BeckChevalley (p.app i) (D.map a) (E.map a) (p.app j))
    (hc : MoritaHocolim c) (hd : MoritaHocolim d)
    (g : c.pt ⟶ d.pt)
    (w : ∀ i, CommSq (p.app i) (c.ι.app i) (d.ι.app i) g)
    (i : I) :
    BeckChevalley (p.app i) (c.ι.app i) (d.ι.app i) g :=
  BeckChevalley.ofOpp
    (moritaHocolim_bc (Functor.whiskerRight p opp) (fun _ _ a => (h a).toOpp)
      hc.opposite hd.opposite (opp.map g) (fun i => (w i).flip.map opp) i)

theorem bc_of_moritaHocolim [Relative DG.DGCat]
    (r : ∀ {I : Type} [SmallCategory I] {X : I ⥤ DG.DGCat} (c : Cocone X),
      IsHocolim (ho c.ι) → MoritaHocolim c) :
    BaseChangeAxioms where
  generates {_} _ _ {x} {c} hc := MoritaHocolim.generates (r ⟨x, c⟩ hc)
  colim {_} _ _ _ p h {x} {c} {y} {d} hc hd :=
    moritaHocolim_bc p h (r ⟨x, c⟩ hc) (r ⟨y, d⟩ hd)
  colim_flip {_} _ _ _ p h {x} {c} {y} {d} hc hd :=
    moritaHocolim_bc_flip p h (r ⟨x, c⟩ hc) (r ⟨y, d⟩ hd)

instance bc_moritaHocolim : BaseChangeAxioms := bc_of_moritaHocolim (fun _ h => h)

theorem fromTensorComparison_moritaHocolim : PreservesTensorHocolim := by
  apply preservesTensorHocolim_of_localization
  intro A B T S f hf
  exact hf.whiskerLeft (x := fun t => t) (fun _ h => h)

instance continuous_moritaHocolim : ContinuousTensor DGCat :=
  fromTensorComparison_moritaHocolim.continuous

attribute [local instance] relativeDK

instance bc_dkHocolim : BaseChangeAxioms := bc_of_moritaHocolim (fun _ => DkHocolim.moritaHocolim)

theorem fromTensorComparison_dkHocolim : PreservesTensorHocolim :=
  tensorComparison_dkHocolim fromTensorComparison_moritaHocolim

instance continuous_dkHocolim : ContinuousTensor DGCat :=
  fromTensorComparison_dkHocolim.continuous

instance orbit_law : GroupoidColimit.GrothendieckColimit where
  desc c := (dkHocolim_desc c (inverts_groupoid _ _)).mp

end DGGrothendieck

end

end OAI.CategoryTheory.DG
