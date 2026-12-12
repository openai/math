import OAI.CategoryTheory.BigradedDG.Morita.Saturation
import OAI.CategoryTheory.DG.BarBaseChange
import OAI.CategoryTheory.DG.BarGluing.ActionBaseChange
import OAI.CategoryTheory.DG.DerivedBimodule.BaseChange
import OAI.CategoryTheory.DG.ModuleLocalization
import OAI.Geometry.ExoticSphere.SlotAction.Denominators

/-!
Compatible polynomial actions give base change for the localized gluing square.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace SlotAction.PolynomialAction
open OAI.CategoryTheory.DG _root_.CategoryTheory Limits OAI.CategoryTheory.DG.DGLocalization
  OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {P I J K L : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J}
  {X : DGCat}
  {T : PolynomialAction P A} {U : PolynomialAction P B}

section Slice

/-- Slice a strict functor to new label-types, presenting over v. -/
abbrev slice (f : A.toCategory ⟶ B.toCategory) (x : K → I) (y : L → J)
    (v : K → L) (e : ∀ k, f.obj (x k) = y (v k)) :
    FunctorOver (A.restrict x).toCategory (B.restrict y).toCategory v where
  val i j := DGCat.on f (e i) (e j)
  comp := DGCat.on_mul f _ _ _
  unit i := DGCat.on_unit f (e i)

lemma slice_comm (f : A.toCategory ⟶ B.toCategory) (x : K → I) (y : L → J)
    (v : K → L) (e : ∀ k, f.obj (x k) = y (v k)) :
    (slice f x y v e).map ≫ (B.inclusionFunctor y : _ ⟶ B.toCategory) =
      (A.inclusionFunctor x : (A.restrict x).toCategory ⟶ A.toCategory) ≫ f :=
  Eq.symm (DGCat.hom_ext e fun _ _ => rfl)

private lemma action_slice {f : A.toCategory ⟶ B.toCategory}
    (p : T.PreservedBy U (Morita.toQuasiFunctor f)) (q)
    (i : I) {j : J} (e : f.obj i = j) :
    mapH (DGCat.on f e e) (T.cls i q) = U.cls j q := by
  subst j
  exact (Morita.toQuasiFunctor_cohomology f _ _ _).symm.trans (p i q)

lemma PreservedBy.sub {f : A.toCategory ⟶ B.toCategory}
    (p : T.PreservedBy U (Morita.toQuasiFunctor f))
    (x : K → I) (y : L → J) (v : K → L) (e : ∀ k, f.obj (x k) = y (v k)) :
    (T.sub x).PreservedBy (U.sub y) (Morita.toQuasiFunctor (slice f x y v e).map) :=
  fun k q => (Morita.toQuasiFunctor_cohomology _ _ _ _).trans (action_slice p q _ (e k))

lemma denominatorImage_sub (T : PolynomialAction P A) (S) (x : K → I) :
    (T.sub x).denominatorImage S = Morita.TensorFractions.pull x '' T.denominatorImage S := by
  rw [denominatorImage, denominatorImage, Set.image_image]
  rfl

lemma sub_loc {f : A.toCategory ⟶ B.toCategory} {S}
    (l : Morita.IsLocalization (T.denominatorImage S) (Morita.toQuasiFunctor
          (DGLocalization.relabel f).map))
    (x : K → I) (y : K → J) (e : ∀ k, f.obj (x k) = y k) :
    Morita.IsLocalization ((T.sub x).denominatorImage S) (Morita.toQuasiFunctor
        (slice f x y (fun k => k) e).map) := by
  cases funext e
  rw [denominatorImage_sub]
  exact l.restrict x

end Slice

section

variable (T) (S : Set (Morita.PolynomialRing P))

structure Localization where
  dg : Morita.IndexedCategory I
  fixed : FunctorOverHom A dg
  cell : LocalizingCell (T.denominators S) fixed.map

def localization : Localization T S where
  dg := (T.denominators S).localizedCat
  fixed := FunctorOver.of ((T.denominators S).localizationMap)
  cell := (T.denominators S).localizingCell_localizationMap

private lemma family_test (f : A.toCategory ⟶ X) :
    InvertsClasses (T.denominators S) f ↔ InvertsClasses (familyDenoms (T.denominatorImage S))
      f := by
  constructor
  · rintro h _ ⟨_, ⟨p, hp, rfl⟩, i, d, g, rfl⟩
    exact h (T.denominator i p) ⟨i, p, hp, rfl⟩
  · rintro h _ ⟨i, p, hp, rfl⟩
    exact h _ ⟨T.actionFamily p, ⟨p, hp, rfl⟩, i, 0, T.grade i p, rfl⟩

private lemma family (a : DerivedHom A.toCategory X) :
    Localizes (T.denominators S) a ↔ Localizes (familyDenoms (T.denominatorImage S)) a := by

  have H : ∀ ⦃Y⦄ (e : DerivedHom A.toCategory Y),
      InvertsDerived (T.denominators S) e ↔ InvertsDerived (familyDenoms (T.denominatorImage S)) e :=
    fun _ _ => by simp only [InvertsDerived, family_test]
  exact ⟨fun l => ⟨(H _).mp l.inverts, l.epi, fun i => l.lifts ((H _).mpr i)⟩,
    fun l => ⟨(H _).mpr l.inverts, l.epi, fun i => l.lifts ((H _).mp i)⟩⟩

end

variable [HasCofFactorization DGCat] [HasColimitsOfSize.{0, 0} DGCat] [CofCategory DGCat]
  [LeftProper DGCat] [HasDGLocalization]

lemma Localization.localizes {S} (r : Localization T S) :
    Localizes (T.denominators S) (ho r.fixed.map) :=
  r.cell.localizes

variable [HasOreLocalization]

theorem AlmostCentral.localizes_iff (h : T.AlmostCentral) (S : Submonoid (Morita.PolynomialRing P))
    (f : A.toCategory ⟶ X) :
    Localizes (T.denominators S) (ho f) ↔
      DGCat.SplitGenerates f ∧ Morita.IsLocalization (T.denominatorImage S)
        (Morita.toQuasiFunctor (DGLocalization.relabel f).map) :=
  (T.family S (ho f)).trans (localizes_familyDenoms_relabel (h.ore S) f)

theorem AlmostCentral.localizes_fixed_iff (h : T.AlmostCentral)
    (S : Submonoid (Morita.PolynomialRing P))
    {C : Morita.IndexedCategory I} (f : FunctorOverHom A C) :
    Localizes (T.denominators S) (ho f.map) ↔ Morita.IsLocalization (T.denominatorImage S)
      (Morita.toQuasiFunctor f.map) :=
  (T.family S (ho f.map)).trans (localizes_familyDenoms_iff (h.ore S) f)

theorem AlmostCentral.localization_loc (h : T.AlmostCentral)
    (S : Submonoid (Morita.PolynomialRing P))
    (r : Localization T S) :
    Morita.IsLocalization (T.denominatorImage S) (Morita.toQuasiFunctor r.fixed.map) :=
  (h.localizes_fixed_iff S r.fixed).mp r.localizes

end SlotAction.PolynomialAction

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace SlotAction.PolynomialAction
open OAI.CategoryTheory.DG _root_.CategoryTheory Limits OAI.CategoryTheory.DG.DGLocalization
  OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

namespace Compare
open Function

variable {P I J K : Type} {A C : Morita.IndexedCategory I} {B D : Morita.IndexedCategory J}

abbrev pin (f : Morita.DGFunctor A B) (a) : (B.diagonal.resR f).cohomology (f.obj a) a :=
  B.one (f.obj a)

private lemma image {M N X Y : Type} [Zero X] [Zero Y]
    {R : Set M} {q : M → N} {a : N → X → X} {b : N → Y → Y} {f : X → Y}
    (w : Morita.FractionCriterion (q '' R) a b f) :
    Morita.FractionCriterion R (fun s => a (q s)) (fun s => b (q s)) f where
  action_bijective s hs := w.action_bijective _ ⟨s, hs, rfl⟩
  kernel_torsion x e := by
    obtain ⟨_, ⟨s, h, rfl⟩, e⟩ := w.kernel_torsion x e
    exact ⟨s, h, e⟩
  clearsDenominators y := by
    obtain ⟨_, ⟨s, h, rfl⟩, x, e⟩ := w.clearsDenominators y
    exact ⟨s, h, x, e⟩

attribute [local irreducible] Cochain.coh Morita.Bimodule.comp

section Auxiliary

variable {S : Set (Morita.PolynomialRing P)} {T : PolynomialAction P A}
  {f : Morita.QuasiFunctor A C id}

/-- To identify the map out of extension by representatives, check fractions on representatives. -/
private lemma left (l : Morita.BimoduleFractions (T.denominatorImage S) f)
    (r : Morita.RightAdjoint f)
    {V : Morita.Bimodule A B} {W : Morita.Bimodule C B}
    (μ : Morita.BimoduleMap (r.bimodule ⊚ V) W)
    (h : ∀ a b, Morita.FractionCriterion S
      (fun p x => T.cls a p ▷ x)
      (fun p x => f.mapCohomology (T.cls a p) ▷ x)
      (fun x : V.cohomology a b => μ.mapCohomology (r.generator a ⋈ x))) :
    μ.QuasiIso := by
  intro a b
  rw [quasi_iff_total]
  refine Morita.Saturation.localIso_of_triangle (image (l.left V r a b)) (h a b)
    (map_zero _) ?_ (fun _ _ => map_zero _) (fun _ _ => map_zero _)
    (map_sub μ.mapCohomology) (fun _ _ y => μ.leftAction _ y) (fun _ => rfl)
  intro p _ x
  rw [Morita.barPairing_leftAction, r.generator_turn, Morita.barPairing_balance]

private lemma right (l : Morita.BimoduleFractions (T.denominatorImage S) f)
    {V : Morita.Bimodule B A} {W : Morita.Bimodule B C}
    (μ : Morita.BimoduleMap (V ⊚ f.bimodule) W)
    (h : ∀ b a, Morita.FractionCriterion S
      (fun p x => x ◁ T.cls a p)
      (fun p x => x ◁ f.mapCohomology (T.cls a p))
      (fun x : V.cohomology b a => μ.mapCohomology (x ⋈ f.mark a))) :
    μ.QuasiIso := by
  intro b a
  rw [quasi_iff_total]
  refine Morita.Saturation.localIso_of_triangle (image (l.right V b a)) (h b a)
    (by rw [map_zero, LinearMap.zero_apply]) ?_
    (fun _ _ => by rw [map_zero, LinearMap.zero_apply])
    (fun _ _ => by rw [map_zero, LinearMap.zero_apply])
    (map_sub μ.mapCohomology) (fun _ _ y => μ.rightAction y _) (fun _ => rfl)
  intro p _ x
  rw [Morita.barPairing_balance, Morita.barPairing_rightAction, f.lift_mark]

variable {t : FunctorOverHom A C}

private lemma left' (l : Morita.BimoduleFractions (T.denominatorImage S)
      (Morita.toQuasiFunctor t.map))
    {V : Morita.Bimodule A B} {W : Morita.Bimodule C B}
    (μ : Morita.BimoduleMap (C.diagonal.resR t.map ⊚ V) W)
    (h : ∀ a b, Morita.FractionCriterion S
      (fun p x => T.cls a p ▷ x)
      (fun p x => (Morita.toQuasiFunctor t.map).mapCohomology (T.cls a p) ▷ x)
      (fun x : V.cohomology a b => μ.mapCohomology (pin t.map a ⋈ x))) :
    μ.QuasiIso := by
  refine left l (MarkedDG.strictRight t.map) μ ?_
  intro a b
  rw [MarkedDG.strictRight_generator]
  exact h a b

private lemma right' (l : Morita.BimoduleFractions (T.denominatorImage S)
      (Morita.toQuasiFunctor t.map))
    {V : Morita.Bimodule B A} {W : Morita.Bimodule B C}
    (μ : Morita.BimoduleMap (V ⊚ (Morita.toQuasiFunctor t.map).bimodule) W)
    (h : ∀ b a, Morita.FractionCriterion S
      (fun p x => x ◁ T.cls a p)
      (fun p x => x ◁ (Morita.toQuasiFunctor t.map).mapCohomology (T.cls a p))
      (fun x : V.cohomology b a => μ.mapCohomology (x ⋈ (Morita.toQuasiFunctor t.map).mark a))) :
    μ.QuasiIso :=
  right l μ h

end Auxiliary

private lemma via {M X Y : Type} [Zero X] [Zero Y]
    {R : Set M} {a a' : M → X → X} {b b' : M → Y → Y} {f f' : X → Y}
    (h : Morita.FractionCriterion R a b f) (ha : ∀ p x, a' p x = a p x)
    (hb : ∀ p x, b' p x = b p x) (hf : ∀ x, f' x = f x) :
    Morita.FractionCriterion R a' b' f' := by
  rwa [funext (fun p => funext (ha p)), funext (fun p => funext (hb p)), funext hf]

private lemma actL {F : Morita.IndexedCategory K} (s : Morita.DGFunctor A B)
    (u : Morita.DGFunctor F B)
    (a b) (z : A.cohomHom a a) (x : (B.diagonal.res s u).cohomology a b) :
    z ▷ x = (Morita.toQuasiFunctor s).mapCohomology z ⋄ x := by
  rw [Morita.toQuasiFunctor_cohomology]
  obtain ⟨_, _, rfl⟩ := (A.homComplex a a).surj z
  obtain ⟨_, _, rfl⟩ := ((B.diagonal.res s u).c a b).surj x
  rfl

private lemma actR {F : Morita.IndexedCategory K} (s : Morita.DGFunctor A B)
    (u : Morita.DGFunctor F B)
    (a b) (z : A.cohomHom a a) (x : (B.diagonal.res u s).cohomology b a) :
    x ◁ z = (show B.cohomHom _ _ from x) ⋄ (Morita.toQuasiFunctor s).mapCohomology z := by
  rw [Morita.toQuasiFunctor_cohomology]
  obtain ⟨_, _, rfl⟩ := (A.homComplex a a).surj z
  obtain ⟨_, _, rfl⟩ := ((B.diagonal.res u s).c b a).surj x
  rfl

variable {s : A.toCategory ⟶ B.toCategory} {t : FunctorOverHom A C} {i : FunctorOverHom B D}
  {j : FunctorOver C.toCategory D.toCategory s.obj}
  {T : PolynomialAction P A} {U : PolynomialAction P B}

private lemma commute
    (w : s ≫ i.map = t.map ≫ j.map)
    (p : T.PreservedBy U (Morita.toQuasiFunctor s)) (a q) :
    (Morita.toQuasiFunctor j.map).mapCohomology ((Morita.toQuasiFunctor t.map).mapCohomology
        (T.cls a q)) =
    (Morita.toQuasiFunctor i.map).mapCohomology (U.cls (s.obj a) q) := by
  rw [← p a q, Morita.toQuasiFunctor_cohomology, Morita.toQuasiFunctor_cohomology,
      Morita.toQuasiFunctor_cohomology, Morita.toQuasiFunctor_cohomology]
  obtain ⟨x, _, e⟩ := (A.homComplex a a).surj (T.cls a q)
  rw [← e]
  have k := DGCat.on_congr w.symm (a := a) (b := a) rfl rfl rfl rfl
  exact Cochain.cl_congr _ (DFunLike.congr_fun k x)

private lemma numerL
    (d : Morita.BalancedPairing (C.diagonal.resR t.map) (Morita.toQuasiFunctor s).bimodule
        (D.diagonal.res j.map i.map))
    (pay : ∀ a b x y, (d.pairing a a b).e x y =
      (D.compPair b (s.obj a) (s.obj a)).e (j.val a a x) (i.val b (s.obj a) y))
    (a b) (y : (Morita.toQuasiFunctor s).bimodule.cohomology a b) :
    d.barMap.mapCohomology (pin t.map a ⋈ y) = (Morita.toQuasiFunctor i.map).mapCohomology (i := b)
      (i' := s.obj a) y := by
  rw [d.barPairing, Morita.toQuasiFunctor_cohomology]
  obtain ⟨_, _, rfl⟩ := ((Morita.toQuasiFunctor s).bimodule.c a b).surj y
  exact Cochain.cl_congr _ (by rw [pay, j.unit, D.id_comp]; rfl)

private lemma numerR
    (d : Morita.BalancedPairing (B.diagonal.resR s) (Morita.toQuasiFunctor t.map).bimodule
        (D.diagonal.res i.map j.map))
    (pay : ∀ b a x y, (d.pairing b a a).e x y =
      (D.compPair (s.obj a) (s.obj a) b).e (i.val (s.obj a) b x) (j.val a a y))
    (b a) (x : (B.diagonal.resR s).cohomology b a) :
    d.barMap.mapCohomology (x ⋈ (Morita.toQuasiFunctor t.map).mark a) =
      (Morita.toQuasiFunctor i.map).mapCohomology (i := s.obj a) (i' := b) x := by
  rw [d.barPairing, Morita.toQuasiFunctor_cohomology]
  obtain ⟨_, _, rfl⟩ := ((B.diagonal.resR s).c b a).surj x
  exact Cochain.cl_congr _ (by rw [pay, j.unit, D.comp_id]; rfl)

variable [HasOreLocalization] {S : Set (Morita.PolynomialRing P)}

lemma fst (w : s ≫ i.map = t.map ≫ j.map)
    (p : T.PreservedBy U (Morita.toQuasiFunctor s))
    (l : Morita.IsLocalization (T.denominatorImage S) (Morita.toQuasiFunctor t.map))
      (r : Morita.IsLocalization (U.denominatorImage S) (Morita.toQuasiFunctor i.map))
    (d : Morita.BalancedPairing (C.diagonal.resR t.map) (Morita.toQuasiFunctor s).bimodule
        (D.diagonal.res j.map i.map))
    (pay : ∀ a b x y, (d.pairing a a b).e x y =
      (D.compPair b (s.obj a) (s.obj a)).e (j.val a a x) (i.val b (s.obj a) y)) :
    d.barMap.QuasiIso := by
  apply left' (HasOreLocalization.fractions.some.bimoduleFractions l)
  intro a b
  refine Compare.via (image (r.post b (s.obj a))) ?_ ?_ (numerL d pay a b)
  · intro q x
    refine (actL s (.id _) a b (T.cls a q) x).trans ?_
    rw [p a q]; rfl
  · intro q y
    rw [actL j.map i.map a b, commute w p]; rfl

lemma snd (w : s ≫ i.map = t.map ≫ j.map)
    (p : T.PreservedBy U (Morita.toQuasiFunctor s))
    (l : Morita.IsLocalization (T.denominatorImage S) (Morita.toQuasiFunctor t.map))
      (r : Morita.IsLocalization (U.denominatorImage S) (Morita.toQuasiFunctor i.map))
    (d : Morita.BalancedPairing (B.diagonal.resR s) (Morita.toQuasiFunctor t.map).bimodule
        (D.diagonal.res i.map j.map))
    (pay : ∀ b a x y, (d.pairing b a a).e x y =
      (D.compPair (s.obj a) (s.obj a) b).e (i.val (s.obj a) b x) (j.val a a y)) :
    d.barMap.QuasiIso := by
  apply right' (HasOreLocalization.fractions.some.bimoduleFractions l)
  intro b a
  refine Compare.via (image ((HasOreLocalization.fractions.some.bimoduleFractions r).pre
        (s.obj a) b)) ?_ ?_ (numerR d pay b a)
  · intro q x
    rw [actR s (.id _) a b, p a q]; rfl
  · intro q y
    rw [actR j.map i.map a b, commute w p]; rfl

end Compare
end SlotAction.PolynomialAction

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace SlotAction.PolynomialAction
open OAI.CategoryTheory.DG _root_.CategoryTheory Limits OAI.CategoryTheory.DG.DGLocalization
  OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

section Fixed

open OAI.CategoryTheory.DG.GraphBaseChange

private lemma snapMap {A B D : DGCat} {s : A ⟶ B} {i : B ⟶ D} {k : A ⟶ D}
    (h : s ≫ i = k) (a b) :
    (graphMap h).app a b = DGCat.on i rfl (object_eq h a) := by
  cases h; rfl

variable {P I J : Type} {A C : Morita.IndexedCategory I} {B D : Morita.IndexedCategory J}
    {s : A.toCategory ⟶ B.toCategory} {t : FunctorOverHom A C} {i : FunctorOverHom B D}
      {j : FunctorOver C.toCategory D.toCategory s.obj}
    {T : PolynomialAction P A} {U : PolynomialAction P B}

theorem biBC_fixed [HasOreLocalization] [BarBaseChange]
    (w : s ≫ i.map = t.map ≫ j.map) {R : Set (Morita.PolynomialRing P)}
    (p : T.PreservedBy U (Morita.toQuasiFunctor s))
    (l : Morita.IsLocalization (T.denominatorImage R) (Morita.toQuasiFunctor t.map))
    (r : Morita.IsLocalization (U.denominatorImage R) (Morita.toQuasiFunctor i.map)) :
    TwoSidedBeckChevalley s t.map i.map j.map where
  fst := by
    apply (BarBaseChange.test w).mp
    refine Compare.fst w p l r (barBarAugmentation w) ?_
    intro a b x y
    rw [barBarAugmentation_pairing, snapMap]; rfl
  snd := by
    apply (BarBaseChange.test w.symm).mp
    refine Compare.snd w p l r (barBarAugmentation w.symm) ?_
    intro b a x y
    rw [barBarAugmentation_pairing, snapMap]; rfl

end Fixed

section Bottom

variable {A B C D : DGCat} {s : A ⟶ B} {t : A ⟶ C} {i : B ⟶ D} {j : C ⟶ D}

/-- Bottom after relabeling both vertical targets. -/
private abbrev bottom (w : s ≫ i = t ≫ j) :=
  slice (A := Morita.IndexedCategory.ofCategory C) (B := Morita.IndexedCategory.ofCategory D) j
    t.obj i.obj s.obj
    (DGCat.obj_congr w.symm)

private abbrev pick (t : A ⟶ C) :
    ((Morita.IndexedCategory.ofCategory C).restrict t.obj).toCategory ⟶ C :=
  (Morita.IndexedCategory.ofCategory C).inclusionFunctor t.obj

private abbrev middle (t : A ⟶ C) :=
  DGLocalization.relabel (A := Morita.IndexedCategory.ofCategory A) t

private lemma bottom_comm (w : s ≫ i = t ≫ j) :
    s ≫ (middle i).map = (middle t).map ≫ (bottom w).map := by
  refine DGCat.hom_ext (fun _ => rfl) ?_
  intro a a'
  exact (DGCat.on_congr w (a := a) (b := a') rfl rfl _ _).trans
    (DGCat.on_comp t j rfl rfl (DGCat.obj_congr w.symm a) (DGCat.obj_congr w.symm a')).symm

private lemma picked (ht : DGCat.SplitGenerates t) : DGCat.MoritaEquivalence (pick t) :=
  ⟨fun _ _ => CochainMap.quasiIso_id _, ht⟩

private lemma bottom_bc (w : s ≫ i = t ≫ j)
    (ht : DGCat.SplitGenerates t) (hi : DGCat.SplitGenerates i)
    (sq : TwoSidedBeckChevalley s (middle t).map (middle i).map (bottom w).map) :
    TwoSidedBeckChevalley s t i j := by
  have a : DGCat.MoritaEquivalence (𝟙 A) := WeakEq.id A
  have b : DGCat.MoritaEquivalence (𝟙 B) := WeakEq.id B
  have c := picked ht
  have d := picked hi
  have e : (bottom w).map ≫ pick i = pick t ≫ j := slice_comm ..
  exact ⟨(BeckChevalley.morita_iff sq.fst.sq ⟨w⟩ a b c d rfl rfl rfl e).mp sq.fst,
         (BeckChevalley.morita_iff sq.snd.sq ⟨w.symm⟩ a c b d rfl rfl e rfl).mp sq.snd⟩

end Bottom

variable [HasOreLocalization] [HasCofFactorization DGCat] [HasColimitsOfSize.{0, 0} DGCat]
  [CofCategory DGCat] [LeftProper DGCat] [HasDGLocalization]
  {P : Type}

theorem biBC [BarBaseChange] {A B C D : DGCat} {s : A ⟶ B} {t : A ⟶ C}
    {i : B ⟶ D} {j : C ⟶ D}
    {T : PolynomialAction P (Morita.IndexedCategory.ofCategory A)}
      {U : PolynomialAction P (Morita.IndexedCategory.ofCategory B)}
    (w : s ≫ i = t ≫ j)
    (h : T.AlmostCentral) (k : U.AlmostCentral)
    (p : T.PreservedBy U (Morita.toQuasiFunctor s)) (R : Submonoid (Morita.PolynomialRing P))
    (l : Localizes (T.denominators R) (ho t))
    (r : Localizes (U.denominators R) (ho i)) :
    TwoSidedBeckChevalley s t i j := by
  obtain ⟨ht, lt⟩ := (h.localizes_iff R t).mp l
  obtain ⟨hi, li⟩ := (k.localizes_iff R i).mp r
  exact bottom_bc w ht hi (biBC_fixed (bottom_comm w) p lt li)

open MonoidalCategory OAI.CategoryTheory.BigradedDG.Morita.DGAlgebra

omit [HasCofFactorization DGCat] [HasColimitsOfSize.{0, 0} DGCat] [CofCategory DGCat]
  [LeftProper DGCat] [HasDGLocalization] in
private theorem baseChange_fixed {A B C D : Morita.DGAlgebra} {s : A ⟶ B} {t : A ⟶ C}
    {i : B ⟶ D} {j : C ⟶ D} {T : PolynomialAction P A} {U : PolynomialAction P B}
    (w : s ≫ i = t ≫ j) {R : Set (Morita.PolynomialRing P)}
    (p : T.PreservedBy U (Morita.toQuasiFunctor s))
    (l : Morita.IsLocalization (T.denominatorImage R) (Morita.toQuasiFunctor t))
    (r : Morita.IsLocalization (U.denominatorImage R) (Morita.toQuasiFunctor i)) :
    DerivedBimodule.TwoSidedBaseChange w := by
  let t' : FunctorOverHom A C := FunctorOver.of t
  let i' : FunctorOverHom B D := FunctorOver.of i
  let j' : FunctorOverHom C D := FunctorOver.of j
  exact ⟨Compare.fst (t := t') (i := i') (j := j') w p l r
           (DerivedBimodule.barAugmentation w) (by intros; rfl),
         Compare.snd (t := t') (i := i') (j := j') w p l r
           (DerivedBimodule.barAugmentation w.symm) (by intros; rfl)⟩

theorem AlmostCentral.end_loc {A B : Under (𝟙_ DGCat)} {s : A ⟶ B}
    {T : PolynomialAction P (Morita.IndexedCategory.ofCategory A.right)}
    (h : T.AlmostCentral) (R : Submonoid (Morita.PolynomialRing P))
    (l : Localizes (T.denominators R) (ho s.right)) :
    Morita.IsLocalization ((T.sub (fun _ : Unit => marker A)).denominatorImage R)
      (Morita.toQuasiFunctor (endAlg.map s)) :=
  sub_loc ((h.localizes_iff R _).mp l).2
    (fun _ : Unit => marker A) (fun _ => marker B) (fun _ => maps_marker s)

/-- At any aligned points. Just the end-algebra square needs to commute. -/
theorem baseChange {A B C D : Under (𝟙_ DGCat)}
    {s : A ⟶ B} {t : A ⟶ C} {i : B ⟶ D} {j : C ⟶ D}
    {T : PolynomialAction P (Morita.IndexedCategory.ofCategory A.right)}
      {U : PolynomialAction P (Morita.IndexedCategory.ofCategory B.right)}
    (w : endAlg.map s ≫ endAlg.map i = endAlg.map t ≫ endAlg.map j)
    (h : T.AlmostCentral) (k : U.AlmostCentral)
    (p : T.PreservedBy U (Morita.toQuasiFunctor s.right)) (R : Submonoid (Morita.PolynomialRing P))
    (l : Localizes (T.denominators R) (ho t.right))
    (r : Localizes (U.denominators R) (ho i.right)) :
    DerivedBimodule.TwoSidedBaseChange w :=
  baseChange_fixed w (p.sub (fun _ : Unit => marker A)
    (fun _ => marker B) (fun _ => ()) (fun _ => maps_marker s))
    (h.end_loc R l) (k.end_loc R r)

end SlotAction.PolynomialAction

end

end

end OAI.Geometry.ExoticSphere

/-! ## Basechange through `DiagramLocalization` -/

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 50000

open OAI.CategoryTheory.DG _root_.CategoryTheory Category Limits

namespace CategoryTheory.DG.BeckChevalley

lemma of_postcomp_qff {A X Y Z Z' : DG.DGCat} {s : A ⟶ X} {t : A ⟶ Y}
    {u : X ⟶ Z} {v : Y ⟶ Z} {z : Z ⟶ Z'} (w : CommSq s t u v)
    (h : BeckChevalley s t (u ≫ z) (v ≫ z)) (e : DGCat.QuasiFullyFaithful z) :
    BeckChevalley s t u v := by
  have k := (id_horiz u).vert ((diag_qff_iff z).mpr e)
  rw [comp_id] at k
  have := DGModule.derivedRestrict_equiv_iso (𝟙 X)
  apply cancel_right w k
  rwa [comp_id]

end CategoryTheory.DG.BeckChevalley

namespace Geometry.ExoticSphere.SlotAction
namespace GluingSquare

variable (X : SplitDiagram (TermContext Color) DGCat) (b : Bool)

abbrev expandedEast :=
  (toExpandedDiagram X).app Bands.ctx ≫ fromSlots (expandedDiagram X) b

lemma expandedEast_show :
    expandedEast X b ≫ (showExpandedDiagram X).app (Ambient b).ctx = fromSlots X b := by
  rw [expandedEast, assoc, (showExpandedDiagram X).natural_totalMap]
  exact burst.inverse_incl_assoc ..

lemma vertexInput_square :
    toSlots X b ≫ expandedEast X b = toVertices X b ≫ assembleVertices X b := by
  change _ = _ ≫ (toExpandedDiagram X).app (Vertices b).ctx ≫ fromVertices (expandedDiagram X) b
  rw [expandedEast, toSlots_signedColor, toVertices_signedColor,
    (toExpandedDiagram X).natural_totalMap_assoc, (toExpandedDiagram X).natural_totalMap_assoc,
    ← toSlots_signedColor, ← toVertices_signedColor, square]

lemma vertexInput_bc
    (h : TwoSidedBeckChevalley (toSlots X b) (toVertices X b) (fromSlots X b) (fromVertices X b)) :
    TwoSidedBeckChevalley (toSlots X b) (toVertices X b) (expandedEast X b)
      (assembleVertices X b) := by
  have ff : DGCat.QuasiFullyFaithful ((showExpandedDiagram X).app (Ambient b).ctx) :=
    DGCat.qff_inducedInclusion _
  constructor
  · refine BeckChevalley.of_postcomp_qff ⟨vertexInput_square X b⟩ ?_ ff
    rw [assembleVertices_show, expandedEast_show]
    exact h.fst
  · refine BeckChevalley.of_postcomp_qff ⟨(vertexInput_square X b).symm⟩ ?_ ff
    rw [assembleVertices_show, expandedEast_show]
    exact h.snd

end GluingSquare
open GluingSquare

namespace DiagramLocalization
variable {X : SplitDiagram (TermContext Color) DGCat} {S : GluingSquare.Denominators X}
  (p : DiagramLocalization X S) (b : Bool)

lemma localizeVertices_west :
    toVertices X b ≫ p.localizeVertices.app (Vertices b).ctx = p.localizeVertices.app
      (Incidences b).ctx ≫ toVertices p.V b := by
  rw [toVertices_signedColor, toVertices_signedColor, p.localizeVertices.natural_totalMap]

lemma localizeVertices_north :
    toSlots X b ≫ p.localizeVertices.app Bands.ctx = p.localizeVertices.app (Incidences b).ctx ≫
      toSlots p.V b := by
  rw [toSlots_signedColor, toSlots_signedColor, p.localizeVertices.natural_totalMap]

lemma localizeVertices_eastbud :
    expandedEast X b ≫ p.f.app (Ambient b).ctx = p.localizeVertices.app Bands.ctx ≫
      fromSlots p.V b := by
  rw [expandedEast, assoc, p.f.natural_totalMap, ← assoc]
  rfl

lemma bc_of_cube [BarGluing.HasBarGluing]
    (hraw : TwoSidedBeckChevalley (toSlots X b) (toVertices X b) (fromSlots X b) (fromVertices X b))
    (hn : TwoSidedBeckChevalley (toSlots X b) (p.localizeVertices.app (Incidences b).ctx)
        (p.localizeVertices.app Bands.ctx) (toSlots p.V b))
    (hs : TwoSidedBeckChevalley (assembleVertices X b) (p.localizeVertices.app (Vertices b).ctx)
        (p.f.app (Ambient b).ctx) (fromVertices p.V b)) :
    TwoSidedBeckChevalley (toSlots p.V b) (toVertices p.V b) (fromSlots p.V b)
      (fromVertices p.V b) := by
  have h := (vertexInput_bc X b hraw).vert hs
  rw [localizeVertices_west, localizeVertices_eastbud] at h
  have d : DGCat.SplitGenerates (p.localizeVertices.app Bands.ctx) := by
    apply DGCat.EssSurjH₀.splitGenerates
    intro y; obtain ⟨x, rfl⟩ := (p.bij_signedColor Bands.ctx).surjective y
    exact ⟨x, .refl _ _⟩
  exact ⟨BarGluing.HasBarGluing.cancel_vert hn.fst ⟨square ..⟩ h.fst d,
    BarGluing.HasBarGluing.cancel_horiz hn.snd ⟨(square ..).symm⟩ h.snd d⟩

variable [HasOreLocalization] [HasCofFactorization DGCat] [HasColimitsOfSize.{0, 0} DGCat]
  [CofCategory DGCat] [LeftProper DGCat] [HasDGLocalization]
  {s : VacuumCharge (signedColor X) bandContext}
  (p : DiagramLocalization X s.denominators)
  (pow : s.LocalizationConditions) (st : s.TurnInvariant)
    (d : CategoryTheory.BigradedDG.Morita.FractionCalculus)

include pow st d in
lemma bc_north [BarBaseChange] :
    TwoSidedBeckChevalley (toSlots X b) (p.localizeVertices.app (Incidences b).ctx)
      (p.localizeVertices.app Bands.ctx) (toSlots p.V b) :=
  PolynomialAction.biBC (p.localizeVertices_north b) (s.exactA b).almostCentral
    (s.exactT b).almostCentral
    (by rw [toSlots_signedColor]; exact s.preserves_north b st)
    _ (p.locA pow d b) (p.locT pow d b)

open OAI.CategoryTheory.BigradedDG.Morita.DGAlgebra

attribute [local instance] LinearGrammar.hasInitialNullary

abbrev localizeRoots := (vertexRoots X).map (vertexRoots p.V) p.localizeVertices

omit [HasOreLocalization] [HasCofFactorization DGCat] [HasColimitsOfSize.{0, 0} DGCat]
  [CofCategory DGCat] [LeftProper DGCat] [HasDGLocalization] in
private lemma base_transfer {A B C D : CategoryTheory.BigradedDG.Morita.DGAlgebra} {s : A ⟶ B}
    {t : C ⟶ D}
    {i i' : A ⟶ C} {j j' : B ⟶ D}
    (a : i = i') (b : j = j')
    (good : ∀ h : s ≫ j' = i' ≫ t, DerivedBimodule.TwoSidedBaseChange h) :
    ∀ h : s ≫ j = i ≫ t, DerivedBimodule.TwoSidedBaseChange h := by subst i j; exact good

include pow st d in
lemma localizeVacuum_north :
    DerivedBimodule.TwoSidedBaseChange (p.localizeVacuum.natural_totalMap (Incidences' b) Bands'
        (total_incidenceToSlots b)) := by
  refine base_transfer (p.localizeVacuum_signedColor (Incidences b).ctx)
    (p.localizeVacuum_signedColor Bands.ctx) ?_ _
  intro h
  refine PolynomialAction.baseChange (s := toSlots X.contextPoints.pointed b)
    (t := p.localizeRoots.app (Incidences b).ctx)
    (i := p.localizeRoots.app Bands.ctx)
    (j := toSlots p.V.contextPoints.pointed b)
    h (s.exactA b).almostCentral (s.exactT b).almostCentral
    ?_
    _ (p.locA pow d b) (p.locT pow d b)
  have N : (toSlots X.contextPoints.pointed b).right = toSlots X b := rfl
  rw [N]
  rw [toSlots_signedColor]; exact s.preserves_north b st

include pow d in
lemma localizeVacuum_west :
    CategoryTheory.BigradedDG.Morita.IsLocalization
      (((s.vertexAction b).sub (fun _ : Unit => X.distinguishedObj
            (Vertices' b).ctx)).denominatorImage (Incidence.vertexDenominators b))
      (CategoryTheory.BigradedDG.Morita.toQuasiFunctor (p.localizeVacuum.app
            (Vertices' b).ctx)) := by
  erw [p.localizeVacuum_signedColor (Vertices b).ctx]
  exact (s.exactL b).almostCentral.end_loc (s := p.localizeRoots.app (Vertices b).ctx) _
    (p.locL pow d b)

end DiagramLocalization
end Geometry.ExoticSphere.SlotAction

end

end OAI
