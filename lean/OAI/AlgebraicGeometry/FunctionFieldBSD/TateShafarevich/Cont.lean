module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.AGp
public import OAI.NumberTheory.Transcendence.Geo.Topos.AbCohom
public import OAI.NumberTheory.Transcendence.Deep.Et.Continuity
public import OAI.NumberTheory.Transcendence.Geo.Limit.BasicFacts
import OAI.NumberTheory.Transcendence.Geo.Topos.SchemeApprox

/-!
# Continuity for cohomology of represented étale abelian sheaves

We apply site continuity, including a proof of the necessary stalk condition
using étale spreading. Works over any good tower.
-/

open _root_.AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace OAI.NumberTheory.Transcendence.AGp

open Spread OverPoint

variable {I : Type} [Preorder I] [OrderTop I] [Stages I]
variable [BasicFacts.{0}] (X : Tower I) [X.Good]
variable (x : (X.obj ⊤).GeomPt) {S P : Scheme.{0}}


private abbrev fiber (i : I) := x.push (X.map (i := i) le_top)

private lemma loc_descent {i : I} (hi : i ≠ ⊤)
    (u : P ⟶ X.obj i) [LocallyOfFinitePresentation u]
    (a : x.loc ⟶ P) (ha : a ≫ u = x.locMap ≫ X.map le_top) :
    ∃ (j : I) (_ : j ≠ ⊤) (h : i ≤ j) (b : (fiber X x j).loc ⟶ P),
      b ≫ u = (fiber X x j).locMap ≫ X.map h ∧ x.mapLoc (X.map le_top) ≫ b = a := by
  obtain ⟨U,t,b,hb,rfl⟩ := x.span_descend u _ _ ha
  obtain ⟨W,t,c,hc,hc',_⟩ : ∃ (W : (X.obj ⊤).EtChart) (t' : x.Lift W.hom) (c : _),
      c ≫ u = W.hom ≫ X.map le_top ∧ t'.span ≫ c = t.span ≫ b ∧ IsFP W.hom := by
    obtain ⟨k,l,rfl⟩ := x.locChart_factor t
    exact ⟨x.locChart k,x.locLiftAt k,l.left ≫ b, by rw [Category.assoc,hb,l.w_assoc],
      by rw [span_res, Category.assoc], {}⟩
  obtain ⟨j,hj,h,V,v,g,d,_,_,sq,e,rfl⟩ :=
    (X.descends_square_stage @Etale hi u W.hom inferInstance c hc).exists_stage
  refine ⟨j,hj,h,(t.map sq.toCommSq).span ≫ d, ?_, ?_⟩
  · rw [Category.assoc,e,Lift.span_fac_assoc]
  · rw [span_map_assoc,hc']


section
omit [Stages I] [BasicFacts] [X.Good]

private lemma push_fiber {i j : I} (h : i ≤ j) :
    (fiber X x j).push (X.map h) = fiber X x i := by rw [fiber, fiber, ← push_comp, X.map_comp]

private abbrev stepLoc {i j : I} (h : i ≤ j) :=
  (fiber X x j).mapLocTo (X.map h) _ (push_fiber X x h)

private lemma stepLoc_proj {i j : I} (h : i ≤ j) :
    x.mapLoc (X.map le_top) ≫ stepLoc X x h = x.mapLoc (X.map le_top) := by
  refine x.ext_loc (fiber X x i).locMap ?_ ?_
  · simp only [Category.assoc, stepLoc, mapLocTo_locMap, fiber, mapLoc_locMap_assoc,
      mapLoc_locMap, Tower.map_comp]
  · rw [← push_eq_iff, push_comp, push_mapLoc, push_mapLoc, push_mapLocTo]

end

private lemma loc_descends {V : Scheme.{0}} (π : P ⟶ S) [LocallyOfFinitePresentation π]
    {i : I} (hi : i ≠ ⊤) (q : V ⟶ X.obj i) [Etale q]
    (t : (fiber X x i).loc ⟶ V) (ht : t ≫ q = (fiber X x i).locMap)
    (s : V ⟶ S) (a : x.loc ⟶ P)
    (ha : a ≫ π = x.mapLoc (X.map le_top) ≫ t ≫ s) :
    ∃ (j : I) (_ : j ≠ ⊤) (h : i ≤ j) (b : (fiber X x j).loc ⟶ P),
      b ≫ π = stepLoc X x h ≫ t ≫ s ∧ x.mapLoc (X.map le_top) ≫ b = a := by
  rw [← Category.assoc] at ha
  obtain ⟨j,hj,h,b,e,l⟩ := loc_descent X x hi (pullback.snd π s ≫ q)
    (pullback.lift _ _ ha) (by rw [pullback.lift_snd_assoc, Category.assoc, ht, mapLoc_locMap])
  refine ⟨j,hj,h,b ≫ pullback.fst π s, ?_, by rw [← Category.assoc,l,pullback.lift_fst]⟩
  have r : b ≫ pullback.snd π s = stepLoc X x h ≫ t := by
    refine (fiber X x j).ext_loc q ?_ ?_
    · rw [Category.assoc,e, Category.assoc, ht, mapLocTo_locMap]
    · rw [← locPt_mapLoc x, Category.assoc, ← Category.assoc _ b, l,
        Category.assoc, pullback.lift_snd, ← Category.assoc _ (stepLoc ..), stepLoc_proj]
  rw [Category.assoc,pullback.condition,← Category.assoc,r,Category.assoc]

variable [IsLocallyNoetherian S] (A : AGp S)

omit [IsLocallyNoetherian S] [BasicFacts] in
private lemma val_zero {Y : Scheme.{0}} (y : Y.GeomPt) (s : Y ⟶ S) :
    (0 : A.pt (s.pt y.locPoint)).val.hom = y.locMap ≫ s ≫ (0 : OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods.Sec A (𝟙 _)).hom := by
  rw [← Category.assoc]
  exact congrArg (fun a : A.pt _ => a.val.hom) (map_zero (OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods.Sec.atPt (s.pt y.locPoint)
    (Scheme.pt.ext (Category.comp_id _)))).symm

variable (s : ∀ i, X.obj i ⟶ S)
variable (nat : ∀ ⦃i j⦄ (h : i ≤ j), X.map h ≫ s i = s j)
include nat

private lemma hit (a : A.pt ((s ⊤).pt x.locPoint)) :
    ∃ (j : I) (_ : j ≠ ⊤) (b : A.pt ((s j).pt (fiber X x j).locPoint)),
      x.mapLoc (X.map le_top) ≫ b.val.hom = a.val.hom := by
  obtain ⟨i,hi⟩ := exists_stage I
  obtain ⟨j,hj,h,b,e,l⟩ := loc_descends X x A.alg.π hi (𝟙 _) _ (Category.comp_id _)
    (s i) a.val.hom (by rw [mapLoc_locMap_assoc,nat]; exact congrArg Scheme.pt.hom a.property)
  rw [mapLocTo_locMap_assoc,nat] at e
  exact ⟨j,hj,A.mkPt ⟨b⟩ (Scheme.pt.ext e),l⟩

private lemma collapse {i : I} (hi : i ≠ ⊤)
    (a : A.pt ((s i).pt (fiber X x i).locPoint))
    (e : x.mapLoc (X.map le_top) ≫ a.val.hom = (0 : A.pt ((s ⊤).pt x.locPoint)).val.hom) :
    ∃ (j : I) (_ : j ≠ ⊤) (h : i ≤ j),
      stepLoc X x h ≫ a.val.hom = (0 : A.pt ((s j).pt (fiber X x j).locPoint)).val.hom := by
  let z := (0 : OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods.Sec A (𝟙 _)).hom
  have hz : z ≫ A.alg.π = 𝟙 _ := OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods.Sec.over _
  have : LocallyOfFiniteType (z ≫ A.alg.π) := hz ▸ inferInstanceAs (LocallyOfFiniteType (𝟙 S))
  have := locallyOfFiniteType_of_comp z A.alg.π
  have := LocallyOfFiniteType.isLocallyNoetherian A.alg.π
  obtain ⟨U,t,b,r,l⟩ := (fiber X x i).span_descend A.alg.π (s i) a.val.hom (congrArg Scheme.pt.hom a.property)
  rw [← l, val_zero, ← Category.assoc _ (s _)] at e
  obtain ⟨j,hj,h,c,m,-⟩ := loc_descends X x z hi U.hom _ t.span_fac b _ e.symm
  have g := congrArg (· ≫ A.alg.π) m
  simp only [Category.assoc,hz,Category.comp_id,r,Lift.span_fac_assoc,stepLoc,
    mapLocTo_locMap_assoc,nat] at g
  refine ⟨j,hj,h,?_⟩
  rw [← l, ← m,g,val_zero,Category.assoc]

omit nat [BasicFacts] in
private lemma app_val {Y Z : Scheme.{0}} {u : Y ⟶ S} {v : Z ⟶ S}
    (f : Y ⟶ Z) (e : f ≫ v = u) {y : Y.GeomPt} {z : Z.GeomPt}
    (h : y.push f = z) {n : ℤ} (a : (((A.et v).single 0).stalk z).E n) :
    (Cx.single.val ((((A.etPull f e).single 0).appAt h).f n a)).val.hom =
      y.mapLocTo f z h ≫ (Cx.single.val a).val.hom := by
  subst z
  rw [mapLocTo_rfl, ← spMap_mapO]
  rfl

omit nat [BasicFacts] in
private lemma pullEq {Y Z : Scheme.{0}} {u : Y ⟶ S} {v : Z ⟶ S}
    {f g : Y ⟶ Z} (eq : f = g) {a : f ≫ v = u} {b : g ≫ v = u} :
    A.etPull f a = A.etPull g b := by subst g; rfl

@[implicit_reducible]
private def sys : SiteTower.Sys X.et where
  obj i := (A.et (s i)).single 0
  tip := (A.et (s ⊤)).single 0
  step' h := ((A.etPull _ (nat h)).single 0).hom
  proj' _ := ((A.etPull _ (nat le_top)).single 0).hom
  step_refl' i := congrArg (AbSh.Arrow.single 0)
    ((pullEq A (X.map_refl i.val)).trans A.etPull_id)
  step_trans' h k := congrArg (AbSh.Arrow.single 0)
    ((A.etPull_comp _ (nat h) _ (nat k)).trans (pullEq A (X.map_comp ..))).symm
  step_proj' h := congrArg (AbSh.Arrow.single 0)
    ((A.etPull_comp _ (nat h) _ (nat le_top)).trans (pullEq A (X.map_comp ..)))

private lemma stalks : (sys X A s nat).OnStalks := by
  intro x
  let F := sys X A s nat
  refine Cx.IsEColim.isHColim fun n => IsDirectLimit.of_add
    (fun i => Cx.Hom.congr_f (F.stalkStep_refl x i))
    (fun h k => Cx.Hom.congr_f (F.stalkStep_trans x h k))
    (fun h => Cx.Hom.congr_f (F.stalk_comm x h))
    ?_ ?_

  · intro z
    obtain ⟨i,hi,b,e⟩ := hit X x A s nat (Cx.single.val z)
    by_cases h : n = 0
    · subst n
      exact ⟨⟨i,hi⟩, Cx.single.mk 0 b, Cx.single.ext (pt.ext (Scheme.pt.ext
        ((app_val A _ (nat le_top) rfl _).trans e)))⟩
    · exact ⟨⟨i,hi⟩, 0, (Cx.single.subsingleton h).elim ..⟩
  · intro i a e
    obtain ⟨j,hj,h,u⟩ := collapse X x A s nat i.property (Cx.single.val a)
      ((app_val A _ (nat le_top) rfl a).symm.trans
        (congrArg (fun b => (Cx.single.val b).val.hom) e))
    exact ⟨⟨j,hj⟩,h,Cx.single.ext (pt.ext (Scheme.pt.ext
      ((app_val A _ (nat h) (push_fiber X x h) a).trans u)))⟩


/-- Continuity for étale cohomology of a represented abelian sheaf. -/
public theorem et_continuous [EtCoherence] [SiteTower.Continuity.{1,1,0,0,0}]
    (n : ℤ) :
    IsDirectLimit.Add (fun ⦃i j : Stage I⦄ h => (A.etPull _ (nat (i := i) (j := j) h)).H n)
      (fun i => (A.etPull _ (nat (i := i.val) le_top)).H n) :=
  X.continuous_et (sys X A s nat) 0 ⟨fun _ => AbSh.single.isGE _ _, AbSh.single.isGE _ _⟩
    (stalks X A s nat) n

end OAI.NumberTheory.Transcendence.AGp
