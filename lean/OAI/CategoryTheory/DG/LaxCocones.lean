import OAI.CategoryTheory.DG.Chains.Cofibrations
import OAI.CategoryTheory.DG.DerivedLocalization
import OAI.CategoryTheory.DG.Descent.PathObject
import OAI.CategoryTheory.DG.ProjectiveCofibrations

/-!
We rectify a lax cocone by lifting its legs through the DG path object.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory OAI.Algebra.BigradedComplex BigradedDG

set_option backward.isDefEq.respectTransparency false

/-!
## Rectifying cones

A cone under a free diagram with natural transition equivalences can be strictified, with a
loose path comparison.
-/

open Descent Descent.Path Limits

namespace DGGrothendieck

variable {I : Type} [SmallCategory I] {X : I ⥤ DG.DGCat} {A : DG.DGCat}

def Lax.strong (L : Lax X A) : Prop :=
  ∀ ⦃i j : I⦄ ⦃a : i ⟶ j⦄ ⦃x y⦄ (h : ObjEq (X.map a) x y), HomotopyEquiv (L.component h)

namespace Lax

variable (L : Lax X A)

structure PullbackCone (i : I) (D : DG.DGCat) where
  base : D ⟶ X.obj i
  cone : D ⟶ Path A
  eqn : cone ≫ dst = base ≫ L.leg i

variable {L} {i j k : I} {D E : DG.DGCat}

theorem PullbackCone.ext {t t' : L.PullbackCone i D}
    (h : t.base = t'.base) (e : t.cone = t'.cone) : t = t' := by
  cases t; cases t'; cases h; cases e; rfl

abbrev PullbackCone.pre (t : L.PullbackCone i D) (f : E ⟶ D) : L.PullbackCone i E :=
  ⟨f ≫ t.base, f ≫ t.cone, by rw [Category.assoc, t.eqn, Category.assoc]⟩

structure LiftRelation (a : i ⟶ j) (s : L.PullbackCone i D) (t : L.PullbackCone j D) : Prop where
  eqn : s.base ≫ X.map a = t.base
  moves : LiftsOverTarget s.eqn t.eqn (fun z => L.component (compObjEq eqn z))

theorem LiftRelation.id (s : L.PullbackCone i D) : LiftRelation (𝟙 i) s s where
  eqn := by rw [X.map_id,Category.comp_id]
  moves := by
    change LiftsOverTarget s.eqn s.eqn (fun z => L.component (DGGrothendieck.id_objEq X
          (s.base.obj z)))
    rw [funext (fun z => L.id_objEq (s.base.obj z))]
    exact LiftsOverTarget.unit _

variable {a : i ⟶ j} {b : j ⟶ k}
variable {s : L.PullbackCone i D} {t : L.PullbackCone j D} {u : L.PullbackCone k D}

theorem LiftRelation.then (h : LiftRelation a s t) (g : LiftRelation b t u) :
    LiftRelation (a ≫ b) s u where
  eqn := by rw [X.map_comp,← Category.assoc,h.eqn,g.eqn]
  moves := by
    change LiftsOverTarget s.eqn u.eqn (fun z => L.component (DGGrothendieck.comp_objEq X
          (compObjEq h.eqn z) (compObjEq g.eqn z)))
    rw [← funext (fun z => L.comp_objEq (compObjEq h.eqn z) (compObjEq g.eqn z))]
    exact h.moves.then g.moves

theorem LiftRelation.pre (h : LiftRelation a s t) (f : E ⟶ D) :
    LiftRelation a (s.pre f) (t.pre f) where
  eqn := by change (f ≫ _) ≫ _ = f ≫ _; rw [Category.assoc,h.eqn]
  moves := h.moves.pre f

theorem LiftRelation.uniq {t' : L.PullbackCone j D} (h : LiftRelation a s t)
    (g : LiftRelation a s t') :
    t = t' := by
  have e := h.eqn.symm.trans g.eqn
  rcases t with ⟨b, F, w⟩; rcases t' with ⟨b', F', w'⟩
  change b = b' at e
  cases e
  exact PullbackCone.ext rfl (h.moves.uniq g.moves)

theorem liftRelation (hL : L.strong) (a : i ⟶ j) (s : L.PullbackCone i D) :
    ∃ t, LiftRelation a s t := by
  have h : Natural (s.base ≫ L.leg i) ((s.base ≫ X.map a) ≫ L.leg j)
      (fun z => L.component (refl (X.map a) (s.base.obj z))) :=
    fun {_ _} f => L.nat _ _ (s.base.map _ _ f)
  obtain ⟨F, e, m⟩ := LiftsOverTarget.exists_lift s.eqn _ h (fun _ => hL _)
  exact ⟨⟨_, F, e⟩, rfl, m⟩

section

variable [HasPullbacks DG.DGCat]

abbrev PathPullback (L : Lax X A) (i : I) := pullback (L.leg i) dst

abbrev universalCone (L : Lax X A) (i : I) : L.PullbackCone i (L.PathPullback i) :=
  ⟨pullback.fst _ _, pullback.snd _ _, pullback.condition.symm⟩

theorem universalCone_rep (t : L.PullbackCone i D) :
    ∃ f : D ⟶ L.PathPullback i, (L.universalCone i).pre f = t :=
  ⟨pullback.lift _ _ t.eqn.symm,
    PullbackCone.ext (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)⟩

theorem universalCone_ext {f g : D ⟶ L.PathPullback i}
    (h : (L.universalCone i).pre f = (L.universalCone i).pre g) : f = g :=
  pullback.hom_ext (congrArg PullbackCone.base h) (congrArg PullbackCone.cone h)

variable (hL : L.strong)
include hL

theorem liftMap_exists (a : i ⟶ j) :
    ∃ f : L.PathPullback i ⟶ L.PathPullback j, LiftRelation a (L.universalCone i)
      ((L.universalCone j).pre f) := by
  obtain ⟨t, ht⟩ := liftRelation hL a (L.universalCone i)
  obtain ⟨f, rfl⟩ := universalCone_rep t
  exact ⟨f, ht⟩

def pullbackDiagram : I ⥤ DG.DGCat where
  obj := L.PathPullback
  map a := (liftMap_exists hL a).choose
  map_id i := universalCone_ext
    ((liftMap_exists hL (𝟙 i)).choose_spec.uniq (LiftRelation.id _))
  map_comp a b := universalCone_ext
    ((liftMap_exists hL _).choose_spec.uniq
      ((liftMap_exists hL a).choose_spec.then ((liftMap_exists hL b).choose_spec.pre _)))

abbrev augmentation : pullbackDiagram hL ⟶ X where
  app i := (L.universalCone i).base
  naturality _ _ a := (liftMap_exists hL a).choose_spec.eqn.symm

variable [HasCofFactorization DG.DGCat] [HasColimitsOfSize.{0, 0} DG.DGCat]

theorem pullbackDiagram_sec (hX : Cofibrant X) (hd : trivialFib DG.DGCat (dst (A := A))) :
    ∃ s : X ⟶ pullbackDiagram hL, s ≫ augmentation hL = 𝟙 X := by
  have h : (trivialFib DG.DGCat).IsStableUnderBaseChange := by
    rw [← MorphismProperty.rlp_eq_of_wfs (cof DG.DGCat) (trivialFib DG.DGCat)]
    infer_instance
  have lift := hX (augmentation hL) ((trivialFib_iff_app _).mpr (fun _ =>
    MorphismProperty.pullback_fst _ _ hd))
  let sq : CommSq (initial.to _) (initial.to X) (augmentation hL) (𝟙 X) :=
    ⟨initial.hom_ext ..⟩
  exact ⟨sq.lift, sq.fac_right⟩

theorem pullbackDiagram_tags (hX : Cofibrant X) (hd : trivialFib DG.DGCat (dst (A := A))) :
    ∃ ts : ∀ i, L.PullbackCone i (X.obj i),
      (∀ i, (ts i).base = 𝟙 _) ∧
      ∀ {i j : I} (a : i ⟶ j), LiftRelation a (ts i) ((ts j).pre (X.map a)) := by
  obtain ⟨s, e⟩ := pullbackDiagram_sec hL hX hd
  refine ⟨fun i => (L.universalCone i).pre (s.app i), NatTrans.congr_app e, ?_⟩
  intro i j a
  change LiftRelation a _ ((L.universalCone j).pre (X.map a ≫ s.app j))
  rw [s.naturality]
  exact (liftMap_exists hL a).choose_spec.pre (s.app i)

end

structure PathLift (L : Lax X A) where
  leg (i : I) : X.obj i ⟶ Path A
  eqn (i : I) : leg i ≫ dst = L.leg i
  liftRelation {i j : I} (a : i ⟶ j) :
    LiftsOverTarget (eqn i) (show (X.map a ≫ leg j) ≫ dst = X.map a ≫ L.leg j
      by rw [Category.assoc,eqn]) (fun z => L.component (refl (X.map a) z))

theorem pathLift [HasPullbacks DG.DGCat] [HasCofFactorization DG.DGCat]
    [HasColimitsOfSize.{0, 0} DG.DGCat]
    (hL : L.strong) (hX : Cofibrant X) (hd : trivialFib DG.DGCat (dst (A := A))) :
    Nonempty (PathLift L) := by
  obtain ⟨ts, ht, h⟩ := pullbackDiagram_tags hL hX hd
  have w (i) : (ts i).cone ≫ dst = L.leg i := by
    rw [(ts i).eqn, ht, Category.id_comp]
  let norm (i) : L.PullbackCone i (X.obj i) :=
    ⟨𝟙 _, (ts i).cone, by rw [w, Category.id_comp]⟩
  have e : ts = norm := funext (fun i => PullbackCone.ext (ht i) rfl)
  rw [e] at h
  exact ⟨⟨fun i => (ts i).cone, w, fun a => (h a).moves⟩⟩

namespace PathLift

variable (P : PathLift L)
variable {x x' : (X.obj i).Obj} {y y' : (X.obj j).Obj}

def liftedComponent (h : ObjEq (X.map a) x y) :
    homComplex (Path A) ((P.leg i).obj x) ((P.leg j).obj y) :=
  h ▸ (P.liftRelation a).choose x

theorem verticalCycle (h : ObjEq (X.map a) x y) :
    VerticalCycle (P.liftedComponent h) := by
  cases h
  exact (P.liftRelation a).choose_spec.2.1 x

theorem proj (h : ObjEq (X.map a) x y) :
    mapHom (compObjEq (P.eqn i) x) (compObjEq (P.eqn j) y) (P.liftedComponent h) =
      L.component h := by
  cases h
  exact (P.liftRelation a).choose_spec.2.2 x

abbrev lax : Lax X (Path A) where
  leg := P.leg
  component := P.liftedComponent
  closed h := (P.verticalCycle h).closed
  id_objEq {i} x := by
    apply (P.verticalCycle _).uniq (.unit _)
    apply (mapHom_inj_iff (compObjEq (P.eqn i) x) (compObjEq (P.eqn i) x)).mp
    rw [proj, mapHom_unit, L.id_objEq]
  comp_objEq {i j k a b x y z} h h' := by
    apply ((P.verticalCycle h).comp (P.verticalCycle h')).uniq (P.verticalCycle _)
    apply (mapHom_inj_iff (compObjEq (P.eqn i) x) (compObjEq (P.eqn k) z)).mp
    rw [mapHom_compose _ (compObjEq (P.eqn j) y), proj, proj, L.comp_objEq, proj]
  nat := by
    intro i j a x x' y y' h h' f
    cases h; cases h'
    exact (P.liftRelation a).choose_spec.1 f

end PathLift
end Lax

/-- Reading a functor from the `DGGrothendieck` as a lax cone. -/
abbrev restrictLax (q : DGGrothendieck X ⟶ A) : Lax X A where
  leg i := fiberIncl X i ≫ q
  component h := q.map _ _ (transition X h)
  closed h := (q.map _ _).maps_cycles (transition_closed X h)
  id_objEq x := by rw [transition_idObjEq,q.map_unit]; rfl
  comp_objEq _ _ := by rw [← map_compose,transition_comp]
  nat := by
    intro i j a x x' y y' h h' f
    change q.map _ _ ((fiberIncl X i).map _ _ f) ≫ₑ _ =
      _ ≫ₑ q.map _ _ ((fiberIncl X j).map _ _ (mapHom h h' f))
    rw [← map_compose, ← map_compose, transition_natural X h]

theorem rectify [HasPullbacks DG.DGCat] [HasCofFactorization DG.DGCat]
    [HasColimitsOfSize.{0, 0} DG.DGCat]
    (hX : Cofibrant X) (hd : trivialFib DG.DGCat (dst (A := A)))
    (q : DGGrothendieck X ⟶ A) (hq : (restrictLax q).strong) :
    ∃ p : DGGrothendieck X ⟶ Path A, p ≫ dst = q ∧
      ∀ ⦃i j : I⦄ ⦃a : i ⟶ j⦄ ⦃x y⦄ (h : ObjEq (X.map a) x y),
        VerticalCycle (p.map _ _ (transition X h)) := by
  obtain ⟨P⟩ := Lax.pathLift hq hX hd

  refine ⟨P.lax.lift, ?_, ?_⟩
  · symm
    apply DGGrothendieck.ext
    · intro i
      rw [← Category.assoc, Lax.lift_leg]
      exact (P.eqn i).symm
    · intro i j a x y h u v
      rw [← mapHom_comp (refl P.lax.lift _) (refl P.lax.lift _)
        (compObjEq (P.eqn i) x) (compObjEq (P.eqn j) y), refl_mapHom, Lax.lift_transition]
      exact (P.proj h).symm
  · intro i j a x y h
    rw [Lax.lift_transition]
    exact P.verticalCycle h

end DGGrothendieck

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory OAI.Algebra.BigradedComplex BigradedDG

set_option backward.isDefEq.respectTransparency false

/-! ## Localization criterion for colimit cones -/

open Descent Descent.Path Limits

namespace DGGrothendieck

variable {I : Type} [SmallCategory I] {X Y : I ⥤ DG.DGCat}
variable {i j : I} {A : DG.DGCat}

inductive IsTransition (X : I ⥤ DG.DGCat) : HomogeneousClass (DGGrothendieck X) → Prop
  | of {i j : I} {a : i ⟶ j} {x y} (h : ObjEq (X.map a) x y) :
      IsTransition X (transition_closed X h).den

def transitions (X : I ⥤ DG.DGCat) : Denominators (DGGrothendieck X) :=
  { s | IsTransition X s }

private theorem sends {B : DG.DGCat} {x y : A.Obj} {f : homComplex A x y}
    (q : A ⟶ B) (hf : Closed f) :
    (hf.den.map q).Invertible ↔ HomotopyEquiv (q.map x y f) := by
  rw [← den_map]
  exact ⟨fun h => ⟨(q.map _ _).maps_cycles hf, h⟩, fun h => h.invertible⟩

theorem inverts_iff (q : DGGrothendieck X ⟶ A) :
    InvertsClasses (transitions X) q ↔ (restrictLax q).strong := by
  constructor
  · intro h _ _ _ _ _ k
    exact (sends q (transition_closed X k)).mp (h _ (IsTransition.of k))
  · rintro h _ ⟨k⟩
    exact (sends q (transition_closed X k)).mpr (h k)

theorem InvertsTransitions.inverts {q : DGGrothendieck X ⟶ A} (h : InvertsTransitions q) :
    InvertsClasses (transitions X) q :=
  (inverts_iff q).mpr fun {_ _ _ _ _} k => (h k).homotopyEquiv

theorem transition_map (p : X ⟶ Y) {a : i ⟶ j} {x y}
    (h : ObjEq (X.map a) x y) :
    (transition_closed X h).den.map (DGGrothendieck.map p) =
      (transition_closed Y (over p h)).den := by
  rw [← den_map]
  have same {s t : (DGGrothendieck Y).Obj} {f g : homComplex (DGGrothendieck Y) s t}
      (hf : Closed f) (hg : Closed g) (e : f = g) : hf.den = hg.den := by
    cases e; rfl
  exact same _ _ (map_transition p h)

theorem transitions_image (p : X ⟶ Y)
    (hp : ∀ i, Function.Surjective (p.app i).obj) :
    (transitions X).image (DGGrothendieck.map p) = transitions Y := by
  ext s
  constructor
  · rintro ⟨_, ⟨h⟩, rfl⟩
    rw [transition_map]
    exact IsTransition.of _
  · rintro @⟨i, j, a, x, y, h⟩
    obtain ⟨w, rfl⟩ := hp i x
    have k : y = (p.app j).obj ((X.map a).obj w) :=
      h.symm.trans (over p (refl _ _))
    cases k
    exact ⟨_, IsTransition.of (refl (X.map a) w), transition_map p (refl (X.map a) w)⟩

variable (p : X ⟶ Y)

theorem map_surj (hp : ∀ i, Function.Surjective (p.app i).obj) :
    Function.Surjective (DGGrothendieck.map p).obj := by
  rintro ⟨i, y⟩
  obtain ⟨x, rfl⟩ := hp i y
  exact ⟨⟨i, x⟩, rfl⟩

theorem over' {a : i ⟶ j} {x s t}
    (h : ObjEq (X.map a) x s)
    (k : ObjEq (Y.map a) ((p.app i).obj x) t) :
    ObjEq (p.app j) s t := (over p h).symm.trans k

theorem map_incl' {a : i ⟶ j} {x s t y}
    (h : ObjEq (X.map a) x s)
    (k : ObjEq (Y.map a) ((p.app i).obj x) t)
    (g : homComplex (X.obj j) s y) :
    (DGGrothendieck.map p).map _ _ (incl X h y g) =
      incl Y k _ (mapHom (over' p h k) (refl _ _) g) := by
  have e := over' p h k
  cases e
  exact map_incl p h g

private theorem mapHom_weakEq {B : DG.DGCat} {f : A ⟶ B} (hf : DGCat.QuasiFullyFaithful f)
    {x y s t} (h : ObjEq f x s) (k : ObjEq f y t) :
    WeakEq (show homComplex A x y ⟶ homComplex B s t from mapHom h k) := by
  cases h; cases k; exact hf _ _

theorem map_ff (hp : ∀ i, DGCat.QuasiFullyFaithful (p.app i)) :
    DGCat.QuasiFullyFaithful (DGGrothendieck.map p) := by
  rintro ⟨i, x⟩ ⟨j, y⟩
  let x₀ : TotalObj X := ⟨i, x⟩
  let y₀ : TotalObj X := ⟨j, y⟩
  let x₁ : TotalObj Y := ⟨i, (p.app i).obj x⟩
  let y₁ : TotalObj Y := ⟨j, (p.app j).obj y⟩
  let u : Discrete.functor (homSummand X x₀ y₀) ⟶ Discrete.functor (homSummand Y x₁ y₁) :=
    Discrete.natTrans fun a => mapHom (over' p (refl (X.map a.as) x) (refl _ _)) (refl _ _)
  apply MorphismProperty.IsStableUnderColimitsOfShape.condition (W := equivs Cochain)
    _ _ _ _ (colimit.isColimit _) (colimit.isColimit _) u
    (fun a => mapHom_weakEq (hp _) (over' p (refl (X.map a.as) x) (refl _ _)) (refl _ _))
  rintro ⟨a⟩
  exact CochainMap.eq_of_apply_eq (fun g => map_incl' p (refl (X.map a) x) (refl _ _) g)

end DGGrothendieck

/-- Three `DG.DGCat` structure assumptions for localization criterion. -/
class GrothendieckDescent [Relative DG.DGCat] [HasCofFactorization DG.DGCat] : Prop where
  dk {A B : DG.DGCat} {f : A ⟶ B} : DGCat.DKEquivalence f → WeakEq f
  surj {A B : DG.DGCat} {f : A ⟶ B} : trivialFib DG.DGCat f → Function.Surjective f.obj
  dst (A : DG.DGCat) : trivialFib DG.DGCat (dst (A := A))

namespace DGGrothendieck

variable [Relative DG.DGCat] [HasCofFactorization DG.DGCat] [HasColimitsOfSize.{0, 0} DG.DGCat]
variable [HasPullbacks DG.DGCat] [CofCategory DG.DGCat] [LeftProper DG.DGCat] [HasDGLocalization]
  [GrothendieckDescent]
variable {I : Type} [SmallCategory I] {X Y : I ⥤ DG.DGCat} {A B : DG.DGCat}

omit [HasColimitsOfSize.{0,0} DG.DGCat] [HasPullbacks DG.DGCat]
  [CofCategory DG.DGCat] [LeftProper DG.DGCat] [HasDGLocalization] in
private theorem span (f : B ⟶ Path A) :
    ho (f ≫ src) = ho (f ≫ dst) := by
  rw [ho_comp, ho_comp]
  congr 1
  have := (GrothendieckDescent.dk (constDK (A := A))).isIso
  apply (cancel_epi (ho constMap)).mp
  rw [← ho_comp, ← ho_comp, const_src, const_dst]

omit [LeftProper DG.DGCat] [CofCategory DG.DGCat] [HasDGLocalization] in
private theorem comparison
    (hX : Cofibrant X) {c : Cocone X} (hc : IsColimit c)
    (q : DGGrothendieck X ⟶ A) (hq : InvertsClasses (transitions X) q) (he : Epi (ho q))
    (r : A ⟶ c.pt) (e : q ≫ r = desc c) :
    IsIso (ho r) := by
  obtain ⟨p, tp, g⟩ := rectify hX (GrothendieckDescent.dst _) q ((inverts_iff q).mp hq)
  have ks : InvertsTransitions (p ≫ src) := fun {_ _ _ _ _} h => (g h).source_unit
  obtain ⟨s, sp⟩ := ks.factor hc
  refine ⟨ho s, ?_, ?_⟩
  · apply (cancel_epi (ho q)).mp
    rw [← Category.assoc, ← ho_comp, e, ← ho_comp, sp, span, tp, Category.comp_id]
  · let p' := p ≫ Path.map r
    have eqt : p' ≫ dst = desc c := by
      unfold p'
      rw [Category.assoc, map_dst, ← Category.assoc, tp, e]
    have kp : InvertsTransitions p' := by
      have kt : InvertsTransitions (p' ≫ dst) := by rw [eqt]; exact desc_invertsTransitions c
      intro i j a x y h
      exact ((g h).map r).eqUnit (kt h)

    obtain ⟨m, hmm⟩ := kp.factor hc
    have := desc_epi hc
    have ms : m ≫ src = s ≫ r := by
      apply (cancel_epi (desc c)).mp
      rw [← Category.assoc, ← Category.assoc, hmm, sp]
      unfold p'
      rw [Category.assoc, Category.assoc, map_src]
    have mt : m ≫ dst = 𝟙 _ := by
      apply (cancel_epi (desc c)).mp
      rw [← Category.assoc, hmm, eqt, Category.comp_id]
    rw [← ho_comp, ← ms, span, mt, ho_id]

theorem localization_cofibrant (hX : Cofibrant X) {c : Cocone X} (hc : IsColimit c) :
    Localizes (transitions X) (ho (desc c)) := by
  obtain ⟨r, e⟩ :=
    (transitions X).localizingCell_invert.extend (desc c) (desc_invertsTransitions c).inverts
  have := comparison hX hc _ (transitions X).localizingCell_invert.inverts
    (transitions X).localizes_invert.epi r e
  rw [← e, ho_comp]
  exact (transitions X).localizes_invert.post _

end DGGrothendieck

section Test
variable {C : Type*} [Category C] {I : Type} [SmallCategory I]
  {X Y : I ⥤ C}

/-- Comparison from a colimit to a cocone. -/
def colimDesc (p : X ⟶ Y) {c : Cocone X} (hc : IsColimit c) (d : Cocone Y) :
    c.pt ⟶ d.pt :=
  hc.desc (Cocone.mk d.pt (p ≫ d.ι))

theorem colimDesc_at (p : X ⟶ Y) {c : Cocone X} (hc : IsColimit c) (d : Cocone Y) (i : I) :
    c.ι.app i ≫ colimDesc p hc d = p.app i ≫ d.ι.app i :=
  hc.fac _ i

variable [Relative C] [HasCofFactorization C] [HasColimitsOfSize.{0, 0} C] [CofCategory C]

theorem colimDesc_test (p : X ⟶ Y) (hp : WeakEq p) (hX : Cofibrant X)
    {c : Cocone X} (hc : IsColimit c) (d : Cocone Y) :
    IsHocolim (ho d.ι) ↔ WeakEq (colimDesc p hc d) := by
  have := hp.isIso
  have iff := (hX.isCocone hc).post_iff (ho (colimDesc p hc d))
  have e : c.ι ≫ (Functor.const I).map (colimDesc p hc d) = p ≫ d.ι := by
    ext i; exact colimDesc_at p hc d i

  rw [hoConst_ho, ← ho_comp, e, ho_comp] at iff
  constructor
  · intro h
    exact CofCategory.sat _ (iff.mp (h.pre _))
  · intro h
    simpa using (iff.mpr h.isIso).pre (inv (ho p))

end Test

namespace DGGrothendieck

variable [Relative DG.DGCat] [HasCofFactorization DG.DGCat] [HasColimitsOfSize.{0, 0} DG.DGCat]
variable [HasPullbacks DG.DGCat] [CofCategory DG.DGCat] [LeftProper DG.DGCat] [HasDGLocalization]
  [GrothendieckDescent]
variable {I : Type} [SmallCategory I] {X Y : I ⥤ DG.DGCat}

private theorem loc_test (p : X ⟶ Y) (hp : trivialFib _ p) (hX : Cofibrant X)
    {c : Cocone X} (hc : IsColimit c) (d : Cocone Y) :
    IsHocolim (ho d.ι) ↔ Localizes (transitions Y) (ho (desc d)) := by
  have surj := fun i => GrothendieckDescent.surj (((trivialFib_iff_app _).mp hp) i)
  have hm : WeakEq (DGGrothendieck.map p) := by
    refine GrothendieckDescent.dk
      ⟨map_ff p (fun i => HasDGLocalization.quasi (WeakEq.app (trivialFib_weakEq hp) i)), ?_⟩
    intro y
    obtain ⟨x, rfl⟩ := map_surj p surj y
    exact ⟨x, ⟨DGCat.HCategory.toIso (Iso.refl _)⟩⟩

  have := hm.isIso
  have e := desc_map p (c := c) (d := d)
    (colimDesc p hc d) (fun i => (colimDesc_at p hc d i).symm)
  rw [colimDesc_test p (trivialFib_weakEq hp) hX hc,
    ← transitions_image p surj, ← localizes_comp_of_iso, ← ho_comp, e, ho_comp]
  have loc := localization_cofibrant hX hc
  constructor
  · intro h
    have := h.isIso
    exact loc.post _
  · intro h
    exact CofCategory.sat _ (loc.isIso_of_fac h rfl)

/-- A cocone exhibits the colimit iff its map from the `DGGrothendieck` exhibits localization at
steps. -/
theorem localization (c : Cocone X) :
    IsHocolim (ho c.ι) ↔ Localizes (transitions X) (ho (desc c)) :=
  loc_test _ (trivialFib_augment X) (cofibrant_replacement X) (colimit.isColimit _) c

end DGGrothendieck

end

end OAI.CategoryTheory.DG
