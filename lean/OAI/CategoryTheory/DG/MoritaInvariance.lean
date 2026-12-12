import OAI.CategoryTheory.DG.BarTotalization
import OAI.CategoryTheory.DG.DerivedCocartesian
import OAI.CategoryTheory.DG.FreeSegalModules
import OAI.CategoryTheory.DG.MoritaTransport
import OAI.CategoryTheory.DG.VertexEvaluation

/-!
The bar resolution supplies free Segal modules and proves that restriction along a pointwise Morita
equivalence is an equivalence.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Limits _root_.CategoryTheory.Preadditive
open scoped ZeroObject

universe v v' u u'

open MonoidalCategory DGModule TotalRepOver
open Function (Bijective)

variable {V : Type} {loose : Bool}
  {A B : AlgebraDiagram V DG.DGCat} {a : AlgebraDiagram.Hom A B}
  {K : AlgebraRep A} {L : AlgebraRep B}
  {X : ModuleDiagram A loose} {Y : ModuleDiagram B loose}
  {c : AlgebraRep.Map a K L} {u : ModuleDiagram.Map a X Y}
  {M M' : ModuleRep K X} {N N' : ModuleRep L Y}

namespace ModuleRep

def PointwiseHP (M : ModuleRep K X) : Prop := ∀ x, ProjectivelyCofibrant (M.obj x)

def Map.DerivedCocartesian (f : Map c u M N) : Prop :=
  ∀ x, TotalRep.DerivedCocartesian (f.total.app x)

theorem Map.Cocartesian.derivedCocartesian {f : Map c u M N}
    (hf : f.Cocartesian) (hm : M.PointwiseHP) : f.DerivedCocartesian :=
  fun x => TotalRep.DerivedCocartesian.of_cocartesian (hf x) (hm x)

namespace Map.DerivedCocartesian

theorem quasi_iff (hu : u.Weak) (f : Map c u M N) :
    f.DerivedCocartesian ↔ f.Quasi :=
  forall_congr' fun x => TotalRep.DerivedCocartesian.morita (hu x)

theorem segal (hd : ∀ x, TotalRep.DerivedCocartesian (c.total.app x))
    (hx : X.Segal) (hy : Y.Segal) {f : Map c u M N}
    (hf : f.DerivedCocartesian) (hm : M.Segal) : N.Segal := by
  intro x l r p
  suffices h : TotalRep.DerivedCocartesian (N.total.split p) from
    (TotalRep.DerivedCocartesian.morita (hy p)).mp h
  have h : TotalRep.DerivedCocartesian (M.total.split p) :=
    (TotalRep.DerivedCocartesian.morita (hx p)).mpr (hm p)
  rw [← (hf x).right, f.total.maps.split p]
  exact h.comp ((hd l).tensor (hf r))

end Map.DerivedCocartesian

section

variable (hc : c.Cartesian)

abbrev ofVerticalMap (f : M ⟶ (ModuleRep.pull hc u).obj N) : Map c u M N :=
  f.comp (resMap hc u N)

theorem Map.Cocartesian.bijective {f : Map c u M N} (hf : f.Cocartesian) (N' : ModuleRep L Y) :
    Bijective (fun g : N ⟶ N' => f.verticalMap hc ≫ (ModuleRep.pull hc u).map g) := by
  have b x : Bijective (fun g : N.obj x ⟶ N'.obj x =>
      f.app x ≫ (DGModule.pull (u.app x)).map g) :=
    (TotalRep.cocartesian_iff _).mp (hf x) _
  constructor
  · intro g g' e
    exact Map.ext (funext fun x => (b x).injective (congrArg (Map.app · x) e))

  · intro g
    choose t ht using fun x => (b x).surjective (g.app x)
    exact ⟨hf.test L.refl Y.refl (ofVerticalMap hc g) (fun _ => rfl) t
      (fun x => TotalRepOver.Hom.ext rfl (heq_of_eq (ht x))),
      Map.ext (funext ht)⟩

private theorem derivedCocartesian_pre {f : M ⟶ (ModuleRep.pull hc u).obj N}
    (hf : (ofVerticalMap hc f).DerivedCocartesian)
    {g : M' ⟶ M} (wg : WeakEq g) :
    (ofVerticalMap hc (g ≫ f)).DerivedCocartesian :=
  fun x => ((TotalRep.DerivedCocartesian.vertical_iff (g.component x)).mpr (wg x)).comp (hf x)

private theorem derivedCocartesian_post {f : M ⟶ (ModuleRep.pull hc u).obj N}
    (hf : (ofVerticalMap hc f).DerivedCocartesian)
    (g : N ⟶ N') :
    (ofVerticalMap hc (f ≫ (ModuleRep.pull hc u).map g)).DerivedCocartesian ↔ WeakEq g :=
  forall_congr' fun x =>
    ((hf x).right _).trans (TotalRep.DerivedCocartesian.vertical_iff (g.component x))

end

def pushData (u : ModuleDiagram.Map a X Y) (M : ModuleRep K X) : PushforwardData u M where
  value x := (push (u.app x)).obj (M.obj x)
  app x := (pushPullAdj (u.app x)).unit.app (M.obj x)
  cocartesian_app _ := TotalRep.cocartesian_push _ _

theorem exists_cocartesian (c : AlgebraRep.Map a K L) (u : ModuleDiagram.Map a X Y)
    (M : ModuleRep K X) :
    ∃ N : ModuleRep L Y, ∃ f : Map c u M N, f.Cocartesian :=
  ⟨_, _, (pushData u M).arrow_cocartesian c⟩

private theorem push_exists (hc : c.Cartesian) (u : ModuleDiagram.Map a X Y) :
    ∃ (P : ModuleRep K X ⥤ ModuleRep L Y) (adj : P ⊣ ModuleRep.pull hc u),
      ∀ M, (ofVerticalMap hc (adj.unit.app M)).Cocartesian := by
  choose T f hf using exists_cocartesian c u
  let e (M : ModuleRep K X) (N : ModuleRep L Y) :
      (T M ⟶ N) ≃ (M ⟶ (ModuleRep.pull hc u).obj N) :=
    Equiv.ofBijective _ ((hf M).bijective hc N)
  exact ⟨_, Adjunction.adjunctionOfEquivLeft e (by intros; rfl), hf⟩

/-! ## Derived extension -/

/-- Existence of functorial pointwise `ProjectivelyCofibrant` resolutions. -/
def hasResolution (K : AlgebraRep A) (X : ModuleDiagram A loose) : Prop :=
  ∃ (Q : ModuleRep K X ⥤ ModuleRep K X) (q : Q ⟶ 𝟭 _),
    WeakEq q ∧ ∀ M, (Q.obj M).PointwiseHP

theorem hasResolution.resolve (r : hasResolution K X) (M : ModuleRep K X) :
    ∃ (P : ModuleRep K X) (f : P ⟶ M), P.PointwiseHP ∧ WeakEq f :=
  let ⟨_, _, w, h⟩ := r
  ⟨_, _, h M, w M⟩

theorem universalArrow (r : hasResolution K X) (hc : c.Cartesian)
    {f : M ⟶ (ModuleRep.pull hc u).obj N} (hf : (ofVerticalMap hc f).DerivedCocartesian) :
    UniversalArrow (pull_homotopical hc u).hoAction (ho f) := by
  obtain ⟨Q, q, w, h⟩ := r
  obtain ⟨P, adj, hop⟩ := push_exists hc u
  have wash {M₁ M₂} (h₁ : PointwiseHP M₁) (h₂ : PointwiseHP M₂) {g : M₁ ⟶ M₂} (wg : WeakEq g) :
      WeakEq (P.map g) := by
    refine (derivedCocartesian_post hc ((hop _).derivedCocartesian h₁) _).mp ?_
    have e : adj.unit.app _ ≫ (ModuleRep.pull hc u).map (P.map g) = g ≫ adj.unit.app _ :=
      (adj.unit.naturality g).symm
    rw [e]
    exact derivedCocartesian_pre hc ((hop _).derivedCocartesian h₂) wg
  have hd : Homotopical (Q ⋙ P) := fun _ _ _ t =>
    wash (h _) (h _) ((homotopical_of_nat q w).mpr homotopical_id t)
  have un := universalArrow_unit adj (pull_homotopical hc u) q w hd
    (wash (h _) (h _) (w (Q.obj M)))
  obtain ⟨g, eg⟩ := (adj.homEquiv (Q.obj M) N).surjective (q.app M ≫ f)
  rw [Adjunction.homEquiv_unit] at eg
  have wg : WeakEq g := (derivedCocartesian_post hc ((hop _).derivedCocartesian (h _)) _).mp (by
    rw [eg]
    exact derivedCocartesian_pre hc hf (w M))
  have := wg.isIso
  have un' := un.post (ho g)
  rw [Homotopical.hoAction_apply, Homotopical.map_ho, ← ho_comp, eg, ho_comp] at un'
  have := (w M).isIso
  simpa using un'.pre (inv (ho (q.app M)))

theorem Map.DerivedCocartesian.universalArrow (r : hasResolution K X) (hc : c.Cartesian)
    {f : Map c u M N} (hf : f.DerivedCocartesian) :
    UniversalArrow (pull_homotopical hc u).hoAction (ho (f.verticalMap hc)) :=
  ModuleRep.universalArrow r hc hf

/-! ## Morita invariance -/

private theorem fiberQuasi_right {X Y Z : TotalRep} {f : X ⟶ Y} (h : TotalRepOver.FiberQuasi f)
    (d : DGCat.SplitGenerates f.base) (g : Y ⟶ Z) (w : TotalRepOver.FiberQuasi (f ≫ g)) :
    TotalRepOver.FiberQuasi g :=
  (DGCat.splitGenerates_weakEq_iff _).mp d g.hom ((WeakEq.right h).mp w)

theorem segal_of_fills (hu : ∀ x, DGCat.SplitGenerates (u.app x)) (hc : c.Quasi)
    {f : Map c u M N} (hf : f.Quasi) (hm : M.Segal) : N.Segal := by
  rw [segal_iff] at hm ⊢
  rw [Map.quasi_iff] at hf
  rw [AlgebraRep.Map.quasi_iff] at hc
  intro x l r p
  apply fiberQuasi_right (hf x) (hu x)
  rw [f.total.maps.split p]
  exact (hm p).comp ((hc l).tensor (hf r))

variable (r : hasResolution K X) (hc : c.Cartesian) (hu : u.Weak)

include r hu

theorem onto_pull (M : ModuleRep K X) :
    ∃ N, Nonempty (Ho.of M ≅ (pull_homotopical hc u).lift.obj (.of N)) ∧ (M.Segal → N.Segal) := by
  obtain ⟨P, q, h, w⟩ := r.resolve M
  obtain ⟨N, f, hf⟩ := exists_cocartesian c u P
  have s := (Map.DerivedCocartesian.quasi_iff hu f).mp (hf.derivedCocartesian h)
  exact ⟨N, ⟨w.isoHo.symm ≪≫ (show WeakEq (f.verticalMap hc) from s).isoHo⟩,
    fun hm => segal_of_fills (fun x => (hu x).2) hc.quasi s
      (hm.of_quasi (f := q) w K.cartesian_refl.quasi)⟩

theorem bijective_pull (N N' : Ho (ModuleRep L Y)) :
    Bijective (fun g : N ⟶ N' => (pull_homotopical hc u).lift.map g) := by
  have un :
      UniversalArrow (pull_homotopical hc u).hoAction (𝟙 ((pull_homotopical hc u).lift.obj N)) := by
    change UniversalArrow _ (y := N.obj) (𝟙 (Ho.of ((ModuleRep.pull hc u).obj N.obj)))
    rw [← ho_id]
    exact universalArrow r hc ((Map.DerivedCocartesian.quasi_iff hu _).mpr
        (WeakEq.id ((ModuleRep.pull hc u).obj N.obj)))
  exact ⟨fun _ _ e => un.ext (congrArg (𝟙 _ ≫ ·) e),
    fun a => ⟨un.desc a, (id_comp _).symm.trans (un.fac a)⟩⟩

end ModuleRep

theorem SegalRep.equivalence_pull_of (r : ModuleRep.hasResolution K X) (hc : c.Cartesian)
    (hu : u.Weak) :
    (SegalRep.pull hc u).IsEquivalence where
  faithful := ⟨fun h => ObjectProperty.hom_ext _
    ((ModuleRep.bijective_pull r hc hu _ _).injective (congrArg (·.hom) h))⟩
  full := ⟨by
    intro N N' f
    obtain ⟨g, e⟩ := (ModuleRep.bijective_pull r hc hu N.obj N'.obj).surjective f.hom
    exact ⟨ObjectProperty.homMk g, ObjectProperty.hom_ext _ e⟩⟩
  essSurj := ⟨fun M =>
    let ⟨_, ⟨i⟩, s⟩ := ModuleRep.onto_pull r hc hu M.raw
    ⟨(s M.segal).segalRep, ⟨ObjectProperty.isoMk _ i.symm⟩⟩⟩

end

end OAI.CategoryTheory.DG

/-! ## Bare freeness/universal action criterion -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Limits _root_.CategoryTheory.Preadditive
open scoped ZeroObject

universe v v' u u'

open VertexString
open DGModule hiding assoc
open Function (Bijective Injective)

namespace ModuleRep

variable {V : Type} {A : AlgebraDiagram V DG.DGCat} {K : AlgebraRep A} {X : ModuleDiagram A}
  {M : ModuleRep K X.pre} {N P : ModuleRep K X}

/-- Mate in the derived category. -/
def derivedMate (f : DerivedHom M N.pre) (v : V) :
    DerivedHom (M.snoc v) (N.res K.cartesian_refl (X.consume v)) :=
  (homotopical_snocFunctor K _ v).hoAction f ≫ ho ((N.consume v).verticalMap K.cartesian_refl)

theorem derivedMate_ho (f : M ⟶ N.pre) (v : V) :
    derivedMate (ho f) v = ho ((mate f v).verticalMap K.cartesian_refl) := by
  rw [derivedMate, Homotopical.hoAction_apply, Homotopical.map_ho, ← ho_comp]
  rfl

theorem derivedMate_post (f : DerivedHom M N.pre) (g : DerivedHom N P) (v : V) :
    derivedMate (f ≫ (toPre_homotopical K X).hoAction g) v =
      derivedMate f v ≫ resD K.cartesian_refl (X.consume v) g := by
  rw [derivedMate, derivedMate, HoAction.comp, _root_.CategoryTheory.Category.assoc,
      _root_.CategoryTheory.Category.assoc]
  refine congrArg (_ ≫ ·)
    ((((toPre_homotopical K X).hoAction.trans (homotopical_snocFunctor K X.pre v).hoAction).natural
      (resD K.cartesian_refl (X.consume v))
      (fun T => ho ((T.consume v).verticalMap K.cartesian_refl))) ?_ g)
  intro S T k
  rw [HoAction.trans_apply, Homotopical.hoAction_apply, Homotopical.hoAction_apply,
      Homotopical.map_ho, Homotopical.map_ho, resD_ho, ← ho_comp, ← ho_comp]
  exact congrArg ho (Map.ext (funext fun x =>
    transition_naturality (.run (.consume x v)) k))

theorem derivedEval_derivedMate (f : DerivedHom M N.pre) (v : V) (x : VertexString V) :
    ModuleRep.derivedEval K _ x (derivedMate f v) =
      ModuleRep.derivedEval K X.pre (x.snoc v) f ≫ ho (N.map (.consume x v)) := by
  rw [derivedMate, HoAction.comp, ModuleRep.derivedEval_ho]
  refine congrArg (· ≫ _)
    (((homotopical_snocFunctor K X.pre v).hoAction.trans (ModuleRep.derivedEval K _ x)).same
      (ModuleRep.derivedEval K X.pre (x.snoc v)) ?_ f)
  intro S T k
  rw [HoAction.trans_apply, Homotopical.hoAction_apply, Homotopical.map_ho,
      ModuleRep.derivedEval_ho, ModuleRep.derivedEval_ho]
  rfl

theorem derivedEval_eq_of_derivedMate (f g : DerivedHom M N.pre) (x : VertexString V)
    (e : derivedMate f x.finalColor = derivedMate g x.finalColor) :
    ModuleRep.derivedEval K X.pre x f = ModuleRep.derivedEval K X.pre x g := by
  let d := VertexString.ActiveMap.repeatLast x
  let c := VertexString.ActiveMap.consume x x.finalColor
  let tail := ho (N.pre.map d) ≫ derivedRestrict (X.pre.map d) (ho (N.map c))
  have sep (f : DerivedHom M N.pre) :
      ModuleRep.derivedEval K X.pre x f ≫ tail =
      ho (M.map d) ≫ derivedRestrict (X.pre.map d) (ModuleRep.derivedEval K _ x (derivedMate f x.finalColor)) := by
    rw [derivedEval_derivedMate, HoAction.comp]
    exact derivedEval_map_assoc d f _
  have b : TotalRepOver.FiberQuasi (N.total.map d.flex ≫ N.total.map c) := by
    rw [← N.total.law.map_comp, VertexString.ActiveMap.repeat_consume, N.total.law.map_id]
    exact .ofIso _

  have : IsIso tail := by
    dsimp only [tail]
    rw [derivedRestrict_ho, ← ho_comp]
    exact WeakEq.isIso ((TotalRepOver.fiberQuasi_comp_iff ..).mp b)
  rw [← cancel_mono tail, sep, sep, e]

theorem derivedEval_toPre (x : VertexString V) (g : DerivedHom N P) :
    ModuleRep.derivedEval K X.pre x ((toPre_homotopical K X).hoAction g) =
      ModuleRep.derivedEval K X x g := by
  refine (((toPre_homotopical K X).hoAction.trans (ModuleRep.derivedEval K X.pre x)).same
      (ModuleRep.derivedEval K X x) ?_ g)
  intro S T k
  rw [HoAction.trans_apply, Homotopical.hoAction_apply, Homotopical.map_ho,
      ModuleRep.derivedEval_ho, ModuleRep.derivedEval_ho]
  rfl

theorem SupportedAt.vertexHom_bijective {v : V} (hf : M.SupportedAt v)
    (r : hasResolution K (X.pre.snoc v))
    {η : M ⟶ N.pre} (hη : (mate η v).DerivedCocartesian)
    (h : P.Segal) :
    Bijective (fun g : DerivedHom N P =>
      ho (η.component (one v)) ≫ ModuleRep.derivedEval K X (one v) g) := by
  let m (g : DerivedHom N P) : DerivedHom M P.pre := ho η ≫ (toPre_homotopical K X).hoAction g
  have b := Segal.vertexEvaluation_bijective_of_supportedAt (N := P.pre) h hf
  have i : Injective (fun f : DerivedHom M P.pre => derivedMate f v) :=
    fun f g e => b.injective (derivedEval_eq_of_derivedMate f g (one v) e)
  have un := hη.universalArrow r K.cartesian_refl

  have fly_m (g : DerivedHom N P) : derivedMate (m g) v =
      ho ((mate η v).verticalMap K.cartesian_refl) ≫
      (pull_homotopical K.cartesian_refl (X.consume v)).hoAction g := by
    dsimp only [m]
    erw [derivedMate_post, derivedMate_ho]
    rfl
  have e :
      (fun g : DerivedHom N P => ho (η.component (one v)) ≫ ModuleRep.derivedEval K X (one v) g) =
      fun g => ModuleRep.derivedEval K X.pre (one v) (m g) := by
    funext g
    dsimp only [m]
    erw [HoAction.comp, ModuleRep.derivedEval_ho, derivedEval_toPre]
  rw [e]
  refine b.comp (f := m) ⟨?_, ?_⟩
  · intro g g' eq
    exact un.ext (by rw [← fly_m, ← fly_m, eq])
  · intro f
    exact ⟨un.desc (derivedMate f v), i ((fly_m _).trans (un.fac _))⟩

theorem mate_derivedCocartesian_iff (η : M ⟶ N.pre) (v : V) :
    (mate η v).DerivedCocartesian ↔ ∀ x, UniversalArrow (derivedRestrict (X.map (.consume x v)))
      (ho (η.component (x.snoc v) ≫ N.map (.consume x v))) :=
  .rfl

variable {K' : AlgebraRep A} (w : K ⟶ K')

theorem changeCoeff_map {x y} (f : VertexString.ActiveMap true x y) :
    (N.changeCoeff w).map f = N.map f := by
  have h : N.total.map f ≫ 𝟙 _ = 𝟙 _ ≫ (N.changeCoeff w).total.map f :=
    (N.changeCoeffMap w).maps.nat f
  rw [comp_id, id_comp] at h
  exact eq_of_heq (TotalRepOver.Hom.mk.inj h.symm).2

theorem SupportedAt.changeCoeff_vertexHomBijective {v : V} (hf : M.SupportedAt v)
    (r : hasResolution K' (X.pre.snoc v))
    {η : M ⟶ N.pre} (hη : (mate η v).DerivedCocartesian)
    {P : ModuleRep K' X} (h : P.Segal) :
    Bijective (fun g : DerivedHom (N.changeCoeff w) P =>
      ho (η.component (one v)) ≫ ModuleRep.derivedEval K' X (one v) g) := by
  let η' : M.changeCoeff w ⟶ (N.changeCoeff w).pre :=
    changeCoeffFactor w K'.refl (η.comp (N.changeCoeffMap w).pre)
  have d : (mate η' v).DerivedCocartesian := by
    rw [mate_derivedCocartesian_iff] at hη ⊢
    intro x
    erw [changeCoeff_map w]
    exact hη x
  exact SupportedAt.vertexHom_bijective (M := M.changeCoeff w) hf r d h

variable {v : V}

theorem exists_derivedCocartesian (hm : M.PointwiseHP) (v : V) :
    ∃ N : ModuleRep K X, ∃ η : M ⟶ N.pre, (mate η v).DerivedCocartesian := by
  obtain ⟨N, t, ht⟩ := exists_cocartesian K.refl (X.consume v) (M.snoc v)
  let z (w : V) : Map K.refl (X.consume w) (M.snoc w) N :=
    ofVerticalMap K.cartesian_refl 0
  classical
  obtain ⟨η, e⟩ := mate_surjective (Function.update z v t)
  refine ⟨N, η, ?_⟩
  rw [e, Function.update_self]
  exact ht.derivedCocartesian (fun x => hm (x.snoc v))

theorem segal_of_derivedCocartesian (hx : X.Segal)
    {η : M ⟶ N.pre} (hη : (mate η v).DerivedCocartesian)
    (hm : M.Segal) : N.Segal :=
  hη.segal (fun _ => TotalRep.DerivedCocartesian.id _) (fun _ _ _ p => hx (p.snoc v)) hx
    (fun _ _ _ p => hm (p.snoc v))

end ModuleRep

open VertexString ModuleRep

variable {V : Type} {A : AlgebraDiagram V DG.DGCat} {K : AlgebraRep A} {X : ModuleDiagram A} {v : V}

namespace SegalRep

variable {M : ModuleRep K X.pre} {N : SegalRep K X} {η : M ⟶ N.raw.pre}

theorem derivedCocartesian_freeAtEdges (m : M.Segal) (h : (mate η v).DerivedCocartesian) :
    N.FreeAtEdges (v := v) (ho (η.component (one v))) := by
  intro q
  let p := CutAt.finish (tune⟦q, v⟧)
  have e :
      K.tensorRestrict X p (ho (η.component (one v))) ≫ (N.splitIso p).inv =
        (m.segalRep.splitIso p).inv ≫ ho (η.component (tune⟦q, v⟧)) := by
    rw [← cancel_epi (m.segalRep.splitIso p).hom, Iso.hom_inv_id_assoc,
      ← cancel_mono (N.splitIso p).hom, _root_.CategoryTheory.Category.assoc, _root_.CategoryTheory.Category.assoc, Iso.inv_hom_id, comp_id]
    have s := derivedEval_split p (ho η)
    rw [ModuleRep.derivedEval_ho, ModuleRep.derivedEval_ho] at s
    exact s.symm
  rw [edgeActionMap, ← _root_.CategoryTheory.Category.assoc, e,
      _root_.CategoryTheory.Category.assoc, ← ho_comp]
  exact ((mate_derivedCocartesian_iff _ _).mp h (one q)).pre _

variable (r : ∀ (K : AlgebraRep A) {loose} (X : ModuleDiagram A loose), hasResolution K X)

include r

theorem derivedCocartesian_isFree (foc : M.SupportedAt v) (h : (mate η v).DerivedCocartesian) :
    N.IsFree (v := v) (ho (η.component (one v))) := fun P =>
  (foc.vertexHom_bijective (r _ _) h P.segal).comp (f := fun g : N ⟶ P => g.hom)
    ⟨fun _ _ => ObjectProperty.hom_ext _, fun g => ⟨ObjectProperty.homMk g, rfl⟩⟩

theorem derivedCocartesian_universalOver (foc : M.SupportedAt v)
    (h : (mate η v).DerivedCocartesian) :
    N.UniversalOver (v := v) (ho (η.component (one v))) := by
  intro _ _ _ _ _ _ c u P
  exact (foc.changeCoeff_vertexHomBijective c.verticalMap (r _ _) h (P.segal.res _ u)).comp
    (f := fun t : SegalRep.DerivedMap c u N P => t.hom)
    ⟨fun _ _ => DerivedMap.ext, fun g => ⟨⟨g⟩, rfl⟩⟩

theorem hasFreeModules_of (hk : K.Segal) (hx : X.Segal) :
    HasFreeModules K X := by
  intro v B
  obtain ⟨T, t, f, ⟨e⟩⟩ := exists_supportedAt (X := X.pre) hk v B
  obtain ⟨M, q, cm, w⟩ := (r K X.pre).resolve T
  have m := t.of_quasi (f := q) w K.cartesian_refl.quasi
  have foc := f.of_weakEq q w
  obtain ⟨N, η, h⟩ := exists_derivedCocartesian cm v
  let P := (segal_of_derivedCocartesian hx h m).segalRep
  let i : Ho.of B ≅ Ho.of (M.atVertex v) :=
    (localizationFunctor _).mapIso e ≪≫ (w (one v)).isoHo.symm
  exact ⟨P, _,
    (derivedCocartesian_isFree (N := P) r foc h).pre i.hom,
    (derivedCocartesian_freeAtEdges (N := P) m h).pre i.hom,
    (derivedCocartesian_universalOver (N := P) r foc h).pre i.hom⟩

end SegalRep

end

end OAI.CategoryTheory.DG

/-! ## Consequences of vertical resolution -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Limits _root_.CategoryTheory.Preadditive
open scoped ZeroObject

universe v v' u u'

variable {V : Type} {A B : AlgebraDiagram V DG.DGCat} {a : AlgebraDiagram.Hom A B}
  {K : AlgebraRep A} {L : AlgebraRep B} {c : AlgebraRep.Map a K L} {loose : Bool}
  {X : ModuleDiagram A loose} {Y : ModuleDiagram B loose} {u : ModuleDiagram.Map a X Y}

theorem ModuleRep.hasResolution_all (K : AlgebraRep A) (X : ModuleDiagram A loose) :
    hasResolution K X :=
  ⟨_, resolutionFunAugmentation K X BarResolution.resolution, weakEq_augmentation _, hp_resolve _⟩

theorem SegalRep.hasFreeModules {X : ModuleDiagram A} (hk : K.Segal) (hx : X.Segal) :
    HasFreeModules K X :=
  hasFreeModules_of (fun K _ X => ModuleRep.hasResolution_all K X) hk hx

theorem SegalRep.equivalence_pull (hc : c.Cartesian) (hu : u.Weak) :
    (pull hc u).IsEquivalence :=
  equivalence_pull_of (ModuleRep.hasResolution_all _ _) hc hu

noncomputable def AlgebraRep.barResolution : Resolution where
  obj := resolve BarResolution.resolution
  hp := hp_resolve _
  map := AlgebraRep.Map.resolve _
  map_id := resolve_refl _
  map_comp := AlgebraRep.Map.resolve_comp _
  augmentation := augmentation _
  natural := AlgebraRep.Map.augmentation_resolve _
  weakEq := weakEq_augmentation _

end

end OAI.CategoryTheory.DG
