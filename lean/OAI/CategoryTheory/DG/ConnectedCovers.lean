import OAI.CategoryTheory.DG.DiagramLocalization
import OAI.CategoryTheory.DG.SimplicialBar

/-!
We use categories of elements to deduce connectedness of certain pullbacks from contractibility of
sections.
-/

/-! ## Realizing space diagrams by categories -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Functor Category Limits

set_option backward.isDefEq.respectTransparency false

universe w z

variable {C : Type z} [Category.{w} C] [Relative C]
variable {I J K : Type} [SmallCategory I] [SmallCategory J] [SmallCategory K]

namespace SimplicialHomotopy

local notation "Bop" => SimplexCategoryᵒᵖ

def diagRow : (I × Bop ⥤ SmallSSet) ⥤ (I ⥤ SmallSSet) :=
  curry ⋙ (whiskeringRight _ _ _).obj diagonal

theorem homotopical_diagRow : Homotopical (diagRow (I := I)) :=
  fun _ _ f w i => diagonal_homotopical (f := (curry.map f).app i) (fun n => w (i, n))

theorem hoEval_diagRow {F G : I × Bop ⥤ SmallSSet} (p : DerivedHom F G) (i : I) :
    hoEval i (homotopical_diagRow.map p) =
      diagonalMap (res (Prod.sectR i Bop) p) :=
  HoAction.same (homotopical_diagRow.hoAction.trans (hoEval i))
    ((res (Prod.sectR i Bop)).trans diagonalMap)
    (by
      intro _ _ f
      rw [HoAction.trans_apply, HoAction.trans_apply, Homotopical.hoAction_apply,
          Homotopical.map_ho,
        hoEval_ho, res_ho, diagonalMap_ho]; rfl) p

theorem lan_diagRow_iff {F : I × Bop ⥤ SmallSSet} {X : I ⥤ SmallSSet}
    (p : DerivedHom F (CategoryTheory.Prod.fst I Bop ⋙ X)) :
    IsLan (CategoryTheory.Prod.fst I Bop) p ↔ IsIso (homotopical_diagRow.map p) := by
  rw [lan_fst_iff, iso_iff_hoEval]
  refine forall_congr' fun i => ?_
  rw [hoEval_diagRow, isHocolim_iff_diagonal, HoAction.comp]
  have := (WeakEq.iso (constComp Bop i X).hom).isIso
  exact isIso_comp_right_iff _ _

def diagFstIso (X : I ⥤ SmallSSet) :
    diagRow.obj (CategoryTheory.Prod.fst I Bop ⋙ X) ≅ X := by
  refine NatIso.ofComponents (fun i => ?_) ?_
  · refine NatIso.ofComponents (fun _ => Iso.refl _) ?_
    intro m n f
    change ((X.obj i).map f ≫ (X.map (𝟙 i)).app n) ≫ 𝟙 _ = 𝟙 _ ≫ (X.obj i).map f
    rw [X.map_id, NatTrans.id_app, comp_id, comp_id, id_comp]
  · intros
    ext
    rfl

/-- The discrete sheet of simplices, as a functor on `I × Δᵒᵖ`. -/
def simplexDiagram (X : I ⥤ SmallSSet) : I × Bop ⥤ Type :=
  uncurry.obj X

def diagSimplexDiagramIso (X : I ⥤ SmallSSet) :
    diagRow.obj (simplexDiagram X ⋙ discreteSSet) ≅ X := by
  refine NatIso.ofComponents (fun i => ?_) ?_
  · refine NatIso.ofComponents (fun _ => Iso.refl _) ?_
    intro m n f
    change (𝟙 _ ≫ (X.map (𝟙 i)).app m ≫ (X.obj i).map f) ≫ 𝟙 _ = 𝟙 _ ≫ (X.obj i).map f
    rw [X.map_id, NatTrans.id_app, id_comp, id_comp, comp_id]
  · intro i j f
    refine NatTrans.ext (funext fun n => ?_)
    change ((X.map f).app n ≫ (X.obj j).map (𝟙 n)) ≫ 𝟙 _ = 𝟙 _ ≫ (X.map f).app n
    rw [(X.obj j).map_id, comp_id, comp_id, id_comp]

theorem lan_simplexDiagram (X : I ⥤ SmallSSet) :
    ∃ p : DerivedHom (simplexDiagram X ⋙ discreteSSet) (CategoryTheory.Prod.fst I Bop ⋙ X),
      IsLan (CategoryTheory.Prod.fst I Bop) p := by
  obtain ⟨Y, p, hp⟩ := lan_exists (CategoryTheory.Prod.fst I Bop) (simplexDiagram X ⋙ discreteSSet)
  have := (lan_diagRow_iff p).mp hp
  let e : Ho.of X ≅ Ho.of Y :=
    ((localizationFunctor _).mapIso (diagSimplexDiagramIso X).symm) ≪≫
      asIso (homotopical_diagRow.map p) ≪≫ (localizationFunctor _).mapIso (diagFstIso Y)
  exact ⟨_, hp.post e.inv⟩

abbrev DiagramElements (X : I ⥤ SmallSSet) := (simplexDiagram X).Elements

def shapeProjection (X : I ⥤ SmallSSet) : DiagramElements X ⥤ I :=
  Functor.Elements.π (simplexDiagram X) ⋙ CategoryTheory.Prod.fst I Bop

def diagramElementsMap {X : I ⥤ SmallSSet} {Y : J ⥤ SmallSSet}
    (u : I ⥤ J) (f : X ⟶ u ⋙ Y) : DiagramElements X ⥤ DiagramElements Y :=
  mapElements (Y := simplexDiagram Y) (u.prod (𝟭 _)) (uncurry.map f)

theorem lan_shapeProjection (X : I ⥤ SmallSSet) :
    ∃ p : DerivedHom ((const (DiagramElements X)).obj (⊤_ SmallSSet)) (shapeProjection X ⋙ X),
      IsLan (shapeProjection X) p := by
  obtain ⟨q, hq⟩ := lan_simplexDiagram X
  exact ⟨_, (isLan_generic (simplexDiagram X)).trans hq⟩

theorem asphericLifts_elements (P : I ⥤ Type) : AsphericLifts (Functor.Elements.π P) := by
  apply AsphericLifts.of_cocartesian
  intro i j f
  refine ⟨P.elementsMk j (P.map f i.2), ⟨f, rfl⟩, .of_eq rfl, ?_⟩
  rintro @⟨k, y⟩ b hb
  obtain rfl : k = j := hb.dst
  have e : b.hom = f := hb.eq
  subst f
  exact ⟨⟨𝟙 k, (P.map_id_apply _ _).trans b.map_val⟩,
    ⟨CategoryTheory.Functor.Elements.Hom.ext (comp_id _), .of_eq rfl⟩,
    fun d hd => CategoryTheory.Functor.Elements.Hom.ext hd.2.eq⟩

theorem asphericLifts_shapeProjection (X : I ⥤ SmallSSet) : AsphericLifts (shapeProjection X) :=
  (asphericLifts_elements (simplexDiagram X)).comp (AsphericLifts.fst _ _)

theorem covers_shapeProjection_iff (X : I ⥤ SmallSSet) :
    AsphericCover (shapeProjection X) ↔ ∀ i, WeakEq (terminal.from (X.obj i)) :=
  (lan_shapeProjection X).choose_spec.covers_iff (asphericLifts_shapeProjection X)

theorem covers_shapeProjection_comp_iff {X : I ⥤ SmallSSet} {u : I ⥤ J} {Y : J ⥤ SmallSSet}
    (h : AsphericLifts u) {p : DerivedHom X (u ⋙ Y)} (hp : IsLan u p) :
    AsphericCover (shapeProjection X ⋙ u) ↔ ∀ j, WeakEq (terminal.from (Y.obj j)) :=
  ((lan_shapeProjection X).choose_spec.trans hp).covers_iff
    ((asphericLifts_shapeProjection X).comp h)

end SimplicialHomotopy

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Functor Category Limits

set_option backward.isDefEq.respectTransparency false

universe w z

variable {C : Type z} [Category.{w} C] [Relative C]
variable {I J K : Type} [SmallCategory I] [SmallCategory J] [SmallCategory K]

open HomotopicalAlgebra
open scoped OAI.AlgebraicTopology.SimplicialSet.KanTest.KanModel
open scoped OAI.AlgebraicTopology.SimplicialSet.KanTest.ProjectiveModel

namespace SimplicialHomotopy

/-- A lift in the homotopy category against a fibration can be made strict. -/
theorem loc_lift {A H : Type*} [Category* A] [Category* H] [ModelCategory A]
    (L : A ⥤ H) [L.IsLocalization (_root_.HomotopicalAlgebra.weakEquivalences A)]
    {X Y Z : A} [IsCofibrant X] [IsFibrant Z]
    (p : Y ⟶ Z) [Fibration p] (a : X ⟶ Z) (b : L.obj X ⟶ L.obj Y)
    (h : b ≫ L.map p = L.map a) :
    ∃ c : X ⟶ Y, c ≫ p = a ∧ L.map c = b := by
  have := isFibrant_of_fibration p
  obtain ⟨b, rfl⟩ := map_surjective_of_isLocalization L X Y b
  rw [← L.map_comp] at h
  obtain ⟨P, t, ⟨s⟩⟩ := ((LeftHomotopyRel.iff_map_eq L X Z).mpr h).exists_good_cylinder
  obtain ⟨c, u, e⟩ := Cylinder.LeftHomotopy.covering_homotopy s p b rfl
  refine ⟨c, ?_, ((LeftHomotopyRel.iff_map_eq L X Y).mp
    (Cylinder.LeftHomotopy.leftHomotopyRel u)).symm⟩
  rw [← u.h₁, assoc, e, s.h₁]

theorem projective_fibration {X Y : I ⥤ SmallSSet} (f : X ⟶ Y) :
    Fibration f ↔ ∀ i, Fibration (f.app i) := by
  simp only [fibration_iff]
  rfl

private abbrev pt (I : Type) [SmallCategory I] := (const I).obj (⊤_ SmallSSet)

private abbrev toTerminal (X : I ⥤ SmallSSet) : X ⟶ pt I :=
  constantTerminal.from X

theorem projective_fibrant (X : I ⥤ SmallSSet) :
    IsFibrant X ↔ ∀ i, IsFibrant (X.obj i) := by
  rw [isFibrant_iff_of_isTerminal (toTerminal X) constantTerminal,
    projective_fibration]
  exact forall_congr' fun _ => (isFibrant_iff _).symm

theorem projective_fibrant_res {X : I ⥤ SmallSSet} (h : IsFibrant X) (v : J ⥤ I) :
    IsFibrant (v ⋙ X) :=
  (projective_fibrant _).mpr fun _ => (projective_fibrant _).mp h _

theorem projective_cover (X : I ⥤ SmallSSet) :
    ∃ (A : I ⥤ SmallSSet) (q : A ⟶ X), IsCofibrant A ∧ WeakEq q := by
  let d := MorphismProperty.factorizationData
    (_root_.HomotopicalAlgebra.cofibrations _) (trivialFibrations _) (initial.to X)
  exact ⟨_, d.p, (isCofibrant_iff_of_isInitial d.i initialIsInitial).mpr ⟨d.hi⟩, d.hp.2⟩

theorem projective_surj {X Y : I ⥤ SmallSSet} [IsCofibrant X] [IsFibrant Y] (f : DerivedHom X Y) :
    ∃ a : X ⟶ Y, ho a = f :=
  map_surjective_of_isLocalization (_root_.HomotopicalAlgebra.weakEquivalences _).Q X Y f

theorem projective_lift {X Y Z : I ⥤ SmallSSet} [IsCofibrant X] [IsFibrant Z]
    (p : Y ⟶ Z) [Fibration p] (a : X ⟶ Z) (b : DerivedHom X Y)
    (h : b ≫ ho p = ho a) :
    ∃ c : X ⟶ Y, c ≫ p = a ∧ ho c = b :=
  loc_lift (_root_.HomotopicalAlgebra.weakEquivalences _).Q p a b h

theorem lan_pullback {u : I ⥤ J} (h : AsphericLifts u)
    {X X' : I ⥤ SmallSSet} {Y Y' : J ⥤ SmallSSet}
    {p : X ⟶ u ⋙ Y} (hp : IsLan u (ho p))
    {f : Y' ⟶ Y} [Fibration f] {p' : X' ⟶ u ⋙ Y'} {g : X' ⟶ X}
    (s : IsPullback g p' p (whiskerLeft u f)) :
    IsLan u (ho p') := by
  rw [h.lan_iff]
  intro j
  have := (projective_fibration f).mp inferInstance j
  have t := hp.fiber h j
  rw [fiberAt, res_ho, ← ho_comp] at t ⊢
  apply cocone_pullback (f := f.app j) (g := whiskerLeft _ g) t
  intro i
  exact (s.app i.1).paste_vert
    (IsPullback.of_vert_isIso
      (snd := (fiberLeg u j Y').app i)
      (f := (fiberLeg u j Y).app i)
      ⟨(f.naturality (eqToHom i.2)).symm⟩)

namespace CoverConnectedness

private abbrev Triv (X : I ⥤ SmallSSet) := WeakEq (toTerminal X)

private theorem triv_res {X : I ⥤ SmallSSet} (h : Triv X) (v : J ⥤ I) :
    Triv (v ⋙ X) := fun _ => h _

private theorem triv_source {X Y : I ⥤ SmallSSet} (h : Triv Y) {a : X ⟶ Y} (w : WeakEq a) :
    Triv X := by
  unfold Triv
  rw [constantTerminal.hom_ext (toTerminal X) (a ≫ toTerminal Y)]
  exact w.comp h

private theorem triv_of_point {X : I ⥤ SmallSSet} {a : X ⟶ pt I} (w : WeakEq a) :
    Triv X :=
  show WeakEq (toTerminal X) from (constantTerminal.hom_ext a (toTerminal X)) ▸ w

private theorem triv_target {X Y : I ⥤ SmallSSet} (h : Triv X) {a : X ⟶ Y} (w : WeakEq a) :
    Triv Y := by
  apply w.right.mp
  exact (constantTerminal.hom_ext (toTerminal X) (a ≫ toTerminal Y)) ▸ h

/-- If both domains are contractible and both maps land in an object with unique section, the
pullback admits at least a section. We only need a strict representative from some
contractible diagram. -/
private theorem meet {X Y Z P : I ⥤ SmallSSet} [IsFibrant Y]
    (t : Triv X) (k : ContractibleSections Y) (b : Triv Z)
    {f : Z ⟶ Y} [Fibration f] {p : X ⟶ Y}
    {g : P ⟶ X} {q : P ⟶ Z}
    (s : IsPullback g q p f) :
    ∃ (A : I ⥤ SmallSSet) (_ : A ⟶ P), Triv A := by
  obtain ⟨A, a, ha, w⟩ := projective_cover X
  have tA := triv_source t w
  have := WeakEq.isIso tA
  have := WeakEq.isIso b
  let e := ho (toTerminal A) ≫ inv (ho (toTerminal Z))
  obtain ⟨d, hd, -⟩ := projective_lift f (a ≫ p) e (by
    rw [← cancel_epi (inv (ho (toTerminal A)))]
    exact k.eq ..)
  exact ⟨A, s.lift a d hd.symm, tA⟩

variable {u : I ⥤ J} {X : I ⥤ SmallSSet} {Y : J ⥤ SmallSSet}

private def Universal (u : I ⥤ J) (P : I ⥤ SmallSSet) : Prop :=
  AsphericCover (shapeProjection P ⋙ u) ∧
    ∀ {K : Type} [SmallCategory K] (v : K ⥤ I), AsphericCover (v ⋙ u) →
      ∃ (A : K ⥤ SmallSSet) (_ : A ⟶ v ⋙ P), Triv A

private theorem universal (h : AsphericLifts u) [IsFibrant Y]
    (t : Triv X) (k : ContractibleSections Y)
    {p : X ⟶ u ⋙ Y} (hp : IsLan u (ho p))
    {Z : J ⥤ SmallSSet} (b : Triv Z) (f : Z ⟶ Y) [Fibration f] :
    Universal u (pullback p (whiskerLeft u f)) := by
  have s := IsPullback.of_hasPullback p (whiskerLeft u f)
  refine ⟨(covers_shapeProjection_comp_iff h (lan_pullback h hp s)).mpr b, ?_⟩
  intro K _ v hv
  have : IsFibrant (v ⋙ u ⋙ Y) := projective_fibrant_res (X := Y) inferInstance (v ⋙ u)
  have : Fibration (whiskerLeft v (whiskerLeft u f)) :=
    (projective_fibration _).mpr (fun _ => (projective_fibration f).mp inferInstance _)
  apply meet (triv_res t v) (Y := v ⋙ u ⋙ Y) (f := whiskerLeft v (whiskerLeft u f))
    ((hv.unique_iff Y).mpr k) (triv_res b (v ⋙ u))
    (g := whiskerLeft v (pullback.fst _ _)) (q := whiskerLeft v (pullback.snd _ _))
    (p := whiskerLeft v p)
  exact IsPullback.of_forall_isPullback_app (fun _ => s.app _)

private theorem exists_fibrant (h : AsphericLifts u) [IsFibrant Y]
    (k : ContractibleSections Y)
    {p : DerivedHom (pt I) (u ⋙ Y)} (hp : IsLan u p) :
    ∃ P, Universal u P := by
  have : IsFibrant (u ⋙ Y) := projective_fibrant_res inferInstance u
  obtain ⟨X, a, ta, wa⟩ := projective_cover (pt I)
  have := wa.isIso
  obtain ⟨p, e⟩ := projective_surj (ho a ≫ p)
  have hlan : IsLan u (ho p) := by rw [e]; exact hp.pre (ho a)
  obtain ⟨B, b, tb, wb⟩ := projective_cover (pt J)
  obtain ⟨d, -⟩ := projective_surj (ho b ≫ k.choose)
  let q := MorphismProperty.factorizationData
    (trivialCofibrations _) (_root_.HomotopicalAlgebra.fibrations _) d
  have : Fibration q.p := ⟨q.hp⟩
  exact ⟨_, universal h (triv_of_point wa) k hlan
    (triv_target (triv_of_point wb) (a := q.i) q.hi.2) q.p⟩

private theorem exists_universal (h : AsphericLifts u)
    (k : ContractibleSections Y) {p : DerivedHom (pt I) (u ⋙ Y)} (hp : IsLan u p) :
    ∃ P, Universal u P := by
  let a := whiskerLeft Y toKan
  have w : WeakEq a := fun _ => (toKan_trivial _).2
  have := w.isIso
  have : IsFibrant (Y ⋙ kan) :=
    (projective_fibrant _).mpr (fun j =>
      inferInstanceAs (IsFibrant (kan.obj (Y.obj j))))
  exact exists_fibrant h ((ContractibleSections.iso_iff (ho a)).mp k) (hp.post (ho a))

theorem refine (h : AsphericLifts u) {b : K ⥤ J}
    {p : DerivedHom ((const I).obj (⊤_ SmallSSet)) (u ⋙ Y)}
    (hp : IsLan u p) (k : ContractibleSections (b ⋙ Y)) :
    ∃ e : CoverPullback u b, ∀ a : CoverPullback u b,
      ∃ d, Nonempty (d ⟶ e) ∧ Nonempty (d ⟶ a) := by
  have s := StrictPullback.square u b
  obtain ⟨P, hP, lift⟩ :=
    exists_universal (h.pull s) k (hp.base_change h s)
  let e : CoverPullback u b := {
    X := DiagramElements P
    p := shapeProjection P ⋙ StrictPullback.snd u b
    w := shapeProjection P ⋙ StrictPullback.fst u b
    covers := hP
    eqn := congrArg (shapeProjection P ⋙ ·) s.w }
  refine ⟨e, fun a => ?_⟩
  let v := StrictPullback.lift a.w a.p a.eqn
  obtain ⟨A, f, t⟩ := lift v a.covers
  exact ⟨{
    X := DiagramElements A
    p := shapeProjection A ⋙ a.p
    w := shapeProjection A ⋙ a.w
    covers := ((covers_shapeProjection_iff A).mpr t).comp a.covers
    eqn := congrArg (shapeProjection A ⋙ ·) a.eqn
    },
    ⟨⟨diagramElementsMap v f, rfl, rfl⟩⟩,
    ⟨⟨shapeProjection A, rfl, rfl⟩⟩⟩

end CoverConnectedness

instance : CoverConnectednessLaw where
  connected {I J K} _ _ _ {u} h {b} _ _ hp k := by
    obtain ⟨e, s⟩ := CoverConnectedness.refine h hp k
    have : Nonempty (CoverPullback u b) := ⟨e⟩
    have z (a : CoverPullback u b) : Zigzag e a := by
      obtain ⟨_, ⟨f⟩, ⟨g⟩⟩ := s a
      exact (Zigzag.of_hom f).symm.trans (Zigzag.of_hom g)
    exact zigzag_isConnected (fun a b => (z a).symm.trans (z b))

end SimplicialHomotopy

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Functor Category Limits

set_option backward.isDefEq.respectTransparency false

universe w z

variable {C : Type z} [Category.{w} C] [Relative C]
variable {I J K : Type} [SmallCategory I] [SmallCategory J] [SmallCategory K]

open DiagramLocalization

theorem HasPresheafModels.localPresheafModels [HasCofFactorization C] [HasColimitsOfSize.{0, 0} C]
    [CofCategory C] [HasPresheafModels C] :
    HasLocalPresheafModels C := by
  constructor
  intro I _ W X hX
  obtain ⟨T, d, e, k, he⟩ := HasPresheafModels.factor X
  let A := (cofibrantReplacement _).obj (discreteYoneda I)
  let b := d.post (ho (augment.app (discreteYoneda I)))
  have := (weakEq_augment (discreteYoneda I)).isIso
  let g : DerivedHom X (A ⋙ T) := e ≫ inv b
  have hg : IsIso g := by unfold g; infer_instance
  have hA := (Inverts.iso_iff W g).mp hX
  have := (post_localizationMap W k (cofibrant_replacement _) hA).isIso
  exact ⟨_, T, d, g ≫ ho (whiskerRight (localizationMap W A) T), localized_local W A,
      k, by infer_instance⟩

namespace SimplicialHomotopy

open HomotopicalAlgebra MorphismProperty
open scoped OAI.AlgebraicTopology.SimplicialSet.KanTest.KanModel
open scoped OAI.AlgebraicTopology.SimplicialSet.KanTest.ProjectiveModel

theorem hoDiagram_cof_eq : cof (I ⥤ SmallSSet) = cofibrations (I ⥤ SmallSSet) := by
  rw [← llp_eq_of_wfs (_root_.HomotopicalAlgebra.cofibrations _) (trivialFibrations _),
      hoDiagram_tf]
  rfl

theorem diagram_cofibrant_iff (X : I ⥤ SmallSSet) : Cofibrant X ↔ IsCofibrant X := by
  rw [Cofibrant, hoDiagram_cof_eq, isCofibrant_iff, cofibration_iff]

theorem lift_of_comparison
    {A B Y Z Y' Z' : I ⥤ SmallSSet} {i : A ⟶ B} (hi : cof _ i)
    (p : Y ⟶ Z) (q : Y' ⟶ Z') [hp : Fibration p] [hq : Fibration q]
    (a : Y ⟶ Y') (b : Z ⟶ Z') (w : a ≫ q = p ≫ b) (wa : WeakEq a) (wb : WeakEq b)
    (h : HasLiftingProperty i q) :
    HasLiftingProperty i p := by
  have ws : WeakEq (pullback.fst q b) := by
    intro x
    have := (projective_fibration q).mp hq x
    exact right_proper ((IsPullback.of_hasPullback q b).app x) (wb x)
  let d := factorizationData (cof _) (trivialFib _) (pullback.lift a p w)
  have ht : trivialCofibrations _ d.i := by
    refine ⟨(hoDiagram_cof_eq (I := I)) ▸ d.hi, ?_⟩
    change WeakEq d.i
    apply (trivialFib_weakEq d.hp).left.mp
    apply ws.left.mp
    rw [d.fac, pullback.lift_fst]
    exact wa
  rw [← llp_eq_of_wfs (trivialCofibrations _) (_root_.HomotopicalAlgebra.fibrations _)] at ht
  have := ht p hp.1
  have := hi d.p d.hp
  exact (RetractArrow.ofRightLiftingProperty (show d.i ≫ d.p ≫ pullback.snd q b = p from by
    rw [← assoc, d.fac, pullback.lift_snd])).rightLiftingProperty i

variable (W : MorphismProperty I)

def localFib : MorphismProperty (I ⥤ SmallSSet) :=
  fun Y Z p => Fibration p ∧ Inverts W Y ∧ Inverts W Z

private theorem identityRestriction_trivialCof (X : I ⥤ SmallSSet) :
    trivialCofibrations _ ((restrictId SmallSSet W).map (factorEdge W X).i) := by
  let d := factorEdge W X
  constructor
  · rw [← hoDiagram_cof_eq]
    intro _ _ p hp
    rw [(targetAdj SmallSSet W).hasLiftingProperty_iff]
    exact d.hi _ fun _ => hp _
  · have h : WeakEq ((restrictId SmallSSet W).map d.p) := fun _ => (trivialFib_weakEq d.hp).app _
    change WeakEq ((restrictId SmallSSet W).map d.i)
    apply h.left.mp
    rw [← map_comp, d.fac]
    intro i
    exact show WeakEq (X.map (𝟙 i)) from by rw [X.map_id]; exact WeakEq.id _

attribute [local instance] DiagramLocalization.counitIso

theorem stepMap_lift (X : I ⥤ SmallSSet) : (localFib W).llp (stepMap W X) := by
  rintro Y Z p ⟨hp, hY, hZ⟩
  have : HasLiftingProperty ((source W).lan.map (factorEdge W X).i) p := by
    rw [((source W).lanAdjunction SmallSSet).hasLiftingProperty_iff]
    have : Fibration ((restrictSource SmallSSet W).map p) :=
      (projective_fibration _).mpr fun _ => (projective_fibration _).mp hp _
    have : Fibration ((restrictTarget SmallSSet W).map p) :=
      (projective_fibration _).mpr fun _ => (projective_fibration _).mp hp _
    apply lift_of_comparison (factorEdge W X).hi ((restrictSource SmallSSet W).map p)
      ((restrictTarget SmallSSet W).map p)
      (whiskerRight (edge W) Y) (whiskerRight (edge W) Z)
      (NatTrans.ext (funext fun _ => p.naturality _))
      ((inverts_iff W _).mp hY) ((inverts_iff W _).mp hZ)
    rw [← (targetAdj SmallSSet W).hasLiftingProperty_iff]
    have ht := identityRestriction_trivialCof W X
    rw [← llp_eq_of_wfs (trivialCofibrations _) (_root_.HomotopicalAlgebra.fibrations _)] at ht
    exact ht p hp.1
  unfold stepMap
  infer_instance

theorem localizationMap_lift (X : I ⥤ SmallSSet) : (localFib W).llp (localizationMap W X) :=
  localizationMap_prop W (cellular_llp _) (stepMap_lift W) X

open MonoidalCategory CartesianMonoidalCategory

theorem local_prod {Z Y : I ⥤ SmallSSet} (hz : Inverts W Z) (hy : Inverts W Y) :
    Inverts W (Z ⨯ Y) := by
  let e : Z ⊗ Y ≅ Z ⨯ Y :=
    (tensorProductIsBinaryProduct Z Y).conePointUniqueUpToIso (limit.isLimit _)
  have := (WeakEq.iso e.hom).isIso
  exact (Inverts.iso_iff W (ho e.hom)).mp
    (fun _ _ f hf => weakEq_tensor (hz f hf) (hy f hf))

theorem local_unique_fibrant
    {X Y Z : I ⥤ SmallSSet} [IsCofibrant X] [IsCofibrant Y] [IsFibrant Z]
    {i : X ⟶ Y} (hi : (localFib W).llp i) (h : Inverts W Z) :
    Function.Bijective (fun f : DerivedHom Y Z => ho i ≫ f) := by
  constructor
  · intro f g e
    obtain ⟨f, rfl⟩ := projective_surj f
    obtain ⟨g, rfl⟩ := projective_surj g
    dsimp only at e
    rw [← ho_comp, ← ho_comp] at e
    have r :=
      (RightHomotopyRel.iff_map_eq (_root_.HomotopicalAlgebra.weakEquivalences _).Q X Z).mpr e
    obtain ⟨P, gP, ⟨k⟩⟩ := r.exists_good_pathObject
    have w : WeakEq P.ι := (weak_hoDiagram _).mpr inferInstance
    have := w.isIso
    have := hi P.p
      ⟨inferInstance, (Inverts.iso_iff W (ho P.ι)).mp h, local_prod W h h⟩
    have s : CommSq k.h i P.p (prod.lift f g) := ⟨by
      apply prod.hom_ext
      · rw [assoc, assoc, P.p_fst, k.h₀, prod.lift_fst]
      · rw [assoc, assoc, P.p_snd, k.h₁, prod.lift_snd]⟩
    apply (RightHomotopyRel.iff_map_eq (_root_.HomotopicalAlgebra.weakEquivalences _).Q Y Z).mp
    refine ⟨P, ⟨⟨s.lift, ?_, ?_⟩⟩⟩
    · rw [← P.p_fst, ← assoc, s.fac_right, prod.lift_fst]
    · rw [← P.p_snd, ← assoc, s.fac_right, prod.lift_snd]
  · intro f
    obtain ⟨f, rfl⟩ := projective_surj f
    let t : Z ⟶ (const I).obj (⊤_ SmallSSet) := constantTerminal.from Z
    have ht : Fibration t := (isFibrant_iff_of_isTerminal t constantTerminal).mp inferInstance
    have := hi t ⟨ht, h, inverts_const ..⟩
    have s : CommSq f i t (constantTerminal.from Y) := ⟨constantTerminal.hom_ext _ _⟩
    exact ⟨ho s.lift, (ho_comp _ _).symm.trans (congrArg ho s.fac_left)⟩

theorem local_unique {X Y Z : I ⥤ SmallSSet} [IsCofibrant X] [IsCofibrant Y]
    {i : X ⟶ Y} (hi : (localFib W).llp i) (h : Inverts W Z) :
    Function.Bijective (fun f : DerivedHom Y Z => ho i ≫ f) := by
  let d :=
    factorizationData (trivialCofibrations _) (_root_.HomotopicalAlgebra.fibrations _)
      (terminal.from Z)
  have w : WeakEq d.i := d.hi.2
  have := w.isIso
  have := (isFibrant_iff_of_isTerminal d.p terminalIsTerminal).mpr ⟨d.hp⟩
  have e := local_unique_fibrant W hi ((Inverts.iso_iff W (ho d.i)).mp h)
  constructor
  · intro f g eqn
    rw [← cancel_mono (ho d.i)]
    apply e.1
    dsimp only at *
    rw [← assoc, ← assoc, eqn]
  · intro f
    obtain ⟨g, w⟩ := e.2 (f ≫ ho d.i)
    refine ⟨g ≫ inv (ho d.i), ?_⟩
    dsimp only at w ⊢
    rw [← assoc, w, assoc, IsIso.hom_inv_id, comp_id]

instance : HasInverters where
  reflect W X := by
    let A := (cofibrantReplacement _).obj X
    have hx : Cofibrant A := cofibrant_replacement X
    have := (weakEq_augment X).isIso
    have := (diagram_cofibrant_iff A).mp hx
    have := (diagram_cofibrant_iff _).mp (hx.target (cof_localizationMap W A))
    refine ⟨_, inv (ho (augment.app X)) ≫ ho (localizationMap W A), localized_local W A,
        fun Z h => ?_⟩
    have k := local_unique W (localizationMap_lift W A) h
    constructor
    · intro f g e
      dsimp only at e
      rw [assoc, assoc, cancel_epi] at e
      exact k.1 e
    · intro f
      obtain ⟨g, e⟩ := k.2 (ho (augment.app X) ≫ f)
      refine ⟨g, ?_⟩
      dsimp only at e ⊢
      rw [assoc, e, IsIso.inv_hom_id_assoc]

end SimplicialHomotopy

end

end OAI.CategoryTheory.DG
