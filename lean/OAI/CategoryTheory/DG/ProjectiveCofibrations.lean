import Mathlib.CategoryTheory.Adjunction.Evaluation
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import OAI.CategoryTheory.DG.DerivedTensor
import OAI.CategoryTheory.DG.PointedIteration

/-!
We study cofibrations and derived adjunctions in diagram and under categories.
-/

/-! ## Projective structure and left derivator -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Functor

universe v v' v'' u u' u''

set_option backward.isDefEq.respectTransparency false

open Limits MorphismProperty

variable {C : Type u} [Category.{v} C] [HasCofFactorization C]
    {D : Type u'} [Category.{v'} D] [HasCofFactorization D]
    {I J : Type} [SmallCategory I] [SmallCategory J]

def PreservesCof (T : C ⥤ D) : Prop :=
  cof C ≤ (cof D).inverseImage T

theorem PreservesCof.map {T : C ⥤ D} (h : PreservesCof T) {x y : C} {f : x ⟶ y} (hf : cof C f) :
    cof D (T.map f) := h f hf

section
variable [HasInitial C]

theorem cofibrant_of_isInitial {y : C} (hy : IsInitial y) : Cofibrant y := by
  have : IsIso (initial.to y) := ⟨hy.to _, initial.hom_ext .., hy.hom_ext ..⟩
  exact llp_of_isIso _ _

theorem Cofibrant.target {x : C} (hx : Cofibrant x) {y : C} {f : x ⟶ y}
    (hf : cof C f) : Cofibrant y := by
  unfold Cofibrant
  rw [initial.hom_ext (initial.to y) (initial.to x ≫ f)]
  exact (cof C).comp_mem _ _ hx hf

theorem PreservesCof.cofibrant [HasInitial D] {T : C ⥤ D}
    [PreservesColimit (empty.{0} C) T] (h : PreservesCof T) {x : C} (hx : Cofibrant x) :
    Cofibrant (T.obj x) :=
  (cofibrant_of_isInitial (initialIsInitial.isInitialObj T _)).target (h.map hx)

end

section
variable [Relative C] [Relative D]

structure PreservesTrivialCof (T : C ⥤ D) : Prop where
  preservesCof : PreservesCof T
  trivial : cof C ⊓ equivs C ≤ (cof D ⊓ equivs D).inverseImage T

namespace PreservesTrivialCof
variable {T : C ⥤ D} (h : PreservesTrivialCof T)
include h

theorem weakEq {x y : C} {f : x ⟶ y} (hf : cof C f) (wf : WeakEq f) :
    WeakEq (T.map f) :=
  (h.trivial f ⟨hf, wf⟩).2

theorem iso {S : C ⥤ D} (e : T ≅ S) : PreservesTrivialCof S := by
  have a : PreservesCof S := by
    intro x y f hf
    let j : Arrow.mk (T.map f) ≅ Arrow.mk (S.map f) :=
      Arrow.isoMk (e.app x) (e.app y) (e.hom.naturality f).symm
    exact ((cof D).arrow_mk_iso_iff j).mp (h.preservesCof f hf)
  refine ⟨a, ?_⟩
  intro x y f hf
  refine ⟨a.map hf.1, ?_⟩
  change WeakEq (S.map f)
  rw [← (WeakEq.iso (e.hom.app x)).right, ← e.hom.naturality]
  exact (h.weakEq hf.1 hf.2).comp (WeakEq.iso _)

variable [CofCategory C] [HasInitial C] [HasPushouts C]

theorem brown {x y : C} (hx : Cofibrant x) (hy : Cofibrant y) {f : x ⟶ y} (wf : WeakEq f) :
    WeakEq (T.map f) :=
  cofibrationAxioms.brown T (fun _ _ _ _ => h.weakEq) hx hy wf

theorem universalArrow {R : D ⥤ C} (adj : T ⊣ R) (d : Homotopical R) {x : C} (hx : Cofibrant x) :
    UniversalArrow d.hoAction (ho (adj.unit.app x)) :=
  hx.universalArrow adj d (fun _ _ _ _ => h.weakEq)

end PreservesTrivialCof
end

variable [HasColimitsOfSize.{0, 0} C] [HasColimitsOfSize.{0, 0} D]

def adjunctionFamilyHoDiagram (I : Type) [SmallCategory I] (C : Type u) [Category.{v} C]
    [HasColimitsOfSize.{0, 0} C] : AdjunctionFamily (I ⥤ C) (fun _ : I => C) where
  R i := (evaluation I C).obj i
  L i := evaluationLeftAdjoint C i
  adj i := evaluationAdjunctionRight _ i

omit [HasCofFactorization C] in
local instance (i : I) : PreservesColimitsOfShape ℕ ((adjunctionFamilyHoDiagram I C).R i) :=
  inferInstanceAs (PreservesColimitsOfShape ℕ ((evaluation I C).obj i))

instance : HasCofFactorization (I ⥤ C) := (adjunctionFamilyHoDiagram I C).projective

theorem trivialFib_iff_app {X Y : I ⥤ C} (f : X ⟶ Y) :
    trivialFib _ f ↔ ∀ i, trivialFib C (f.app i) := Iff.rfl

theorem preservesCof_free (i : I) : PreservesCof (evaluationLeftAdjoint C i) :=
  (adjunctionFamilyHoDiagram I C).preserves_leftClass i

theorem hoDiagram_generated {M : MorphismProperty (I ⥤ C)}
    (h : Cellular M)
    (g : ∀ i, cof C ≤ M.inverseImage (evaluationLeftAdjoint C i)) :
    cof _ ≤ M :=
  (adjunctionFamilyHoDiagram I C).generated h g

theorem preservesCof_hoDiagram {T : (I ⥤ C) ⥤ D} (h : PreservesConnectedColimits T)
    (g : ∀ i, PreservesCof (evaluationLeftAdjoint C i ⋙ T)) :
    PreservesCof T :=
  hoDiagram_generated (cellular_cof.pull h) g

omit [HasCofFactorization C] in
theorem evaluationLeft_map (i j : I) {x y : C} (f : x ⟶ y) :
    ((evaluationLeftAdjoint C i).map f).app j =
      colimMap (Discrete.natTrans (F := Discrete.functor (fun _ : i ⟶ j => x))
        (G := Discrete.functor (fun _ => y)) (fun _ => f)) := rfl

omit [HasCofFactorization C] in
theorem preservesConnectedColimits_eval (j : I) :
    PreservesConnectedColimits ((evaluation I C).obj j) :=
  fun _ _ _ => inferInstance

theorem preservesCof_eval (j : I) : PreservesCof ((evaluation I C).obj j) := by
  apply preservesCof_hoDiagram (preservesConnectedColimits_eval j)
  intro i _ _ f hf
  change cof C (((evaluationLeftAdjoint C i).map f).app j)
  rw [evaluationLeft_map]
  exact MorphismProperty.colimMap _ (fun _ => hf)

theorem cof_app {X Y : I ⥤ C} {f : X ⟶ Y} (hf : cof _ f) (j : I) :
    cof C (f.app j) :=
  (preservesCof_eval j).map hf

theorem Cofibrant.obj {X : I ⥤ C} (h : Cofibrant X) (i : I) : Cofibrant (X.obj i) :=
  (preservesCof_eval i).cofibrant h

variable [Relative C]

instance [LeftProper C] : LeftProper (I ⥤ C) where
  cobase s hf wf j :=
    LeftProper.cobase (s.map ((evaluation I C).obj j)) (cof_app hf j) (wf j)

variable [CofCategory C]

instance : CofCategory (I ⥤ C) :=
  cofCategory_detect (fun i => (evaluation I C).obj i) preservesConnectedColimits_eval
    (fun _ _ _ => Iff.rfl) (fun _ _ _ hf i => trivialFib_weakEq (hf i)) preservesCof_eval

instance (priority := 100) : PointwiseConservative C where
  pointwise {I} _ _ _ f hf := by
    refine cofibrationAxioms.reflect (fun i : I => (hoEval i).functor) ?_ f hf
    intro _ _ g hg i
    apply CofCategory.sat (g.app i)
    rw [← hoEval_ho]
    exact hg i

theorem preservesTrivialCof_free (i : I) : PreservesTrivialCof (evaluationLeftAdjoint C i) where
  preservesCof := preservesCof_free i
  trivial _ _ f hf := by
    refine ⟨(preservesCof_free i).map hf.1, fun j => ?_⟩
    have : IsStableUnderCoproducts.{0} (cof C ⊓ equivs C) := CofCategory.coprod
    change WeakEq (((evaluationLeftAdjoint C i).map f).app j)
    rw [evaluationLeft_map]
    suffices (cof C ⊓ equivs C) _ by exact this.2
    exact MorphismProperty.colimMap _ (fun _ => hf)

theorem hoDiagram_trivial_generated {M : MorphismProperty (I ⥤ C)}
    (h : Cellular M)
    (g : ∀ i, cof C ⊓ equivs C ≤ M.inverseImage (evaluationLeftAdjoint C i)) :
    cof _ ⊓ equivs _ ≤ M :=
  le_trans ((adjunctionFamilyHoDiagram I C).trivial_generated
    (fun i _ _ _ w => WeakEq.app w i) (h.inf cellular_trivial) (fun _ _ _ a => a.2.2)
    (fun i _ _ _ a => ⟨g i _ a, (preservesTrivialCof_free i).trivial _ a⟩)) inf_le_left

variable [Relative D] [CofCategory D]

theorem preservesTrivialCof_hoDiagram {T : (I ⥤ C) ⥤ D} (h : PreservesConnectedColimits T)
    (g : ∀ i, PreservesTrivialCof (evaluationLeftAdjoint C i ⋙ T)) : PreservesTrivialCof T where
  preservesCof := preservesCof_hoDiagram h (fun i => (g i).preservesCof)
  trivial := hoDiagram_trivial_generated (cellular_trivial.pull h) (fun i => (g i).trivial)

theorem preservesTrivialCof_colim : PreservesTrivialCof (colim : (I ⥤ C) ⥤ C) := by
  apply preservesTrivialCof_hoDiagram (PreservesConnectedColimits.of_preserves _)
  intro i
  have h : PreservesTrivialCof (𝟭 C) := ⟨le_rfl, le_rfl⟩
  exact h.iso (Adjunction.leftAdjointUniq Adjunction.id
    ((evaluationAdjunctionRight C i).comp colimConstAdj))

theorem preservesTrivialCof_lan (u : I ⥤ J) : PreservesTrivialCof (u.lan (H := C)) := by
  have : PreservesColimitsOfSize.{0, 0} (u.lan (H := C)) :=
    (u.lanAdjunction C).leftAdjoint_preservesColimits
  apply preservesTrivialCof_hoDiagram (PreservesConnectedColimits.of_preserves _)
  intro i
  exact (preservesTrivialCof_free (u.obj i)).iso
    ((evaluationAdjunctionRight C (u.obj i)).leftAdjointUniq
      ((evaluationAdjunctionRight C i).comp (u.lanAdjunction C)))

namespace Cofibrant

variable {X : I ⥤ C} (h : Cofibrant X)
include h

theorem colimit : IsHocolim (ho (colimit.cocone X).ι) :=
  preservesTrivialCof_colim.universalArrow colimConstAdj (fun _ _ _ w _ => w) h

theorem isCocone {c : Cocone X} (hc : IsColimit c) : IsHocolim (ho c.ι) := by
  let i := (Limits.colimit.isColimit X).coconePointUniqueUpToIso hc
  have := (WeakEq.iso i.hom).isIso
  have a := h.colimit.post (ho i.hom)
  have e : (Limits.colimit.cocone X).ι ≫ (const I).map i.hom = c.ι := by
    ext j
    exact colimit.ι_desc _ _
  rwa [hoConst_ho, ← ho_comp, e] at a

theorem lanUnit (u : I ⥤ J) :
    IsLan u (ho (u.lanUnit.app X)) := by
  rw [← lanAdjunction_unit]
  exact (preservesTrivialCof_lan u).universalArrow (u.lanAdjunction C)
    (fun _ _ _ w i => w (u.obj i)) h

end Cofibrant

structure CorepresentableBasis (u : I ⥤ J) (j : J) where
  Slot : Type
  representingObj : Slot → I
  leg : ∀ s, j ⟶ u.obj (representingObj s)
  basis (i : I) : Function.Bijective
    (fun a : Σ s, representingObj s ⟶ i => leg a.1 ≫ u.map a.2)

namespace CorepresentableBasis

variable {u : I ⥤ J} {j : J} (B : CorepresentableBasis u j)

omit [Relative C] [CofCategory C] [HasCofFactorization C] in
section

abbrev Row (u : I ⥤ J) (j : J) (C : Type v') [Category.{u'} C]
    [HasColimitsOfSize.{0, 0} C] : C ⥤ I ⥤ C :=
  evaluationLeftAdjoint C j ⋙ (whiskeringLeft I J C).obj u

variable {x y : C} {Y : I ⥤ C}

def enter (a : (Row u j C).obj x ⟶ Y) (s : B.Slot) :
    x ⟶ Y.obj (B.representingObj s) :=
  Sigma.ι (fun _ => x) (B.leg s) ≫ a.app _

theorem enter_representingObj (a : (Row u j C).obj x ⟶ Y) (s : B.Slot)
    {i : I} (r : B.representingObj s ⟶ i) :
    B.enter a s ≫ Y.map r =
      Sigma.ι (fun _ => x) (B.leg s ≫ u.map r) ≫ a.app _ := by
  rw [enter, assoc, ← a.naturality]
  exact Sigma.ι_comp_desc_assoc _ _ _

theorem ext (a b : (Row u j C).obj x ⟶ Y)
    (h : ∀ s, B.enter a s = B.enter b s) : a = b := by
  ext i
  apply Sigma.hom_ext
  intro g
  obtain ⟨⟨s, r⟩, rfl⟩ := (B.basis i).2 g
  rw [← B.enter_representingObj, ← B.enter_representingObj, h]

theorem desc (g : ∀ s, x ⟶ Y.obj (B.representingObj s)) :
    ∃ a : (Row u j C).obj x ⟶ Y, ∀ s, B.enter a s = g s := by
  choose r hr using (fun i => (B.basis i).2)
  let a (i : I) : ((Row u j C).obj x).obj i ⟶ Y.obj i :=
    Sigma.desc (fun f => g (r i f).1 ≫ Y.map (r i f).2)
  have spec (i : I) (s : B.Slot) (k : B.representingObj s ⟶ i) :
      Sigma.ι (fun _ => x) (B.leg s ≫ u.map k) ≫ a i = g s ≫ Y.map k := by
    unfold a
    rw [Sigma.ι_comp_desc,
      show r i (B.leg s ≫ u.map k) = ⟨s, k⟩ from (B.basis i).1 (hr _ _)]
  refine ⟨⟨a, ?_⟩, ?_⟩
  · intro i i' h
    apply Sigma.hom_ext
    intro f
    obtain ⟨⟨s, k⟩, rfl⟩ := (B.basis i).2 f
    erw [Sigma.ι_comp_desc_assoc, assoc, ← u.map_comp, spec, ← assoc, spec, Y.map_comp, assoc]
  · intro s
    simpa only [CategoryTheory.Functor.map_id, comp_id] using! spec _ s (𝟙 _)

theorem enter_pre (f : x ⟶ y) (a : (Row u j C).obj y ⟶ Y) (s : B.Slot) :
    B.enter ((Row u j C).map f ≫ a) s = f ≫ B.enter a s := by
  erw [enter, enter, NatTrans.comp_app, Sigma.ι_comp_desc_assoc, assoc]

theorem enter_post (a : (Row u j C).obj x ⟶ Y) {Z : I ⥤ C} (p : Y ⟶ Z) (s : B.Slot) :
    B.enter (a ≫ p) s = B.enter a s ≫ p.app (B.representingObj s) :=
  (assoc ..).symm

end

omit [Relative C] [CofCategory C] in
theorem row (B : CorepresentableBasis u j) : PreservesCof (Row u j C) := by
  intro _ _ f hf Y Z p hp
  constructor
  intro a b sq
  have h (s : B.Slot) : HasLiftingProperty f (p.app (B.representingObj s)) :=
    hf _ (hp _)
  let t (s : B.Slot) : CommSq (B.enter a s) f (p.app (B.representingObj s)) (B.enter b s) :=
    ⟨by rw [← B.enter_post, ← B.enter_pre, sq.w]⟩
  obtain ⟨g, hg⟩ := B.desc (fun s => (t s).lift)
  refine ⟨⟨g, B.ext _ _ ?_, B.ext _ _ ?_⟩⟩
  · intro s; rw [B.enter_pre, hg, (t s).fac_left]
  · intro s; rw [B.enter_post, hg, (t s).fac_right]

end CorepresentableBasis

omit [Relative C] [CofCategory C] in
theorem preservesCof_res (u : I ⥤ J) (h : ∀ j, Nonempty (CorepresentableBasis u j)) :
    PreservesCof ((whiskeringLeft I J C).obj u) :=
  preservesCof_hoDiagram (fun _ _ _ => inferInstance) (fun j => (h j).some.row)

/-- Restriction to a comma piece preserves free diagrams. -/
def CorepresentableBasis.comma (u : I ⥤ J) (j : J) (i : I) :
    CorepresentableBasis (CostructuredArrow.proj u j) i where
  Slot := u.obj i ⟶ j
  representingObj s := CostructuredArrow.mk s
  leg _ := 𝟙 i
  basis a := by
    constructor
    · rintro ⟨s, g⟩ ⟨t, k⟩ e
      change 𝟙 i ≫ g.left = 𝟙 i ≫ k.left at e
      rw [id_comp, id_comp] at e
      have h : s = t :=
        (CostructuredArrow.w g).symm.trans
          ((congrArg (fun r => u.map r ≫ a.hom) e).trans (CostructuredArrow.w k))
      subst t
      congr
      exact CostructuredArrow.hom_ext _ _ e
    · intro f
      exact ⟨⟨u.map f ≫ a.hom, CostructuredArrow.homMk f rfl⟩, id_comp _⟩

omit [Relative C] [CofCategory C] in
theorem Cofibrant.comma (u : I ⥤ J) (j : J) {X : I ⥤ C} (h : Cofibrant X) :
    Cofibrant (CostructuredArrow.proj u j ⋙ X) :=
  (preservesCof_res _ (fun i => ⟨CorepresentableBasis.comma u j i⟩)).cofibrant h

theorem Cofibrant.leftAt (u : I ⥤ J) {X : I ⥤ C} {Y : J ⥤ C} (h : Cofibrant X)
    (f : X ⟶ u ⋙ Y) (hf : Y.IsLeftKanExtension f) (j : J) :
    IsHocolim (leftAt u (ho f) j) := by
  rw [DG.leftAt, res_ho, ← ho_comp]
  exact (h.comma u j).isCocone
    (isPointwiseLeftKanExtensionOfIsLeftKanExtension Y f j)

instance (priority := 100) : ExtendsLeft C where
  local_lan u X := by
    refine ⟨_, _, ((cofibrant_replacement X).lanUnit u).pre (inv (ho (augment.app X))), ?_⟩
    intro j
    rw [leftAt, HoAction.comp, assoc]
    exact ((cofibrant_replacement X).leftAt u (u.lanUnit.app _) inferInstance j).pre _
  cone X := ⟨_, _, (cofibrant_replacement X).colimit.pre (inv (ho (augment.app X)))⟩

theorem Cofibrant.isLan (u : I ⥤ J) {X : I ⥤ C} {Y : J ⥤ C} (h : Cofibrant X)
    (f : X ⟶ u ⋙ Y) (hf : Y.IsLeftKanExtension f) :
    IsLan u (ho f) :=
  (isLan_iff u _).mpr (h.leftAt u f hf)

end

end OAI.CategoryTheory.DG

/-! ## Under categories and relative calculation of derived adjoints -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Functor

universe v v' v'' u u' u''

set_option backward.isDefEq.respectTransparency false

open Limits MorphismProperty

theorem UniversalArrow.pre_iso_iff
    {M : Type u} [Category.{v} M] [Relative M] {N : Type u'} [Category.{v'} N] [Relative N]
    {F : M → N} {t : HoAction F} {w x : N} {Y : M} (a : DerivedHom w x) [IsIso a]
      {b : DerivedHom x (F Y)} :
    UniversalArrow t (a ≫ b) ↔ UniversalArrow t b :=
  ⟨fun h => by simpa using h.pre (inv a), fun h => h.pre a⟩

variable {C : Type u} [Category.{v} C]

instance [Relative C] (x : C) : Relative (Under x) :=
  Relative.via (Under.forget x)

theorem homotopical_under [Relative C] (x : C) : Homotopical (Under.forget x) :=
  fun _ _ _ w => w

theorem preservesConnectedColimits_under (x : C) : PreservesConnectedColimits (Under.forget x) :=
  fun _ _ _ => inferInstance

variable [HasColimitsOfSize.{0, 0} C]

def adjunctionFamilyUnder (x : C) : AdjunctionFamily (Under x) (fun _ : Unit => C) :=
  ⟨fun _ => Under.forget x, fun _ => Under.costar x, fun _ => Under.costarAdjForget x⟩

variable [HasCofFactorization C]

instance (x : C) : HasCofFactorization (Under x) :=
  letI : ∀ i, PreservesColimitsOfShape ℕ ((adjunctionFamilyUnder x).R i) :=
    fun _ => preservesConnectedColimits_under x ℕ
  (adjunctionFamilyUnder x).projective

variable {x : C}

theorem cof_under {A B : Under x} (f : A ⟶ B) :
    cof _ f ↔ cof C f.right := by
  constructor
  · intro hf _ _ p hp
    constructor
    intro a b s
    let t : Under.mk (A.hom ≫ a) ⟶ Under.mk (B.hom ≫ b) :=
      Under.homMk p (by change (_ ≫ _) ≫ _ = _ ≫ _; rw [assoc, s.w, ← assoc, Under.w])
    let q : CommSq (Under.homMk a rfl) f t (Under.homMk b rfl) :=
      ⟨by ext; exact s.w⟩
    have := hf t (fun _ => hp)
    exact ⟨⟨q.lift.right, congrArg (fun g => g.right) q.fac_left,
      congrArg (fun g => g.right) q.fac_right⟩⟩
  · intro hf _ _ p hp
    constructor
    intro a b s
    let q : CommSq a.right f.right p.right b.right :=
      ⟨congrArg (fun g => g.right) s.w⟩
    have := hf p.right (hp ())
    exact ⟨⟨Under.homMk q.lift (by rw [← Under.w f, assoc, q.fac_left, Under.w]),
      by ext; exact q.fac_left, by ext; exact q.fac_right⟩⟩

theorem preservesCof_under (x : C) : PreservesCof (Under.forget x) :=
  fun _ _ f => (cof_under f).mp

theorem cofibrant_under (A : Under x) : Cofibrant A ↔ cof C A.hom := by
  let f : Under.mk (𝟙 x) ⟶ A := Under.homMk A.hom (id_comp _)
  let g := (initialIsInitial.uniqueUpToIso (Under.mkIdInitial (X := x)))
  constructor
  · intro h
    suffices cof _ f from (cof_under f).mp this
    rw [Under.mkIdInitial.hom_ext f (g.inv ≫ initial.to A)]
    exact (cof _).comp_mem _ _ (llp_of_isIso _ _) h
  · intro h
    exact (cofibrant_of_isInitial Under.mkIdInitial).target ((cof_under f).mpr h)

instance [Relative C] [LeftProper C] (x : C) : LeftProper (Under x) where
  cobase s hf w :=
    LeftProper.cobase (C := C) (s.map (Under.forget x)) ((preservesCof_under x).map hf) w

variable [Relative C] [CofCategory C]

instance (x : C) : CofCategory (Under x) :=
  cofCategory_detect (fun _ : Unit => Under.forget x)
    (fun _ => preservesConnectedColimits_under x) (fun _ _ _ => ⟨fun w _ => w, fun w => w ()⟩)
    (fun _ _ _ h => trivialFib_weakEq (C := C) (h ())) (fun _ => preservesCof_under x)

omit [Relative C] [HasCofFactorization C] [CofCategory C] in
theorem pushout_under {A B : Under x} (f : A ⟶ B) {y : C} (u : x ⟶ y) :
    IsPushout f.right (pushout.inl A.hom u) (pushout.inl B.hom u)
      ((Under.pushout u).map f).right := by
  refine IsPushout.of_left ?_ ?_ (IsPushout.of_hasPushout A.hom u)
  · erw [Under.w f, Under.w ((Under.pushout u).map f)]
    exact IsPushout.of_hasPushout _ _
  · exact (pushout.inl_desc ..).symm

theorem preservesTrivialCof_pushout {y : C} (u : x ⟶ y) :
    PreservesTrivialCof (Under.pushout u) where
  preservesCof _ _ f hf := (cof_under _).mpr (IsStableUnderCobaseChange.of_isPushout
    (pushout_under f u).flip ((cof_under f).mp hf))
  trivial _ _ f hf := by
    have : (cof C ⊓ equivs C).IsStableUnderCobaseChange := CofCategory.push
    have h := IsStableUnderCobaseChange.of_isPushout (P := cof C ⊓ equivs C)
      (pushout_under f u).flip ⟨(cof_under f).mp hf.1, hf.2⟩
    exact ⟨(cof_under _).mpr h.1, h.2⟩

namespace PreservesTrivialCof
variable {D : Type u'} [Category.{v'} D] [HasCofFactorization D] [HasColimitsOfSize.{0, 0} D]
    [Relative D] {T : C ⥤ D} (h : PreservesTrivialCof T)

omit [CofCategory C] in
theorem under (h : PreservesTrivialCof T) (x : C) :
    PreservesTrivialCof (Under.post (X := x) T) where
  preservesCof _ _ f hf := (cof_under _).mpr (h.preservesCof.map ((cof_under f).mp hf))
  trivial _ _ f hf :=
    let c := h.trivial f.right ⟨(cof_under f).mp hf.1, hf.2⟩
    ⟨(cof_under _).mpr c.1, c.2⟩

variable [CofCategory D] {R : D ⥤ C} (adj : T ⊣ R) (d : Homotopical R)
include h

omit [HasColimitsOfSize.{0, 0} D] in
/-- To compute a derived left adjoint at `A`, given strict leg `u`, one can free resolve. -/
theorem universalArrow_iff {A' A : C} {q : A' ⟶ A} (b : Cofibrant A') (w : WeakEq q)
    {X : D} (u : T.obj A ⟶ X) :
    UniversalArrow d.hoAction (ho (adj.unit.app A ≫ R.map u)) ↔ WeakEq (T.map q ≫ u) := by
  have := w.isIso
  have eq : ho q ≫ ho (adj.unit.app A ≫ R.map u) =
      ho (adj.unit.app A') ≫ d.hoAction (ho (T.map q ≫ u)) := by
    rw [Homotopical.hoAction_apply, Homotopical.map_ho, ← ho_comp, ← ho_comp, R.map_comp, ← assoc]
    erw [adj.unit.naturality q, assoc]
    rfl
  rw [← UniversalArrow.pre_iso_iff (ho q), eq, (h.universalArrow adj d b).post_iff]
  exact ⟨CofCategory.sat _, WeakEq.isIso⟩

/-- Relative calculation. A pushout extends a derived unit. -/
theorem universalArrow_push [LeftProper C] [LeftProper D]
    {A B : C} {φ : A ⟶ B} {X Y : D} {u : T.obj A ⟶ X}
    {v : T.obj B ⟶ Y} {j : X ⟶ Y}
    (P : IsPushout (T.map φ) u v j) (hφ : cof C φ)
    (hu : UniversalArrow d.hoAction (ho (adj.unit.app A ≫ R.map u))) :
    UniversalArrow d.hoAction (ho (adj.unit.app B ≫ R.map v)) := by
  obtain ⟨A', q, b, w⟩ : ∃ (A' : C) (q : A' ⟶ A), Cofibrant A' ∧ WeakEq q :=
    ⟨_, _, cofibrant_replacement A, weakEq_augment A⟩
  obtain ⟨B', i, p, e, hi, hp⟩ := factorizationData (cof C) (trivialFib C) (q ≫ φ)
  have wx := (h.universalArrow_iff adj d b w u).mp hu
  rw [h.universalArrow_iff adj d (b.target hi) (trivialFib_weakEq hp) v]

  let k : Under.mk (pushout.inr i q) ⟶ Under.mk φ :=
    Under.homMk (pushout.desc p φ e) (pushout.inr_desc ..)
  have ek : pushout.inl i q ≫ k.right = p := pushout.inl_desc ..
  have wk : WeakEq k.right := by
    apply (LeftProper.cobase (IsPushout.of_hasPushout i q) hi w).right.mp
    rw [ek]
    exact trivialFib_weakEq hp
  have ha := (cof C).pushout_inr i q hi

  -- Map by T and then push out along u.
  let f := (Under.post T).map k
  have wf : WeakEq f :=
    (h.under A).brown ((cofibrant_under _).mpr ha) ((cofibrant_under _).mpr hφ) (f := k) wk
  have wn := (preservesTrivialCof_pushout u).brown
    ((cofibrant_under _).mpr (h.preservesCof.map ha)) ((cofibrant_under _).mpr (h.preservesCof.map hφ)) wf

  have : PreservesColimitsOfSize.{0, 0} T := adj.leftAdjoint_preservesColimits

  have paste := ((IsPushout.of_hasPushout i q).map T).paste_vert (IsPushout.of_hasPushout _ u)
  have wl := LeftProper.cobase paste (h.preservesCof.map hi) wx
  have tot := wl.comp ((show WeakEq ((Under.pushout u).map f).right from wn).comp
    (WeakEq.iso P.isoPushout.inv))
  have t := (pushout_under f u).w
  erw [assoc, ← assoc (pushout.inl _ _) _ _, ← t, assoc,
    P.inl_isoPushout_inv] at tot
  rw [← ek, T.map_comp, assoc]
  exact tot

end PreservesTrivialCof

end

end OAI.CategoryTheory.DG
