import Mathlib.CategoryTheory.Adjunction.Whiskering
import OAI.CategoryTheory.DG.MonoidalInvolution
import OAI.Geometry.Skein.WeightedTangle.PortAction.KanExtension

/-!
Common replacements and a model adjunction compare diagrams with a reflection symmetry.
-/

namespace OAI.Geometry.Skein.WeightedTangle.PortAction

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG _root_.CategoryTheory Category Functor Limits

universe v u

structure ReplacementSystem (C : Type u) [Category.{v} C] [Relative C] where
  cofibrant : C → Prop
  inflate : MorphismProperty C
  fine : MorphismProperty C
  good : C → Prop
  refresh (Y : C) : ∃ (X : C) (f : X ⟶ Y), cofibrant X ∧ fine f
  replace {X Y : C} (f : X ⟶ Y) (hx : cofibrant X) :
    ∃ (Z : C) (i : X ⟶ Z) (p : Z ⟶ Y), cofibrant Z ∧ inflate i ∧ fine p ∧ i ≫ p = f
  clean {X Y U V : C} {i : X ⟶ Y} {f : X ⟶ U} {g : Y ⟶ V} {j : U ⟶ V} :
    IsPushout i f g j → inflate i → WeakEq f → WeakEq g
  fine_we {X Y : C} {f : X ⟶ Y} : fine f → WeakEq f
  good_iff {X Y : C} {f : X ⟶ Y} : WeakEq f → (good X ↔ good Y)

variable {P A B T : Type u}
  [Category.{v} P] [Relative P]
  [Category.{v} A] [Relative A]
  [Category.{v} B] [Relative B]
  [Category.{v} T] [Relative T]

structure ModelAdjunction (π : ReplacementSystem P) (α : ReplacementSystem A) where
  L : P ⥤ A
  R : A ⥤ P
  adj : L ⊣ R

  derives : Homotopical R
  good {Y : A} : α.good Y → π.good (R.obj Y)
  preservesCofibrancy {X : P} : π.cofibrant X → α.cofibrant (L.obj X)
  inflate {X Y : P} {f : X ⟶ Y} : π.inflate f → α.inflate (L.map f)

variable {π : ReplacementSystem P} {α : ReplacementSystem A} {β : ReplacementSystem B}
  {τ : ReplacementSystem T}

structure ModelAdjunction.DetectsEquivalences (a : ModelAdjunction π α) : Prop where
  gives {Y : A} : π.good (a.R.obj Y) → α.good Y
  detects {X Y : A} {f : X ⟶ Y} : WeakEq (a.R.map f) → WeakEq f
  unit {X : P} : π.cofibrant X → π.good X → WeakEq (a.adj.unit.app X)

namespace CommonModel

variable (a : ModelAdjunction π α) (b : ModelAdjunction π β) (p : ModelAdjunction α τ)
  (q : ModelAdjunction β τ)
  (e : q.R ⋙ b.R ≅ p.R ⋙ a.R) {X : A} {Y : B} (f : b.R.obj Y ⟶ a.R.obj X)

structure IntermediateModel where
  Z : P
  U : A
  z : Z ⟶ b.R.obj Y
  u : U ⟶ X
  t : Z ⟶ a.R.obj U
  F : T
  y : U ⟶ p.R.obj F
  lift : Y ⟶ q.R.obj F
  src : z ≫ f = t ≫ a.R.map u
  tgt : z ≫ b.R.map lift ≫ e.hom.app F = t ≫ a.R.map y
  fine : π.fine z
  source : WeakEq u
  target : WeakEq y
  we : WeakEq lift
  good : τ.good F

def bar := (a.adj.comp p.adj).leftAdjointUniq ((b.adj.comp q.adj).ofNatIsoRight e)

lemma adjoint_square {Z : P} {U : A} {F : T}
    (i : a.L.obj Z ⟶ U) (j : b.L.obj Z ⟶ Y)
    (l : p.L.obj U ⟶ F) (r : q.L.obj Y ⟶ F)
    (sq : p.L.map i ≫ l = ((bar a b p q e).hom.app Z ≫ q.L.map j) ≫ r) :
    b.adj.homEquiv _ _ j ≫ b.R.map (q.adj.homEquiv _ _ r) ≫ e.hom.app F =
      a.adj.homEquiv _ _ i ≫ a.R.map (p.adj.homEquiv _ _ l) := by
  have h := congrArg ((a.adj.comp p.adj).homEquiv Z F) sq
  erw [assoc, Adjunction.homEquiv_naturality_right _ ((bar a b p q e).hom.app Z), bar,
    Adjunction.homEquiv_leftAdjointUniq_hom_app,
    ← Adjunction.homEquiv_unit, Adjunction.homEquiv_ofNatIsoRight_apply] at h
  simp only [Adjunction.comp_homEquiv] at h
  rw [← assoc, ← Adjunction.homEquiv_naturality_right,
    ← Adjunction.homEquiv_naturality_left,
    ← Adjunction.homEquiv_naturality_right _ i,
    ← Adjunction.homEquiv_naturality_left]
  exact h.symm

lemma exists_intermediate [HasPushouts T]
    (hb : b.DetectsEquivalences) (hp : p.DetectsEquivalences) (hq : Homotopical q.L)
    (hx : α.good X) (hy : β.good Y) (wf : WeakEq f) :
    Nonempty (IntermediateModel a b p q e f) := by
  obtain ⟨Z, z, nz, sz⟩ := π.refresh (b.R.obj Y)
  have wz := π.fine_we sz

  obtain ⟨U, i, u, nu, wi, su, fac⟩ :=
    α.replace ((a.adj.homEquiv _ _).symm (z ≫ f)) (a.preservesCofibrancy nz)
  let j := (b.adj.homEquiv _ _).symm z
  have wj : WeakEq j := by
    have m := hb.unit nz ((π.good_iff wz).mpr (b.good hy))
    refine hb.detects (m.right.mp ?_)
    erw [← b.adj.homEquiv_unit _ _ j, show b.adj.homEquiv _ _ j = z from Equiv.apply_symm_apply _ _]
    exact wz
  let d := (bar a b p q e).hom.app Z ≫ q.L.map j
  have wd : WeakEq d := (WeakEq.iso _).comp (hq wj)
  let l := pushout.inl (p.L.map i) d
  let r := pushout.inr (p.L.map i) d
  let t := a.adj.homEquiv _ _ i
  let y := p.adj.homEquiv _ _ l
  let lift := q.adj.homEquiv _ _ r
  have src : z ≫ f = t ≫ a.R.map u := by
    unfold t
    rw [← Adjunction.homEquiv_naturality_right, fac, Equiv.apply_symm_apply]
  have tgt : z ≫ b.R.map lift ≫ e.hom.app _ = t ≫ a.R.map y := by
    have h := adjoint_square a b p q e i j l r pushout.condition
    unfold j at h
    rw [Equiv.apply_symm_apply] at h
    exact h
  have wu := α.fine_we su
  have gu := (α.good_iff wu).mpr hx
  have wt : WeakEq t := (a.derives wu).left.mp (src ▸ wz.comp wf)
  have wl : WeakEq l := τ.clean (IsPushout.of_hasPushout _ _) (p.inflate wi) wd

  have wy : WeakEq y := by
    rw [show y = _ from p.adj.homEquiv_unit _ _ l]
    exact (hp.unit nu gu).comp (p.derives wl)
  refine ⟨Z, U, z, u, t, _, y, lift, src, tgt, sz, wu, wy, hb.detects ?_,
      hp.gives ((α.good_iff wy).mp gu)⟩
  refine (WeakEq.iso (e.hom.app _)).left.mp (wz.right.mp ?_)
  rw [tgt]
  exact wt.comp (a.derives wy)

end CommonModel

end

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG _root_.CategoryTheory Category Functor Limits

universe v u

@[implicit_reducible] def relativeCluster {D : Type u} [Category.{v} D] [Relative D]
    (r : InvolutionData D) :
    Relative r.EquivariantObj := Relative.via r.forget

attribute [local instance] relativeCluster
open MorphismProperty OAI.CategoryTheory.DG.SplitDiagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [HasColimitsOfSize.{0, 0} C] [HasLimitsOfSize.{0, 0} C]
  [Relative C] [RelativeTensor C] [HasCofFactorization C] [MatchingAcyclicity C] [CofCategory C]
    [LeftProper C]
  {t : MonoidalInvolution C} (ht : t.toInvolutionData.Preserves (trivialFib C))
  (J : Type) [SmallCategory J]

universe a b r q

section Large
variable {I K : Type} [SmallCategory I] [SmallCategory K]
  {A : I → Type a} [∀ i, SubstitutionSystem.{r} (A i)] [IndexedSubstitution A]
  {B : K → Type b} [∀ k, SubstitutionSystem.{q} (B k)] [IndexedSubstitution B]

abbrev EquivariantModels (t : MonoidalInvolution C) (i : CutInvolution (TotalContext A)) :=
  (t.diagramInvolution i).EquivariantObj

abbrev EquivariantDiagram (t : MonoidalInvolution C) (i : CutInvolution (TotalContext A)) :=
  J ⥤ EquivariantModels t i

abbrev EquivariantMap (t : MonoidalInvolution C) (i : CutInvolution (TotalContext A))
    (j : CutInvolution (TotalContext B))
    {F : I ⥤ K} (p : IndexedSubstitution.Map A B F) :=
  (t.diagramInvolution j).Intertwiner (t.diagramInvolution i)
    (p.strictOnSlots.preservesSlots.pull C)

variable {i : CutInvolution (TotalContext A)} {j : CutInvolution (TotalContext B)} {F : I ⥤ K}
  {p : IndexedSubstitution.Map A B F}

abbrev postCompose (s : EquivariantMap t i j p) :
    EquivariantDiagram J t j ⥤ EquivariantDiagram J t i :=
  (whiskeringRight J _ _).obj s.equivariantFunctor

end Large

variable {I K : Type} [SmallCategory I] [SmallCategory K]
  {A : I → Type} [∀ i, SubstitutionSystem.{0} (A i)] [IndexedSubstitution A]
  {B : K → Type} [∀ k, SubstitutionSystem.{0} (B k)] [IndexedSubstitution B]

include ht in
omit [Relative C] [RelativeTensor C] [CofCategory C] [LeftProper C] in
lemma exists_intermediate_diagram (i : CutInvolution (TotalContext A))
    {X Y : EquivariantDiagram J t i} (f : X ⟶ Y)
    (hx : ∀ j, (X.obj j).obj.UnderlyingCofibrant) :
    ∃ (Z : EquivariantDiagram J t i) (l : X ⟶ Z) (r : Z ⟶ Y),
      (∀ j, (Z.obj j).obj.UnderlyingCofibrant) ∧
      (∀ j, underlyingCof _ _ (l.app j).hom) ∧ (∀ j, objectwiseTrivialFib _ _ (r.app j).hom) ∧ l ≫
        r = f := by
  have := (t.factorization_fine i ht).equivariant
  let g := (t.diagramInvolution i).forget
  let d := factorizationData
    (((underlyingCof _ _).inverseImage g).functorCategory J)
    (((objectwiseTrivialFib _ _).inverseImage g).functorCategory J) f
  exact ⟨_, d.i, d.p, (fun j => (hx j).target (f := (d.i.app j).hom) (d.hi j)), d.hi, d.hp, d.fac⟩

def replacementSystem (ht : t.toInvolutionData.Preserves (trivialFib C))
    (i : CutInvolution (TotalContext A)) :
    ReplacementSystem (EquivariantDiagram J t i) where
  cofibrant X := ∀ j, (X.obj j).obj.UnderlyingCofibrant
  inflate _ _ f := ∀ j, underlyingCof _ _ (f.app j).hom
  fine _ _ f := ∀ j, SplitDiagram.objectwiseTrivialFib _ _ (f.app j).hom
  good X := ∀ j, SegalTransport (X.obj j).obj
  replace := exists_intermediate_diagram ht J i
  refresh Y := by
    obtain ⟨Z, _, r, n, _, w, _⟩ := exists_intermediate_diagram ht J i (initial.to Y) (fun j =>
      underlyingCofibrant_initial (initialIsInitial.isInitialObj
        ((evaluation J _).obj j ⋙ (t.diagramInvolution i).forget) _))
    exact ⟨_, r, n, w⟩
  clean sq l w j :=
    underlyingCof_clean (sq.map ((evaluation J _).obj j ⋙ (t.diagramInvolution i).forget)) (l j) (w j)
  fine_we h j := objectwiseTrivialFib_weakEq (h j)
  good_iff {X Y f} h := forall_congr' fun j => segalTransport_iff (f := (f.app j).hom) (h j)

variable {i : CutInvolution (TotalContext A)} {k : CutInvolution (TotalContext B)} {F : I ⥤ K}
  {p : IndexedSubstitution.Map A B F}

def postComposeMate (s : EquivariantMap t i k p) :
    ModelAdjunction (replacementSystem J ht i) (replacementSystem J ht k) where
  L := (whiskeringRight J _ _).obj (s.mate (p.strictOnSlots.preservesSlots.splitExtensionAdj C)).equivariantFunctor
  R := postCompose J s
  adj := (s.equivariantFunctorAdjunction (p.strictOnSlots.preservesSlots.splitExtensionAdj C)).whiskerRight J
  derives _ _ _ h j x := h j (p.totalMap.obj x)
  good hy j := (hy j).pull p
  preservesCofibrancy hx j := (hx j).splitExtension p.strictOnSlots.preservesSlots

  inflate {_ _ f} hf j := p.strictOnSlots.preservesSlots.underlyingCof_splitExtension (f := (f.app j).hom) (hf j)

lemma modelAdjunctionAdj (s : EquivariantMap t i k p) (X : EquivariantDiagram J t i) (j : J) :
    (((postComposeMate ht J s).adj.unit.app X).app j).hom =
      (p.strictOnSlots.preservesSlots.splitExtensionAdj C).unit.app (X.obj j).obj := by
  unfold postComposeMate
  rw [Adjunction.whiskerRight_unit_app_app]
  rfl

lemma modelAdjunctionWe (s : EquivariantMap t i k p)
    (h : Homotopical (p.strictOnSlots.preservesSlots.splitExtension C)) :
    Homotopical (postComposeMate ht J s).L :=
  fun _ _ {f} w j => h (f := (f.app j).hom) (w j)

variable {E : K × I → Type} [∀ x, SubstitutionSystem.{0} (E x)] [IndexedSubstitution E]
  [HasLocalPresheafModels C] [CofibrantUnit C]

lemma modelAdjunctionLaunch {i : CutInvolution (TotalContext E)}
    {p : IndexedSubstitution.Map E B (CategoryTheory.Prod.fst K I)}
    (h : FiberwiseAspherical p) (s : EquivariantMap t i k p) :
      (postComposeMate ht J s).DetectsEquivalences where
  gives hx j := (h.detects _).mp (hx j)
  detects {X Y f} hf j := (h.we (f.app j).hom).mp (hf j)
  unit {X} hn hx j := by
    change WeakEq (((postComposeMate ht J s).adj.unit.app X).app j).hom
    rw [modelAdjunctionAdj]
    exact h.unit (hn j) (hx j)

end

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG _root_.CategoryTheory Category Functor Limits

universe v u

variable
  {P : Type} [SmallCategory P] [HasProjections P]
  {A : Type} [SmallCategory A] [HasProjections A]
  {B : Type} [SmallCategory B] [HasProjections B]
  {T : Type*} [Category* T] [HasProjections T]
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  {π : CutInvolution P} {α : CutInvolution A} {β : CutInvolution B} {τ : CutInvolution T}
  {a : P ⥤ A} {b : P ⥤ B} {p : A ⥤ T} {q : B ⥤ T}
  {t : MonoidalInvolution C}

structure ReflectionComparison (β : CutInvolution B) (τ : CutInvolution T) (q : B ⥤ T) where
  app (x : B) : τ.swap.obj (q.obj x) ⟶ q.obj (β.swap.obj x)
  act (x : B) : Active (app x)

namespace ReflectionComparison

variable (s : ReflectionComparison β τ q)

structure Valid : Prop where
  natural {x y : B} (f : x ⟶ y) :
    τ.swap.map (q.map f) ≫ s.app y = s.app x ≫ q.map (β.swap.map f)
  law (x : B) :
    τ.swap.map (s.app x) ≫ s.app _ =
      eqToHom ((τ.sq_obj _).trans (congrArg _ (β.sq_obj x).symm))

private lemma map_eqToHom (X : SplitDiagram T C) {x y : T} (e : x = y) :

    X.map (Active.iso (eqToHom e)) = eqToHom (congrArg X.obj e) := by
  cases e
  exact X.map_id _

section
variable {s} (w : s.Valid)

def Valid.natTrans : q ⋙ τ.swap ⟶ β.swap ⋙ q where
  app := s.app
  naturality _ _ := w.natural

def Valid.equivariantMap (t : MonoidalInvolution C) (h : PreservesCuts q) :
    (t.diagramInvolution τ).Intertwiner (t.diagramInvolution β) (h.pull C) where
  app X :=
    ((h.comp τ.preservesCuts).pullNat C (β.preservesCuts.comp h) w.natTrans s.act).app
      ((SplitDiagram.post _ t.R).obj X)
  natural f :=
    ((h.comp τ.preservesCuts).pullNat C (β.preservesCuts.comp h) w.natTrans s.act).naturality
      ((SplitDiagram.post _ t.R).map f)
  law X := by
    refine SplitDiagram.Hom.ext (funext fun x => ?_)
    change (t.diagramStep τ X).app (q.obj x) ≫
        t.R.map (t.R.map (X.map (τ.preservesCuts.active (s.act x)))) ≫
        t.R.map (t.R.map (X.map (s.act (β.swap.obj x)))) =
      (t.diagramStep β (h.pullObj X)).app x
    erw [← t.R.map_comp, ← t.R.map_comp, ← X.map_comp]
    have z : X.map ((τ.preservesCuts.active (s.act x)).comp (s.act (β.swap.obj x))) =
        X.map (Active.iso (eqToHom ((τ.sq_obj _).trans (congrArg q.obj (β.sq_obj x).symm)))) := by
      congr 1
      exact w.law x
    erw [z, map_eqToHom, eqToHom_map, eqToHom_map,
      MonoidalInvolution.diagramStep_app, MonoidalInvolution.diagramStep_app, assoc, eqToHom_trans]
    rfl

end

def Carries {h : PreservesCuts q} (L : (t.diagramInvolution τ).Intertwiner (t.diagramInvolution β)
      (h.pull C)) :
    Prop :=

  ∀ {X} (d : (t.diagramInvolution τ).Equivariant X) (x : B),
    (L.fixed d).component x =
      d.component (q.obj x) ≫ t.R.map (X.map (s.act x))

lemma Valid.carries {s} (w : Valid (q := q) (β := β) (τ := τ) s)
    (t : MonoidalInvolution C) (h : PreservesCuts q) : s.Carries (w.equivariantMap t h) := by
  intro X d x; rfl

def strict (e : q ⋙ τ.swap = β.swap ⋙ q) : ReflectionComparison β τ q where
  app x := eqToHom (congrArg (fun F => F.obj x) e)
  act _ := Active.iso _

lemma strict_carries (t : MonoidalInvolution C) (h : PreservesCuts q)
    (e : q ⋙ τ.swap = β.swap ⋙ q) :
    (strict e).Carries (t.pullBetween β τ h e) := by
  intro X d x
  change _ = _ ≫ t.R.map (X.map (Active.iso (eqToHom (congrArg (fun F => F.obj x) e))))
  erw [map_eqToHom, eqToHom_map]
  exact d.component_pull ..

end ReflectionComparison

namespace CommutingSquare

variable
  {ma : PreservesCuts a} {mb : PreservesCuts b} {mp : PreservesCuts p} {mq : PreservesCuts q}
  {sa : ReflectionComparison π α a} {sb : ReflectionComparison π β b}
  {sp : ReflectionComparison α τ p} {sq : ReflectionComparison β τ q}
  {la : (t.diagramInvolution α).Intertwiner (t.diagramInvolution π) (ma.pull C)}
  {lb : (t.diagramInvolution β).Intertwiner (t.diagramInvolution π) (mb.pull C)}
  {lp : (t.diagramInvolution τ).Intertwiner (t.diagramInvolution α) (mp.pull C)}
  {lq : (t.diagramInvolution τ).Intertwiner (t.diagramInvolution β) (mq.pull C)}

structure Fits (sa : ReflectionComparison π α a) (sb : ReflectionComparison π β b)
    (sp : ReflectionComparison α τ p) (sq : ReflectionComparison β τ q)
    (e : b ⋙ q ⟶ a ⋙ p) : Prop where
  act (x : P) : Active (e.app x)
  comm (x : P) :
    τ.swap.map (e.app x) ≫ sp.app _ ≫ p.map (sa.app x) =
    sq.app _ ≫ q.map (sb.app x) ≫ e.app _

variable
  (ka : sa.Carries la) (kb : sb.Carries lb) (kp : sp.Carries lp) (kq : sq.Carries lq)
  {e : b ⋙ q ⟶ a ⋙ p}

include ka kb kp kq in
lemma keeps (he : Fits sa sb sp sq e)
    {X} (d : (t.diagramInvolution τ).Equivariant X) :
    (lb.fixed (lq.fixed d)).Intertwines (la.fixed (lp.fixed d))
      (((mb.comp mq).pullNat C (ma.comp mp) e he.act).app X) := by
  apply (InvolutionData.Equivariant.equivariant_component_iff ..).mpr
  intro x
  rw [ka, kb, kp, kq]
  change X.map (he.act x) ≫ (_ ≫ _) ≫ t.R.map (X.map (mp.active (sa.act x))) =
    ((_ ≫ _) ≫ t.R.map (X.map (mq.active (sb.act x)))) ≫ t.R.map (X.map (he.act _))
  erw [assoc, assoc, assoc, d.component_map_assoc]
  erw [← t.R.map_comp, ← X.map_comp, ← t.R.map_comp, ← X.map_comp,
    ← t.R.map_comp, ← X.map_comp, ← t.R.map_comp, ← X.map_comp]
  congr 3
  exact he.comm _

def Fits.map (he : Fits sa sb sp sq e) :
    lq.equivariantFunctor ⋙ lb.equivariantFunctor ⟶ lp.equivariantFunctor ⋙
      la.equivariantFunctor where
  app X := ⟨_, keeps ka kb kp kq he X.fixed⟩
  naturality _ _ f := InvolutionData.EquivariantObj.Hom.ext
    (((mb.comp mq).pullNat C (ma.comp mp) e he.act).naturality f.hom)

instance Fits.iso (he : Fits sa sb sp sq e) (X : (t.diagramInvolution τ).EquivariantObj) [IsIso e] :
    IsIso ((he.map ka kb kp kq).app X) := by
  suffices IsIso ((t.diagramInvolution π).forget.map ((he.map ka kb kp kq).app X)) from
    isIso_of_reflects_iso _ (t.diagramInvolution π).forget
  refine SplitDiagram.iso_of_pointwise (fun x => ?_)
  change IsIso (X.obj.map (he.act x))
  have : IsIso (e.app x) := inferInstance
  exact X.obj.map_iso (he.act x)

def Fits.whisker (he : Fits sa sb sp sq e) (J : Type) [SmallCategory J] :
    (whiskeringRight J _ _).obj lq.equivariantFunctor ⋙ (whiskeringRight J _ _).obj
      lb.equivariantFunctor ⟶
    (whiskeringRight J _ _).obj lp.equivariantFunctor ⋙ (whiskeringRight J _ _).obj
      la.equivariantFunctor :=
  (whiskeringRight J _ _).map (he.map ka kb kp kq)

def Fits.square [IsIso e] (he : Fits sa sb sp sq e) (J : Type) [SmallCategory J] :
    (whiskeringRight J _ _).obj lq.equivariantFunctor ⋙ (whiskeringRight J _ _).obj
      lb.equivariantFunctor ≅
    (whiskeringRight J _ _).obj lp.equivariantFunctor ⋙ (whiskeringRight J _ _).obj
      la.equivariantFunctor := by
  haveI := NatIso.isIso_of_isIso_app (he.map ka kb kp kq)
  exact (whiskeringRight J _ _).mapIso (asIso (he.map ka kb kp kq))

lemma fits_strict
    (ca : a ⋙ α.swap = π.swap ⋙ a) (cb : b ⋙ β.swap = π.swap ⋙ b)
    (cp : p ⋙ τ.swap = α.swap ⋙ p) (cq : q ⋙ τ.swap = β.swap ⋙ q)
    (w : b ⋙ q = a ⋙ p) :
    Fits (.strict ca) (.strict cb) (.strict cp) (.strict cq) (eqToHom w) where
  act _ := Active.iso _
  comm _ := by
    simp only [ReflectionComparison.strict, eqToHom_app, eqToHom_map, eqToHom_trans]

end CommutingSquare

end

end OAI.Geometry.Skein.WeightedTangle.PortAction
