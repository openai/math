import OAI.CategoryTheory.HorizontalBar.BarTensor

/-!
Zigzags respecting the degree-zero markings compare bar composites and define classes of marked
bimodules.
-/

/-! ## Comparisons of sewn bimodules -/

namespace OAI.CategoryTheory.HorizontalBar

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory DG DG.SimplicialTotal Realization
open scoped Whiskering DG.Ho
open Functor.LaxMonoidal

attribute [local irreducible] functor

variable {A B C D A' B' C' : BarAlgebra}
variable {X : BigradedDG.Morita.DGAlgebra}
local notation "O" => simplex 0

inductive MarkedZigzag :
    (M N : Bimodule A B) → (X ⟶ M.vertex) → (X ⟶ N.vertex) → Prop where
  | step {M N : Bimodule A B} {p : X ⟶ M.vertex} {q : X ⟶ N.vertex}
      (f : M ⟶ N) (w : WeakEq f) (h : p ≫ f.app 0 0 = q) :
      MarkedZigzag M N p q
  | symm {M N p q} : MarkedZigzag M N p q → MarkedZigzag N M q p
  | trans {M N P p q r} : MarkedZigzag M N p q → MarkedZigzag N P q r → MarkedZigzag M P p r

lemma MarkedZigzag.tie {K M N : Bimodule A B} (i : X ⟶ K.vertex)
    {p : K ⟶ M} {q : K ⟶ N} (h : Realization.ZigzagUnder p q) :
    MarkedZigzag M N (i ≫ p.app 0 0) (i ≫ q.app 0 0) := by
  induction h with
  | step f w e =>
    exact .step f w (by rw [assoc, ←Bimodule.comp_app, e])
  | symm _ ih => exact ih.symm
  | trans _ _ ih ik => exact ih.trans ik

namespace barTensor

private lemma bimodule_ext {M N : Bimodule A B} (h : M.obj = N.obj)
    (hl : HEq M.leftAction N.leftAction) (hr : HEq M.rightAction N.rightAction) : M = N := by
  cases M
  cases N
  rw [Bimodule.mk.injEq]
  exact ⟨h, hl, hr⟩

private lemma hom_heq {M M' N N' : Bimodule A B} (f : M ⟶ N) (g : M' ⟶ N')
    (h : M = M') (k : N = N') (e : HEq f.app g.app) : HEq f g := by
  cases h
  cases k
  exact heq_of_eq (Bimodule.HomOver.ext (fun i j => congrFun (congrFun (eq_of_heq e) i) j))

private lemma swapDiagram_swapDiagram (X : SimplicialBimodule A B) :
    swapDiagram (swapDiagram X) = X := by
  have h (i : HorizontalBar.SimplexOp) : (swapDiagram (swapDiagram X)).obj i = X.obj i :=
    bimodule_ext (Eq.refl fun k l => (X.obj i).obj k l)
      (HEq.refl fun k => (X.obj i).leftAction k) (HEq.refl fun l => (X.obj i).rightAction l)
  exact Functor.hext h fun i j f =>
    hom_heq ((swapDiagram (swapDiagram X)).map f) (X.map f) (h i) (h j)
      (HEq.refl fun k l => (X.map f).app k l)

private lemma realizeBimodule_swap (X : SimplicialBimodule A B) :
    realizeBimodule (swapDiagram X) = (realizeBimodule X).swap := by
  refine bimodule_ext (Eq.refl fun i j => functor.obj (row X j i)) ?_ ?_
  · change HEq (realizeBimodule (swapDiagram (swapDiagram X))).rightAction
      (realizeBimodule X).rightAction
    rw [swapDiagram_swapDiagram X]
  · exact HEq.refl (realizeBimodule (swapDiagram X)).rightAction

private lemma markedZigzag_source {T T' U : Bimodule A B} {i : X ⟶ T.vertex} {i' : X ⟶ T'.vertex}
    {j : X ⟶ U.vertex} (h : T = T') (k : HEq i i') (v : MarkedZigzag T U i j) :
    MarkedZigzag T' U i' j := by
  cases h
  rw [← eq_of_heq k]
  exact v

variable [HasUniversalBars]
variable (M : Bimodule A B) (N : Bimodule B.rev C) (P : Bimodule C.rev D)

noncomputable abbrev joint :
    M.vertex ⊗ N.vertex ⟶ (barTensor M N).vertex :=
  jointMap M N 0 0

noncomputable abbrev includeVertex (T : SimplicialBimodule A B) :
    (T.obj O).vertex ⟶ (realizeBimodule T).vertex :=
  (includeBimoduleZero T).app 0 0

noncomputable def includeCorner (Z : BisimplicialBimodule A B) :
    (corner Z).vertex ⟶ (realizeBimodule (realizeFirst Z)).vertex :=
  includeVertex (Z.flip.obj O) ≫ includeVertex (realizeFirst Z)

lemma via {T : SimplicialBimodule A C} (g : BarPresentation M N T)
    (i : X ⟶ (T.obj O).vertex) {j}
    (h : i ≫ g.cut 0 0 0 0 rfl ≫ joint M N = j) :
    MarkedZigzag (realizeBimodule T) (barTensor M N) (i ≫ includeVertex T) j :=
  .step g.comparison g.comparison_weakEq
    ((assoc ..).trans ((congrArg (i ≫ ·) (g.leading_comparison 0 0)).trans h))

omit [HasUniversalBars] in
private lemma turn_includeVertex (T : SimplicialBimodule A C) (i : X ⟶ (T.obj O).vertex) :
    MarkedZigzag (realizeBimodule T).swap (realizeBimodule (reversal ⋙ swapDiagram T))
      (i ≫ includeVertex T) (i ≫ includeVertex (reversal ⋙ swapDiagram T)) :=
  markedZigzag_source (realizeBimodule_swap T) (HEq.refl (i ≫ includeZero (row T 0 0)))
    (MarkedZigzag.tie (K := (T.obj O).swap) i ((vertexData C A).flip (swapDiagram T)))

lemma reflection :
    MarkedZigzag (barTensor M N).swap (barTensor N.swap M.swap)
      (joint M N)
      ((β_ _ _).hom ≫ joint N.swap M.swap) := by
  have g := turn_includeVertex (bar M N) (bar.base M N 0 0).inv
  refine g.trans (via _ _ (bar.barPresentation M N).reverse _ ?_)
  change (bar.base M N 0 0).inv ≫ ((bar.base M N 0 0).hom ≫ (β_ _ _).hom) ≫ _ = _
  erw [assoc, Iso.inv_hom_id_assoc]

/-- Right identity (left via reflection). -/
lemma right_identity :
    MarkedZigzag M (barTensor M (regular B)) (𝟙 _) (barTensor.inLeft M (regular B)) :=
  (MarkedZigzag.step (RegularResolution.collapse M) (RegularResolution.weakEq_collapse M)
    (RegularResolution.section_collapse M 0)).symm.trans
    (.step (RegularResolution.comparison M) (RegularResolution.weakEq_comparison M)
      (RegularResolution.section_comparison M 0))

section Tensor
variable (M' : Bimodule A' B') (N' : Bimodule B'.rev C')

omit [HasUniversalBars] in
lemma tensorComparison_includeVertex (T : SimplicialBimodule A B) (U : SimplicialBimodule A' B') :
    (includeVertex T ⊗ₘ includeVertex U) ≫ (tensorComparison T U).app 0 0 =
      includeVertex (Bimodule.extTensorDiagram T U) :=
  includeZero_tensor (row T 0 0) (row U 0 0)

omit [HasUniversalBars] in
lemma tensorComparison_includeVertex_precomp (T : SimplicialBimodule A B)
    (U : SimplicialBimodule A' B') {X Y : BigradedDG.Morita.DGAlgebra}
    (f : X ⟶ (T.obj O).vertex) (g : Y ⟶ (U.obj O).vertex) :
    ((f ≫ includeVertex T) ⊗ₘ (g ≫ includeVertex U)) ≫ (tensorComparison T U).app 0 0 =
      (f ⊗ₘ g) ≫ includeVertex (Bimodule.extTensorDiagram T U) := by
  rw [←tensorHom_comp_tensorHom, assoc]
  exact congrArg (_ ≫ ·) (tensorComparison_includeVertex T U)

omit [HasUniversalBars] in
private lemma bars_cancel {X X' Y Y' Z W : BigradedDG.Morita.DGAlgebra}
    (i : X ≅ X') (j : Y ≅ Y')
    (f : X' ⊗ Y' ⟶ Z) (g : Z ⟶ W) :
    (i.inv ⊗ₘ j.inv) ≫ ((i.hom ⊗ₘ j.hom) ≫ f) ≫ g = f ≫ g := by
  rw [assoc, tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id, Iso.inv_hom_id, id_tensorHom_id,
      id_comp]

lemma extTensor_comparison :
    MarkedZigzag ((barTensor M N).extTensor (barTensor M' N')) (barTensor (M.extTensor M')
        (N.extTensor N'))
      (joint M N ⊗ₘ joint M' N')
      (tensorμ _ _ _ _ ≫ joint (M.extTensor M') (N.extTensor N')) := by
  refine MarkedZigzag.trans ?_ (via (M.extTensor M') (N.extTensor N')
    ((bar.barPresentation M N).extTensor (bar.barPresentation M' N'))
    ((bar.base M N 0 0).inv ⊗ₘ (bar.base M' N' 0 0).inv) ?_)
  · exact .step (tensorComparison (bar M N) (bar M' N')) (weakEq_tensorComparison _ _)
      (tensorComparison_includeVertex_precomp (bar M N) (bar M' N')
        (bar.base M N 0 0).inv (bar.base M' N' 0 0).inv)
  · exact (bars_cancel (bar.base M N 0 0) (bar.base M' N' 0 0)
      (tensorμ M.vertex N.vertex M'.vertex N'.vertex) (joint (M.extTensor M') (N.extTensor N')) :)

end Tensor

section Splice

variable {U : SimplicialBimodule A B} {V : SimplicialBimodule B.rev C}
  {Z : BisimplicialBimodule A C}
    (d : BarFamily U V Z)
    (a : RealizationModel U M) (b : RealizationModel V N)
    [∀ l i j r, Invertible (tensorComparisonMap (a.comparison l i) (b.comparison j r))]
    [∀ l i j r W, Invertible (tensorComparisonMap (a.comparison l i)
          (tensorComparisonMap (Realization.constantComparison W) (b.comparison j r)))]

lemma via_inRight {u v} (hu : CompatibleAtZero (a.comparison 0 0) u)
    (hv : CompatibleAtZero (b.comparison 0 0) v)
    (i : X ⟶ (corner Z).vertex) {j}
    (h : i ≫ (d.presentation O).cut 0 0 0 0 rfl ≫ (u ⊗ₘ v) ≫ joint M N = j) :
    MarkedZigzag (realizeBimodule (realizeFirst Z)) (barTensor M N) (i ≫ includeCorner Z) j := by
  rw [includeCorner, ←assoc]
  refine via M N (realizeFamily d a b) _ ?_
  rw [assoc, ←assoc (includeVertex _)]
  erw [realizeFamily_includeBimoduleZero d a b 0 0 0 0 rfl hu hv, assoc]
  exact h

end Splice

omit [HasUniversalBars] in
lemma turn_zig (Z : BisimplicialBimodule A D) (i : X ⟶ (corner Z).vertex) :
    MarkedZigzag (realizeBimodule (realizeFirst Z)) (realizeBimodule (realizeFirst Z.flip))
      (i ≫ includeCorner Z) (i ≫ includeCorner Z.flip) :=
  (MarkedZigzag.tie i ((vertexData A D).turn Z.flip) :)

namespace Assoc

noncomputable abbrev doubleBar := bar M N ⋙ bar.left P A

noncomputable abbrev barZero := (bar M N).obj O

noncomputable def insertTriple :
    (M.vertex ⊗ N.vertex) ⊗ P.vertex ⟶ (corner (doubleBar M N P)).vertex :=
  (bar.base M N 0 0).inv ▷ₘ _ ≫
    (bar.base (barZero M N) P 0 0).inv

section
variable {E F G Y Z S T : BigradedDG.Morita.DGAlgebra}

omit [HasUniversalBars] in
lemma pasteLeft (i : Y ≅ E ⊗ F) (j : Z ≅ Y ⊗ G)
    (u : Y ⟶ S) (f : S ⊗ G ⟶ T) :
    (i.inv ▷ₘ _ ≫ j.inv) ≫ j.hom ≫ (u ⊗ₘ 𝟙 _) ≫ f =
      (i.inv ≫ u) ▷ₘ _ ≫ f := by
  rw [assoc, Iso.inv_hom_id_assoc, tensorHom_id, comp_whiskerRight, assoc]

omit [HasUniversalBars] in
lemma pasteRight {W : BigradedDG.Morita.DGAlgebra} (i : Y ≅ E ⊗ F) (j : Z ≅ Y ⊗ G)
    (k : W ≅ F ⊗ G)
    (g : Z ⟶ E ⊗ W)
    (h : g ≫ _ ◁ₘ k.hom = j.hom ≫ i.hom ▷ₘ _ ≫ (α_ _ _ _).hom)
    (u : W ⟶ S) (f : E ⊗ S ⟶ T) :
    (i.inv ▷ₘ _ ≫ j.inv) ≫ g ≫ (𝟙 _ ⊗ₘ u) ≫ f =
      (α_ _ _ _).hom ≫ _ ◁ₘ (k.inv ≫ u) ≫ f := by
  have e : g ≫ (𝟙 _ ⊗ₘ u) =
      j.hom ≫ i.hom ▷ₘ _ ≫ (α_ _ _ _).hom ≫ _ ◁ₘ (k.inv ≫ u) := by
    rw [id_tensorHom]
    monoidal_diagram_light R => [←h, k.hom_inv_id]
  monoidal_diagram_light [e, j.inv_hom_id, i.inv_hom_id]

end

lemma left :
    MarkedZigzag (realizeBimodule (realizeFirst (doubleBar M N P))) (barTensor (barTensor M N) P)
      (insertTriple M N P ≫ includeCorner (doubleBar M N P))
      (joint M N ▷ₘ _ ≫ joint (barTensor M N) P) :=
  via_inRight (barTensor M N) P (bar.barFamily (bar M N) P)
    (realizationModel (bar M N)) (constantModel P)
    (includeZeroIdentityComparison _) (includeZeroConstantComparison _) (insertTriple M N P)
    (pasteLeft (bar.base M N 0 0) (bar.base (barZero M N) P 0 0)
      (includeVertex (bar M N)) (joint (barTensor M N) P))

lemma right :
    MarkedZigzag (realizeBimodule (realizeFirst (doubleBar M N P).flip))
      (barTensor M (barTensor N P))
      (insertTriple M N P ≫ includeCorner (doubleBar M N P).flip)
      ((α_ _ _ _).hom ≫ _ ◁ₘ joint N P ≫ joint M (barTensor N P)) :=
  via_inRight M (barTensor N P) ((bar.barPresentation M N).inflate P)
    (constantModel M) (realizationModel (bar N P))
    (includeZeroConstantComparison _) (includeZeroIdentityComparison _) (insertTriple M N P)
    (pasteRight (bar.base M N 0 0) (bar.base (barZero M N) P 0 0)
      (bar.base N P 0 0)
      (((bar.barPresentation M N).inflate P).presentation O |>.cut 0 0 0 0 rfl)
      (BarPresentation.Inflate.joint_cut (bar.barPresentation M N) P 0 0 0 0 rfl 0 0 rfl)
      (includeVertex (bar N P)) (joint M (barTensor N P)))

end Assoc

lemma associate :
    MarkedZigzag (barTensor (barTensor M N) P) (barTensor M (barTensor N P))
      (joint M N ▷ₘ _ ≫ joint (barTensor M N) P)
      ((α_ _ _ _).hom ≫ _ ◁ₘ joint N P ≫ joint M (barTensor N P)) :=
  (Assoc.left M N P).symm.trans <|
    (turn_zig (Assoc.doubleBar M N P) (Assoc.insertTriple M N P)).trans <|
      Assoc.right M N P

end barTensor

end

end OAI.CategoryTheory.HorizontalBar

/-!
## Bimodule roles

A bimodule up to weak equivalence respecting a chosen marking of the vertex in derived
vertical algebras.
-/

namespace OAI.CategoryTheory.HorizontalBar

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory DG
open scoped Whiskering DG.Ho

variable {A B C D A' B' C' D' : BarAlgebra}
variable {X Y Z W X' Y' Z' W' : BigradedDG.Morita.DGAlgebra}

/-- Vertical marking type. -/
abbrev Marking (X Y : BigradedDG.Morita.DGAlgebra) := Ho.of X ≅ Ho.of Y

structure MarkedBimodule (A B : BarAlgebra) (X : BigradedDG.Morita.DGAlgebra) where
  bimodule : Bimodule A B
  marking : Marking bimodule.vertex X

namespace MarkedBimodule

variable {a : MarkedBimodule A B X} {b : MarkedBimodule A B Y}

def WeakEquiv (a b : MarkedBimodule A B X) : Prop :=
  ∃ u : a.bimodule ⟶ b.bimodule, WeakEq u ∧
    ho (u.app 0 0) ≫ b.marking.hom = a.marking.hom

def here (M : Bimodule A B) : MarkedBimodule A B M.vertex where
  bimodule := M
  marking := Iso.refl _

def rename (a : MarkedBimodule A B X) (e : Marking X Y) : MarkedBimodule A B Y :=
  ⟨a.bimodule, a.marking.trans e⟩

def swap (a : MarkedBimodule A B X) : MarkedBimodule B A X := ⟨a.bimodule.swap, a.marking⟩

def extTensor (a : MarkedBimodule A B X) (b : MarkedBimodule A' B' Y) :
    MarkedBimodule (A ⊗ A') (B ⊗ B') (X ⊗ Y) :=
  ⟨a.bimodule.extTensor b.bimodule, a.marking ⊗ᵢ b.marking⟩

end MarkedBimodule

def BimoduleClass (A B : BarAlgebra) (X : BigradedDG.Morita.DGAlgebra) :=
  Quot (@MarkedBimodule.WeakEquiv A B X)

def MarkedBimodule.bimoduleClass (a : MarkedBimodule A B X) : BimoduleClass A B X := Quot.mk _ a

lemma MarkedBimodule.WeakEquiv.bimoduleClass {a b : MarkedBimodule A B X} (h : a.WeakEquiv b) :
    a.bimoduleClass = b.bimoduleClass :=
  Quot.sound h

namespace BimoduleClass

def ofBimodule (M : Bimodule A B) : BimoduleClass A B M.vertex :=
  (MarkedBimodule.here M).bimoduleClass

@[elab_as_elim]
lemma induction {P : BimoduleClass A B X → Prop} (make : ∀ a : MarkedBimodule A B X,
      P a.bimoduleClass)
    (r : BimoduleClass A B X) : P r :=
  Quot.ind make r

lemma represented (r : BimoduleClass A B X) : ∃ a : MarkedBimodule A B X, a.bimoduleClass = r :=
  induction (P := fun r => ∃ a : MarkedBimodule A B X, a.bimoduleClass = r) (fun a => ⟨a, rfl⟩) r

def lift {T : Sort*} (f : MarkedBimodule A B X → T)
    (ok : ∀ a b, a.WeakEquiv b → f a = f b) : BimoduleClass A B X → T :=
  Quot.lift f ok

lemma via (P : MarkedBimodule A B X → Prop) (ok : ∀ a b, a.WeakEquiv b → (P a ↔ P b))
    {a b} (h : a.bimoduleClass = b.bimoduleClass) : P a ↔ P b :=
  Iff.of_eq <| congrArg (lift P (fun _ _ e => propext (ok _ _ e))) h

def rename (r : BimoduleClass A B X) (e : Marking X Y) : BimoduleClass A B Y :=
  lift (fun a => (a.rename e).bimoduleClass) (by
    rintro a b ⟨u, w, h⟩
    apply MarkedBimodule.WeakEquiv.bimoduleClass
    refine ⟨u, w, ?_⟩
    change _ ≫ b.marking.hom ≫ _ = a.marking.hom ≫ _
    rw [←assoc, h]) r

def swap : BimoduleClass A B X → BimoduleClass B A X :=
  lift (fun a => a.swap.bimoduleClass) (by
    rintro a b ⟨u, w, h⟩
    exact MarkedBimodule.WeakEquiv.bimoduleClass ⟨u.swap, w, h⟩)

lemma swap_swap (r : BimoduleClass A B X) : r.swap.swap = r := by
  cases r using induction; rfl

lemma swap_rename (r : BimoduleClass A B X) (e : Marking X Y) :
    (r.rename e).swap = r.swap.rename e := by
  cases r using induction; rfl

lemma as_rename (a : MarkedBimodule A B X) :
    a.bimoduleClass = (ofBimodule a.bimodule).rename a.marking :=
  congrArg (fun e => MarkedBimodule.bimoduleClass ⟨a.bimodule, e⟩) (Iso.ext (id_comp _).symm)

lemma rename_refl (r : BimoduleClass A B X) : r.rename (Iso.refl _) = r := by
  obtain ⟨a, rfl⟩ := represented r
  exact congrArg (fun e => MarkedBimodule.bimoduleClass ⟨a.bimodule, e⟩)
    (Iso.ext (comp_id a.marking.hom))

lemma rename_rename (r : BimoduleClass A B X) (e : Marking X Y) (d : Marking Y Z) :
    (r.rename e).rename d = r.rename (e.trans d) := by
  obtain ⟨a, rfl⟩ := represented r
  exact congrArg (fun e => MarkedBimodule.bimoduleClass ⟨a.bimodule, e⟩) (Iso.ext (assoc ..))

lemma rename_cancel (r : BimoduleClass A B X) (e : Marking X Y) :
    (r.rename e).rename e.symm = r := by
  rw [rename_rename]
  exact (congrArg r.rename (Iso.ext (Iso.hom_inv_id e))).trans (rename_refl r)

lemma via_ofBimodule {M N : Bimodule A B} (u : M ⟶ N) (w : WeakEq u)
    (a : Marking M.vertex X) (b : Marking N.vertex X)
    (h : ho (u.app 0 0) ≫ b.hom = a.hom) :
    (ofBimodule M).rename a = (ofBimodule N).rename b := by
  rw [← as_rename ⟨M, a⟩, ← as_rename ⟨N, b⟩]
  exact MarkedBimodule.WeakEquiv.bimoduleClass ⟨u, w, h⟩

lemma rename_weakEq {M N : Bimodule A B} (u : M ⟶ N) (w : WeakEq u) :
    (ofBimodule M).rename (show Marking _ _ from (show WeakEq (u.app 0 0) from w).isoHo) =
      ofBimodule N := by
  let e := (show WeakEq (u.app 0 0) from w).isoHo
  exact (via_ofBimodule u w e (Iso.refl _) (comp_id _)).trans (rename_refl _)

/-- A ribbon of sewn products changes marking. -/
lemma markedZigzag {M N : Bimodule A B} {i : X ⟶ M.vertex} {j : X ⟶ N.vertex}
    (h : MarkedZigzag M N i j) :
    ∃ e : Marking M.vertex N.vertex,
      (ofBimodule M).rename e = ofBimodule N ∧ ho i ≫ e.hom = ho j := by

  induction h with
  | step f w h =>
    refine ⟨_, rename_weakEq f w, ?_⟩
    rw [WeakEq.isoHo_hom, ←ho_comp, h]
  | symm _ ih =>
    obtain ⟨e, eqn, fac⟩ := ih
    exact ⟨e.symm,by rw [←eqn,rename_cancel],by
      rw [←fac, assoc, Iso.symm_hom, Iso.hom_inv_id, comp_id]⟩
  | trans _ _ ih jh =>
    obtain ⟨e, eqn, fac⟩ := ih
    obtain ⟨d, eqn', fac'⟩ := jh
    exact ⟨e.trans d,by rw [←rename_rename,eqn,eqn'],
      (assoc ..).symm.trans (by rw [fac,fac'])⟩

def right : BimoduleClass A B X → DerivedHom (B.obj 1) X :=
  lift (fun a => a.bimodule.legR ≫ a.marking.hom) (by
    rintro a b ⟨u, _, h⟩
    rw [←h, ←assoc, u.legR, BarAlgebra.Map.id_app, ho_id, id_comp])

def left (r : BimoduleClass A B X) := r.swap.right

lemma right_ofBimodule (M : Bimodule A B) : (ofBimodule M).right = M.legR := comp_id _

lemma left_ofBimodule (M : Bimodule A B) : (ofBimodule M).left = M.legL := comp_id _

lemma right_rename (r : BimoduleClass A B X) (e : Marking X Y) :
    (r.rename e).right = r.right ≫ e.hom := by
  obtain ⟨a, rfl⟩ := represented r
  exact (assoc ..).symm

lemma left_rename (r : BimoduleClass A B X) (e : Marking X Y) :
    (r.rename e).left = r.left ≫ e.hom := by
  rw [left, swap_rename, right_rename]; rfl

def unit (A : BarAlgebra) : BimoduleClass A.rev A (A.obj 1) := ofBimodule (regular A)

lemma right_unit (A : BarAlgebra) : (unit A).right = 𝟙 _ :=
  (right_ofBimodule _).trans (regular.legR A)

lemma left_unit (A : BarAlgebra) : (unit A).left = 𝟙 _ :=
  (left_ofBimodule _).trans (regular.legL A)

end BimoduleClass

lemma MarkedBimodule.WeakEquiv.refl (a : MarkedBimodule A B X) : a.WeakEquiv a :=
  ⟨𝟙 _, .id _, by rw [Bimodule.id_app, ho_id, id_comp]⟩

lemma MarkedBimodule.WeakEquiv.extTensor {a b : MarkedBimodule A B X} {c d : MarkedBimodule A' B' Y}
    (h : a.WeakEquiv b) (j : c.WeakEquiv d) : (a.extTensor c).WeakEquiv (b.extTensor d) := by
  obtain ⟨u, w, h⟩ := h
  obtain ⟨v, w', j⟩ := j
  refine ⟨Bimodule.extTensorMap u v, WeakEq.tensor (f := u.app 0 0) (g := v.app 0 0) w w', ?_⟩
  change ho (u.app 0 0 ⊗ₘ v.app 0 0) ≫
    (b.marking.hom ⊗ₘ d.marking.hom) = a.marking.hom ⊗ₘ c.marking.hom
  rw [ho_tensor, tensorHom_comp_tensorHom, h, j]

namespace BimoduleClass

def extTensor :
    BimoduleClass A B X → BimoduleClass A' B' Y → BimoduleClass (A ⊗ A') (B ⊗ B') (X ⊗ Y) :=
  lift (fun a => lift (fun c => (a.extTensor c).bimoduleClass)
    (fun _ _ j => ((MarkedBimodule.WeakEquiv.refl a).extTensor j).bimoduleClass)) (by
      intro a b h
      funext y
      obtain ⟨c, rfl⟩ := represented y
      exact (h.extTensor (.refl c)).bimoduleClass)

lemma swap_unit (A : BarAlgebra) : (unit A).swap = unit A.rev := by
  apply MarkedBimodule.WeakEquiv.bimoduleClass
  refine ⟨regular.swapMap A, ?_, ?_⟩
  · change WeakEq ((regular.swapMap A).app 0 0)
    rw [regular.swapMap_vert]
    exact .id _
  · erw [regular.swapMap_vert, ho_id, id_comp]; rfl

lemma extTensor_ofBimodule (M : Bimodule A B) (N : Bimodule A' B') :
    (ofBimodule M).extTensor (ofBimodule N) = ofBimodule (M.extTensor N) :=
  congrArg (fun e => MarkedBimodule.bimoduleClass ⟨M.extTensor N, e⟩) (Iso.ext (id_tensorHom_id ..))

private lemma arms (s : MarkedLength) (A A' : BarAlgebra) (r) :
    ((s.regularAction A r).extTensor (s.regularAction A' r)).RespectsAction
      (s.regularAction (A ⊗ A') r) (𝟙 _)
      (fun _ => 𝟙 _) where
  act f := by
    rw [comp_id, id_comp]
    exact Eq.refl (A.forward.act (s.rightWord r f) ⊗ₘ A'.forward.act (s.rightWord r f))
  split i j h := by
    change _ = _ ≫ (𝟙 _ ⊗ₘ 𝟙 _)
    rw [id_tensorHom_id, id_comp, comp_id]
    exact Eq.refl ((A.forward.split _ _ (s.suffixEq r h) ⊗ₘ A'.forward.split _ _ (s.suffixEq r h)) ≫
      tensorμ _ _ _ _)

private def extTensorRegular (A A' : BarAlgebra) :
    (regular A).extTensor (regular A') ⟶ regular (A ⊗ A') where
  app _ _ := 𝟙 _
  left r := arms MarkedLength.plain.flip A.rev A'.rev r
  right l := arms MarkedLength.plain A A' l

lemma extTensor_unit (A A' : BarAlgebra) :
    (unit A).extTensor (unit A') = unit (A ⊗ A') := by
  refine (extTensor_ofBimodule (regular A) (regular A')).trans ?_
  apply MarkedBimodule.WeakEquiv.bimoduleClass
  let X := A.obj 1 ⊗ A'.obj 1
  exact ⟨extTensorRegular A A', WeakEq.id X,
    show ho (𝟙 X) ≫ 𝟙 _ = 𝟙 _ from (comp_id _).trans (ho_id _)⟩

variable (r : BimoduleClass A B X) (s : BimoduleClass A' B' Y)

lemma extTensor_rename (e : Marking X X') (d : Marking Y Y') :
    (r.rename e).extTensor (s.rename d) = (r.extTensor s).rename (e ⊗ᵢ d) := by
  obtain ⟨a, rfl⟩ := represented r
  obtain ⟨b, rfl⟩ := represented s
  exact congrArg (fun e => MarkedBimodule.bimoduleClass ⟨a.bimodule.extTensor b.bimodule, e⟩)
    (Iso.ext (tensorHom_comp_tensorHom ..).symm)

private def swapComparison (M : Bimodule A B) (N : Bimodule A' B') :
    (M.extTensor N).swap ⟶ M.swap.extTensor N.swap where
  app _ _ := 𝟙 _
  left j := ModuleAction.RespectsAction.id ((M.rightAction j).extTensor (N.rightAction j))
  right i := ModuleAction.RespectsAction.id ((M.leftAction i).extTensor (N.leftAction i))

lemma swap_extTensor : (r.extTensor s).swap = r.swap.extTensor s.swap := by
  obtain ⟨a, rfl⟩ := represented r
  obtain ⟨b, rfl⟩ := represented s
  apply MarkedBimodule.WeakEquiv.bimoduleClass
  exact ⟨swapComparison a.bimodule b.bimodule, WeakEq.id (a.bimodule.vertex ⊗ b.bimodule.vertex),
    show ho (𝟙 _) ≫ (a.marking.hom ⊗ₘ b.marking.hom) = (a.marking.hom ⊗ₘ b.marking.hom) from by
      rw [ho_id, id_comp]⟩

lemma right_extTensor : (r.extTensor s).right = r.right ⊗ₘ s.right := by
  obtain ⟨a, rfl⟩ := represented r
  obtain ⟨b, rfl⟩ := represented s

  change (a.bimodule.extTensor b.bimodule).legR ≫ (a.marking.hom ⊗ₘ b.marking.hom) = _
  rw [Bimodule.legR_extTensor, tensorHom_comp_tensorHom]
  rfl

lemma left_extTensor : (r.extTensor s).left = r.left ⊗ₘ s.left := by
  rw [left, swap_extTensor, right_extTensor]; rfl

end BimoduleClass

open BimoduleClass

/-- Vertical maps respecting both roles. -/
inductive IsClassMap :
    ∀ {X Y : BigradedDG.Morita.DGAlgebra}, BimoduleClass A B X → BimoduleClass A B Y →
      DerivedHom X Y → Prop where
  | map {M N : Bimodule A B} (f : M ⟶ N) :
      IsClassMap (ofBimodule M) (ofBimodule N) (ho (f.app 0 0))
  | rename {X Y : BigradedDG.Morita.DGAlgebra} (r : BimoduleClass A B X) (e : Marking X Y) :
      IsClassMap r (r.rename e) e.hom
  | comp {X Y Z : BigradedDG.Morita.DGAlgebra} {r : BimoduleClass A B X} {s : BimoduleClass A B Y} {t : BimoduleClass A B Z}
      {f : DerivedHom X Y} {g : DerivedHom Y Z}
      (a : IsClassMap r s f) (b : IsClassMap s t g) :
      IsClassMap r t (f ≫ g)

namespace IsClassMap

lemma back (r : BimoduleClass A B X) (e : Marking X Y) :
    IsClassMap (r.rename e) r e.inv :=
  by simpa only [rename_cancel] using! IsClassMap.rename (r.rename e) e.symm

variable {r : BimoduleClass A B X} {s : BimoduleClass A B Y} {f : DerivedHom X Y}

lemma swap (h : IsClassMap r s f) : IsClassMap r.swap s.swap f := by
  induction h with
  | map f => exact IsClassMap.map f.swap
  | rename => rw [swap_rename]; exact .rename ..
  | comp _ _ a b => exact a.comp b

lemma right (h : IsClassMap r s f) : r.right ≫ f = s.right := by
  induction h with
  | map f =>
    rw [right_ofBimodule, right_ofBimodule, f.legR, BarAlgebra.Map.id_app, ho_id, id_comp]
  | rename => exact (right_rename ..).symm
  | comp _ _ a b => rw [←assoc,a,b]

lemma left (h : IsClassMap r s f) : r.left ≫ f = s.left :=
  h.swap.right

lemma across (h : IsClassMap r s f) (a : Marking X X') (b : Marking Y Y')
    (g : DerivedHom X' Y') (e : f ≫ b.hom = a.hom ≫ g) :
    IsClassMap (r.rename a) (s.rename b) g := by
  have := (back r a).comp (h.comp (IsClassMap.rename s b))
  rw [e, Iso.inv_hom_id_assoc] at this
  exact this

lemma extTensor_first_strict (h : IsClassMap r s f) (M : Bimodule A' B') :
    IsClassMap (r.extTensor (ofBimodule M)) (s.extTensor (ofBimodule M)) (f ⊗ₘ 𝟙 _) := by
  induction h with
  | map p =>
    rw [extTensor_ofBimodule, extTensor_ofBimodule, ←ho_id, ←ho_tensor]
    exact IsClassMap.map (Bimodule.extTensorMap p (𝟙 M))
  | rename r e =>
    have := IsClassMap.rename (r.extTensor (ofBimodule M)) (e ⊗ᵢ Iso.refl _)
    rw [←extTensor_rename, rename_refl] at this
    exact this
  | comp _ _ a b =>
    have := a.comp b
    rw [tensorHom_comp_tensorHom, id_comp] at this
    exact this

lemma extTensor_first (h : IsClassMap r s f) (t : BimoduleClass A' B' Z) :
    IsClassMap (r.extTensor t) (s.extTensor t) (f ⊗ₘ 𝟙 _) := by
  obtain ⟨m, rfl⟩ := represented t
  rw [as_rename]
  have := (h.extTensor_first_strict m.bimodule).across
    (Iso.refl _ ⊗ᵢ m.marking) (Iso.refl _ ⊗ᵢ m.marking)
    (f ⊗ₘ 𝟙 _) (by monoidal_diagram_light)
  rw [←extTensor_rename, ←extTensor_rename, rename_refl, rename_refl] at this
  exact this

lemma extTensor_second_strict (h : IsClassMap r s f) (M : Bimodule A' B') :
    IsClassMap ((ofBimodule M).extTensor r) ((ofBimodule M).extTensor s) (𝟙 _ ⊗ₘ f) := by
  induction h with
  | map p =>
    rw [extTensor_ofBimodule, extTensor_ofBimodule, ←ho_id, ←ho_tensor]
    exact IsClassMap.map (Bimodule.extTensorMap (𝟙 M) p)
  | rename r e =>
    have := IsClassMap.rename ((ofBimodule M).extTensor r) (Iso.refl _ ⊗ᵢ e)
    rw [←extTensor_rename, rename_refl] at this
    exact this
  | comp _ _ a b =>
    have := a.comp b
    rw [tensorHom_comp_tensorHom, id_comp] at this
    exact this

lemma extTensor_second (h : IsClassMap r s f) (t : BimoduleClass A' B' Z) :
    IsClassMap (t.extTensor r) (t.extTensor s) (𝟙 _ ⊗ₘ f) := by
  obtain ⟨m, rfl⟩ := represented t
  rw [as_rename]
  have := (h.extTensor_second_strict m.bimodule).across
    (m.marking ⊗ᵢ Iso.refl _) (m.marking ⊗ᵢ Iso.refl _)
    (𝟙 _ ⊗ₘ f) (by monoidal_diagram_light)
  rw [←extTensor_rename, ←extTensor_rename, rename_refl, rename_refl] at this
  exact this

lemma extTensor (h : IsClassMap r s f) {r' : BimoduleClass A' B' X'} {s' : BimoduleClass A' B' Y'}
    {f' : DerivedHom X' Y'} (k : IsClassMap r' s' f') :
    IsClassMap (r.extTensor r') (s.extTensor s') (f ⊗ₘ f') := by
  have := (h.extTensor_first r').comp (k.extTensor_second s)
  rwa [tensorHom_comp_tensorHom, id_comp, comp_id] at this

end IsClassMap

end

end OAI.CategoryTheory.HorizontalBar
