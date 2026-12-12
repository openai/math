import OAI.CategoryTheory.StrictBar.StateLimit

/-!
Transformations and opposite pullbacks of the input induce maps of the simplicial bar diagrams.
-/

/-! The ordinary action on arrows. -/

namespace OAI.CategoryTheory.StrictBar

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory Category MonoidalCategory
open BigradedDG OAI.Algebra.BigradedComplex
open DG OAI.Geometry.Skein.WeightedTangle.PortAction
  OAI.Geometry.Skein.WeightedTangle.PortAction.StrandGrammar
  OAI.Geometry.Skein.WeightedTangle.PortAction.PortShape

universe u v w t

variable {I : Type u} [Category.{v} I]
  {C : I → Type w} [∀ i, SubstitutionSystem.{t} (C i)] [∀ i, StrandGrammar (C i)]
  [IndexedSubstitution C] [StrandGrammar.FunctorialWiring C]

namespace DecoratedExpansion

open DG.SimplicialTotal (SimplexOp)

variable {P Q R : SplitDiagram (MarkedContext C) DG.DGCat}
  {x y z : WeightedSites C true} {n m k : SimplexOp}
  {f : x ⟶ y} {g : x ⟶ z}

variable (w : P ⟶ Q)

lemma limitMap_exists (n : SimplexOp) (x : WeightedSites C true) :
    ∃ h : stateLimit P n x ⟶ stateLimit Q n x,
      ∀ {M : State x} (A : DecoratedExpansion n M), h ≫ A.componentProj Q = A.componentProj P ≫
        w.app A.markedContext := by
  refine componentProj_lift Q (fun A => A.componentProj P ≫ w.app A.markedContext) (fun A B d => ?_)
  rw [assoc, ← A.componentProj_change P B d, assoc]
  exact congrArg (A.componentProj P ≫ ·) (w.natural _).symm

def limitMap (n : SimplexOp) (x : WeightedSites C true) := (limitMap_exists w n x).choose

@[reassoc]
lemma limitMap_componentProj {M : State x} (A : DecoratedExpansion n M) :
    limitMap w n x ≫ A.componentProj Q = A.componentProj P ≫ w.app A.markedContext :=
  (limitMap_exists ..).choose_spec A

lemma augmentation_limitMap (n) (x) :
    DecoratedExpansion.augmentation P n x ≫ limitMap w n x = w.app ((unmarkedSites C).obj x) ≫
      DecoratedExpansion.augmentation Q n x :=
  componentProj_ext Q (fun A => by
    rw [assoc, limitMap_componentProj, augmentation_componentProj_assoc, assoc,
        augmentation_componentProj]
    exact w.natural _)

lemma limitMap_activeMap (φ : n ⟶ m) (a : Active f) :
    activeMap P φ a ≫ limitMap w m y = limitMap w n x ≫ activeMap Q φ a := by
  refine componentProj_ext Q (fun {N} B => ?_)
  obtain ⟨M, t⟩ := exactState_active a N
  let A := model n M
  rw [assoc, limitMap_componentProj, activeMap_componentProj_assoc P _ a A B t.compatibleStates,
    assoc, activeMap_componentProj Q _ a A B t.compatibleStates, limitMap_componentProj_assoc]
  exact congrArg (A.componentProj P ≫ ·) (w.natural _)

lemma limitMap_splitLimit (φ : n ⟶ m) (ψ : n ⟶ k) (c : Complementary f g) :
    limitMap w n x ≫ splitLimit Q φ ψ c =
      splitLimit P φ ψ c ≫ (limitMap w m y ⊗ₘ limitMap w k z) := by
  refine DecoratedExpansion.pair_ext Q (fun {N R} B H => ?_)
  obtain ⟨M, t, u⟩ := exactState_pair c N R
  let A := model n M
  rw [assoc, splitLimit_componentProj Q _ _ c A B H t.compatibleStates u.compatibleStates,
      limitMap_componentProj_assoc,
    assoc, tensorHom_comp_tensorHom, limitMap_componentProj, limitMap_componentProj,
    ← tensorHom_comp_tensorHom, splitLimit_componentProj_assoc P _ _ c A B H t.compatibleStates u.compatibleStates]
  exact congrArg (A.componentProj P ≫ ·) (SplitDiagram.Hom.fork w _)

def limitMapLevel (n : SimplexOp) : simplicialLevel P n ⟶ simplicialLevel Q n where
  app := limitMap w n
  natural := limitMap_activeMap w _
  split c := limitMap_splitLimit w _ _ c.complementary
  unit {x} e := by
    let A := model n (loose x)
    change _ ≫ (emptyIso Q n e).hom = (emptyIso P n e).hom
    rw [emptyIso_componentProj Q e A, emptyIso_componentProj P e A, limitMap_componentProj_assoc,
        w.unit]

def runMap : run P ⟶ run Q where
  app := limitMapLevel w
  naturality _ _ φ := SplitDiagram.Hom.ext (funext fun x => limitMap_activeMap w φ (.id x))

lemma runMap_id : runMap (𝟙 P) = 𝟙 _ := by
  refine NatTrans.ext (funext fun n => SplitDiagram.Hom.ext (funext fun x => ?_))
  change limitMap _ n x = 𝟙 _
  exact componentProj_ext P
    (fun A => by rw [limitMap_componentProj, SplitDiagram.id_app, comp_id, id_comp])

lemma runMap_comp (u : Q ⟶ R) : runMap (w ≫ u) = runMap w ≫ runMap u := by
  refine NatTrans.ext (funext fun n => SplitDiagram.Hom.ext (funext fun x => ?_))
  change limitMap (w ≫ u) n x = limitMap w n x ≫ limitMap u n x
  exact componentProj_ext R (fun A => by rw [limitMap_componentProj,assoc,limitMap_componentProj,limitMap_componentProj_assoc,
    SplitDiagram.comp_app])

end DecoratedExpansion

end

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory Category MonoidalCategory
open BigradedDG OAI.Algebra.BigradedComplex
open DG OAI.Geometry.Skein.WeightedTangle.PortAction
  OAI.Geometry.Skein.WeightedTangle.PortAction.StrandGrammar
  OAI.Geometry.Skein.WeightedTangle.PortAction.PortShape

universe u v w t

variable {I : Type u} [Category.{v} I]
  {C : I → Type w} [∀ i, SubstitutionSystem.{t} (C i)] [∀ i, StrandGrammar (C i)]
  [IndexedSubstitution C] [StrandGrammar.FunctorialWiring C]

namespace DecoratedExpansion

open DG.SimplicialTotal (SimplexOp)

variable {P Q R : SplitDiagram (MarkedContext C) DG.DGCat}
  {x y z : WeightedSites C true} {n m k : SimplexOp}
  {f : x ⟶ y} {g : x ⟶ z}

open DG.DGCat

variable {T : I ⥤ I} (s : IndexedSubstitution.Map C C T) (hs : PreservesWiring true s)

local notation "S" => flipped s hs

variable (Q) in
abbrev opProjection {M : State x} (A : DecoratedExpansion n M) :
    opp.obj (stateLimit Q n ((S).obj x)) ⟶ opp.obj ((A.mirrorExtension s hs).term Q) :=
  opp.map ((A.mirrorExtension s hs).componentProj Q)

variable (Q)
variable {D : DG.DGCat}

open Limits

lemma twist_ext (U : DG.DGCat ⥤ DG.DGCat)
    [PreservesLimitsOfShape (State ((S).obj x)) U]
    {a b : D ⟶ U.obj (opp.obj (stateLimit Q n ((S).obj x)))}
    (h : ∀ {M : State x} (A : DecoratedExpansion n M),
      a ≫ U.map (A.opProjection Q s hs) = b ≫ U.map (A.opProjection Q s hs)) :
    a = b := by
  refine image_ext Q (opp ⋙ U) (fun {N} B => ?_)
  obtain ⟨M, rfl⟩ := (State.mirrorExtensionIso x s hs).surjective N
  let A := model n M
  rw [← (A.mirrorExtension s hs).componentProj_change Q B le_rfl, Functor.map_comp,
    ← assoc, ← assoc]
  rw [Functor.comp_map]
  exact congrArg (· ≫ _) (h A)

lemma opProjection_ext
    {a b : D ⟶ opp.obj (stateLimit Q n ((S).obj x))}
    (h : ∀ {M : State x} (A : DecoratedExpansion n M),
      a ≫ A.opProjection Q s hs = b ≫ A.opProjection Q s hs) : a = b :=
  twist_ext Q s hs (𝟭 _) h

attribute [local instance] left_limits right_limits

lemma opProjection_pair_ext
    {a b : D ⟶ opp.obj (stateLimit Q n ((S).obj x)) ⊗
      opp.obj (stateLimit Q m ((S).obj y))}
    (h : ∀ {M : State x} {N : State y} (A : DecoratedExpansion n M) (B : DecoratedExpansion m N),
      a ≫ (A.opProjection Q s hs ⊗ₘ B.opProjection Q s hs) =
        b ≫ (A.opProjection Q s hs ⊗ₘ B.opProjection Q s hs)) : a = b := by
  refine twist_ext Q s hs (tensorRight (opp.obj (stateLimit Q m ((S).obj y))))
    (fun A => ?_)
  refine twist_ext Q s hs (tensorLeft (opp.obj ((A.mirrorExtension s hs).term Q))) (fun B => ?_)
  rw [assoc, assoc]
  have e := h A B
  rw [tensorHom_def] at e
  exact e

lemma opProjection_lift
    (r : ∀ {M : State x} (A : DecoratedExpansion n M), D ⟶
        opp.obj ((A.mirrorExtension s hs).term Q))
    (h : ∀ {M N : State x} (A : DecoratedExpansion n M) (B : DecoratedExpansion n N)
        (e : M.mirrorExtension s hs ≤ N.mirrorExtension s hs),
      r A ≫ opp.map ((A.mirrorExtension s hs).changeTo Q (B.mirrorExtension s hs) e) = r B) :
    ∃ a : D ⟶ opp.obj (stateLimit Q n ((S).obj x)),
      ∀ {M : State x} (A : DecoratedExpansion n M), a ≫ A.opProjection Q s hs = r A := by
  have ex {N : State ((S).obj x)} (B : DecoratedExpansion n N) :
      ∃ k : D ⟶ opp.obj (B.term Q), ∀ {M : State x} (A : DecoratedExpansion n M)
          (e : M.mirrorExtension s hs ≤ N),
        r A ≫ opp.map ((A.mirrorExtension s hs).changeTo Q B e) = k := by
    obtain ⟨M, rfl⟩ := (State.mirrorExtensionIso x s hs).surjective N
    let A := model n M
    refine ⟨r A ≫ opp.map ((A.mirrorExtension s hs).changeTo Q B le_rfl), fun A' e => ?_⟩
    rw [← h A' A e, assoc, ← opp.map_comp, change_trans]
  choose k hk using @ex
  have t {N N' : State ((S).obj x)} (B : DecoratedExpansion n N) (B' : DecoratedExpansion n N')
      (e : N ≤ N') :
      k B ≫ opp.map (B.changeTo Q B' e) = k B' := by
    obtain ⟨M, rfl⟩ := (State.mirrorExtensionIso x s hs).surjective N
    let A := model n M
    rw [← hk B A le_rfl, ← hk B' A e, assoc, ← opp.map_comp, change_trans]
  obtain ⟨a, ha⟩ := image_lift Q opp k t
  refine ⟨a, fun A => (ha (A.mirrorExtension s hs)).trans ?_⟩
  rw [← hk _ A le_rfl, change_id, opp.map_id, comp_id]

end DecoratedExpansion

end

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory Category MonoidalCategory
open BigradedDG OAI.Algebra.BigradedComplex
open DG OAI.Geometry.Skein.WeightedTangle.PortAction
  OAI.Geometry.Skein.WeightedTangle.PortAction.StrandGrammar
  OAI.Geometry.Skein.WeightedTangle.PortAction.PortShape

universe u v w t

variable {I : Type u} [Category.{v} I]
  {C : I → Type w} [∀ i, SubstitutionSystem.{t} (C i)] [∀ i, StrandGrammar (C i)]
  [IndexedSubstitution C] [StrandGrammar.FunctorialWiring C]

open DG.DGCat Functor.OplaxMonoidal

lemma oppositePullback_fork {J : Type*} [Category* J] [HasProjections J] {R : J ⥤ J}
    (s : PreservesCuts R) (P : SplitDiagram J DG.DGCat)
    {x y z : J} {f : x ⟶ y} {g : x ⟶ z} (c : Complementary f g) :
    ((oppositePullback s).obj P).fork c = opp.map (P.fork (s.complementary c)) ≫ δ _ _ _ := by
  let p : ActiveFactor f := default
  let q : ActiveFactor g := default
  rw [SplitDiagram.fork_eq _ _ p q, P.fork_eq _ (p.lift s) (q.lift s)]
  change (opp.map (P.split (s.cuts (p.cuts q c))) ≫ δ _ _ _) ≫
      (opp.map (P.map (s.active p.active)) ⊗ₘ opp.map (P.map (s.active q.active))) = _
  rw [assoc, δ_natural, ← assoc, ← opp.map_comp]

namespace DecoratedExpansion

open DG.SimplicialTotal (SimplexOp)

variable {P Q R : SplitDiagram (MarkedContext C) DG.DGCat}
  {x y z : WeightedSites C true} {n m k : SimplexOp}
  {f : x ⟶ y} {g : x ⟶ z}

open DG.DGCat

variable {T : I ⥤ I} (s : IndexedSubstitution.Map C C T) (hs : PreservesWiring true s)

local notation "S" => flipped s hs

abbrev mirrorCuts : PreservesCuts S :=
  (WeightedSites.mirrorIndex_trim (m := true) s hs).preservesSlots.toPreservesCuts

variable (w : P ⟶ (mirrorMarkedContext s hs).obj Q)
  {M : State x} {N : State y} {L : State z}
  (A : DecoratedExpansion n M) (B : DecoratedExpansion m N) (H : DecoratedExpansion k L)

abbrev opComponent : A.term P ⟶ opp.obj ((A.mirrorExtension s hs).term Q) := w.app A.markedContext

lemma componentMap_eq (φ : n ⟶ m) {g : x ⟶ y} (t : CompatibleStates f M N)
    (u : CompatibleStates g M N)
    (a : Active f) (b : Active g) (e : f = g) :
    A.componentMap P B φ t a = A.componentMap P B φ u b := by subst g; rfl

lemma oppositePullback_componentMap (φ : n ⟶ m) (t : CompatibleStates f M N) (a : Active f) :
    A.componentMap P B φ t a ≫ B.opComponent s hs w =
      A.opComponent s hs w ≫ opp.map ((A.mirrorExtension s hs).componentMap Q
          (B.mirrorExtension s hs) φ
        (t.mirrorExtension s hs) ((mirrorCuts s hs).active a)) := by
  have e := w.natural (A.extensionMap_active B φ t a)
  refine e.trans ?_
  refine congrArg (fun r => A.opComponent s hs w ≫ opp.map r) ?_
  change Q.map ((mirrorIndex_preservesCuts s hs).active (A.extensionMap_active B φ t a)) = _
  simp only [componentMap, mirrorExtension_extensionMap]

lemma oppositePullback_splitComponent (φ : n ⟶ m) (ψ : n ⟶ k)
    (t : CompatibleStates f M N) (u : CompatibleStates g M L) (c : Complementary f g) :
    A.opComponent s hs w ≫ opp.map ((A.mirrorExtension s hs).splitComponent Q
        (B.mirrorExtension s hs) (H.mirrorExtension s hs) φ ψ
        (t.mirrorExtension s hs) (u.mirrorExtension s hs) ((mirrorCuts s hs).complementary c)) ≫ δ _ _ _ =
      A.splitComponent P B H φ ψ t u c ≫ (B.opComponent s hs w ⊗ₘ H.opComponent s hs w) := by
  have e := SplitDiagram.Hom.fork w (A.extensionMap_splays B H φ ψ t u c)
  rw [oppositePullback_fork (mirrorIndex_preservesCuts s hs)] at e
  simp only [mirrorExtension_extensionMap] at e
  exact e

lemma oppositePullback_change {N : State x} (B : DecoratedExpansion n N) (e : M ≤ N)
    (d : M.mirrorExtension s hs ≤ N.mirrorExtension s hs) :
    A.changeTo P B e ≫ B.opComponent s hs w =
      A.opComponent s hs w ≫ opp.map ((A.mirrorExtension s hs).changeTo Q
          (B.mirrorExtension s hs) d) := by
  have h := A.oppositePullback_componentMap s hs w B (𝟙 n) (compatibleStates_id.mpr e) (.id x)
  refine h.trans (congrArg (fun r => A.opComponent s hs w ≫ opp.map r) ?_)
  exact componentMap_eq _ _ _ _ _ _ _ ((S).map_id x)

end DecoratedExpansion

end

/-! Reflection on the run. -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory Category MonoidalCategory
open BigradedDG OAI.Algebra.BigradedComplex
open DG OAI.Geometry.Skein.WeightedTangle.PortAction
  OAI.Geometry.Skein.WeightedTangle.PortAction.StrandGrammar
  OAI.Geometry.Skein.WeightedTangle.PortAction.PortShape

universe u v w t

variable {I : Type u} [Category.{v} I]
  {C : I → Type w} [∀ i, SubstitutionSystem.{t} (C i)] [∀ i, StrandGrammar (C i)]
  [IndexedSubstitution C] [StrandGrammar.FunctorialWiring C]

namespace DecoratedExpansion

open DG.SimplicialTotal (SimplexOp)

variable {P Q R : SplitDiagram (MarkedContext C) DG.DGCat}
  {x y z : WeightedSites C true} {n m k : SimplexOp}
  {f : x ⟶ y} {g : x ⟶ z}

open DG.DGCat

variable {T : I ⥤ I} (s : IndexedSubstitution.Map C C T) (hs : PreservesWiring true s)

local notation "S" => flipped s hs

open Functor.OplaxMonoidal

variable (w : P ⟶ (mirrorMarkedContext s hs).obj Q)

lemma opMap_exists (n : SimplexOp) (x : WeightedSites C true) :
    ∃ h : stateLimit P n x ⟶ opp.obj (stateLimit Q n ((S).obj x)),
      ∀ {M : State x} (A : DecoratedExpansion n M),
        h ≫ A.opProjection Q s hs = A.componentProj P ≫ A.opComponent s hs w := by
  refine opProjection_lift Q s hs (fun A => A.componentProj P ≫ A.opComponent s hs w)
    (fun A B d => ?_)
  rw [assoc, ← A.oppositePullback_change s hs w B ((State.mirrorExtensionIso x s hs).le_iff_le.mp
        d),
      componentProj_change_assoc]

def opMap (n : SimplexOp) (x : WeightedSites C true) := (opMap_exists s hs w n x).choose

@[reassoc]
lemma opMap_componentProj {M : State x} (A : DecoratedExpansion n M) :
    opMap s hs w n x ≫ A.opProjection Q s hs = A.componentProj P ≫ A.opComponent s hs w :=
  (opMap_exists ..).choose_spec A

abbrev unmarkedOp (x) :
    P.obj ((unmarkedSites C).obj x) ⟶ opp.obj (Q.obj ((unmarkedSites C).obj ((S).obj x))) :=
  w.app ((unmarkedSites C).obj x)

lemma augmentation_opMap (n : SimplexOp) (x : WeightedSites C true) :
    DecoratedExpansion.augmentation P n x ≫ opMap s hs w n x =
      unmarkedOp s hs w x ≫ opp.map (DecoratedExpansion.augmentation Q n ((S).obj x)) := by
  refine opProjection_ext Q s hs (fun A => ?_)
  rw [assoc, opMap_componentProj, augmentation_componentProj_assoc, assoc, opProjection,
      ← opp.map_comp, augmentation_componentProj]
  exact w.natural A.inclStrands_active

lemma opMap_activeMap (φ : n ⟶ m) (a : Active f) :
    activeMap P φ a ≫ opMap s hs w m y =
      opMap s hs w n x ≫ opp.map (activeMap Q φ ((mirrorCuts s hs).active a)) := by
  refine opProjection_ext Q s hs (fun {N} B => ?_)
  obtain ⟨M, t⟩ := exactState_active a N
  let A := model n M
  rw [assoc, opMap_componentProj, activeMap_componentProj_assoc P _ a A B t.compatibleStates,
    assoc, opProjection, ← opp.map_comp,
    activeMap_componentProj Q _ _ (A.mirrorExtension s hs) (B.mirrorExtension s hs) (t.compatibleStates.mirrorExtension s hs),
    opp.map_comp, opMap_componentProj_assoc, oppositePullback_componentMap]

lemma opMap_splitLimit (φ : n ⟶ m) (ψ : n ⟶ k) (c : Complementary f g) :
    opMap s hs w n x ≫ opp.map (splitLimit Q φ ψ ((mirrorCuts s hs).complementary c)) ≫ δ _ _ _ =
      splitLimit P φ ψ c ≫ (opMap s hs w m y ⊗ₘ opMap s hs w k z) := by
  refine opProjection_pair_ext Q s hs (fun {N R} B H => ?_)
  obtain ⟨M, t, u⟩ := exactState_pair c N R
  let A := model n M
  conv_rhs => rw [assoc, tensorHom_comp_tensorHom, opMap_componentProj, opMap_componentProj,
      ← tensorHom_comp_tensorHom, splitLimit_componentProj_assoc P _ _ c A B H t.compatibleStates u.compatibleStates]
  rw [assoc, assoc, opProjection, opProjection, δ_natural, ← Functor.map_comp_assoc,
    splitLimit_componentProj Q _ _ _ (A.mirrorExtension s hs) (B.mirrorExtension s hs) (H.mirrorExtension s hs)
      (t.compatibleStates.mirrorExtension s hs) (u.compatibleStates.mirrorExtension s hs),
    opp.map_comp, assoc, opMap_componentProj_assoc, oppositePullback_splitComponent]

lemma opMap_emptyIso (h : IsEmpty (Slot x)) :
    opMap s hs w n x ≫ opp.map (emptyIso Q n ((mirrorCuts s hs).blank x h)).hom ≫ η opp =
      (emptyIso P n h).hom := by
  let A := model n (loose x)
  rw [emptyIso_componentProj P _ A, emptyIso_componentProj Q _ (A.mirrorExtension s hs),
      opp.map_comp, assoc,
    opMap_componentProj_assoc s hs w A]
  exact congrArg (A.componentProj P ≫ ·) (w.unit (A.blank h))

lemma activeMap_eq (φ : n ⟶ m) {p : x ⟶ y}
    (a : Active f) (b : Active p) (e : f = p) :
    activeMap P φ a = activeMap P φ b := by subst p; rfl

lemma opMap_simplexMap (φ : n ⟶ m) (x) :
    activeMap P φ (.id x) ≫ opMap s hs w m x =
      opMap s hs w n x ≫ opp.map (activeMap Q φ (.id ((S).obj x))) := by
  rw [opMap_activeMap]
  rw [activeMap_eq _ ((mirrorCuts s hs).active (.id x)) (.id _) ((S).map_id x)]

end DecoratedExpansion

end

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory Category MonoidalCategory
open BigradedDG OAI.Algebra.BigradedComplex
open DG OAI.Geometry.Skein.WeightedTangle.PortAction
  OAI.Geometry.Skein.WeightedTangle.PortAction.StrandGrammar
  OAI.Geometry.Skein.WeightedTangle.PortAction.PortShape

universe u v w t

variable {I : Type u} [Category.{v} I]
  {C : I → Type w} [∀ i, SubstitutionSystem.{t} (C i)] [∀ i, StrandGrammar (C i)]
  [IndexedSubstitution C] [StrandGrammar.FunctorialWiring C]

namespace DecoratedExpansion

open DG.SimplicialTotal (SimplexOp)

variable {P Q R : SplitDiagram (MarkedContext C) DG.DGCat}
  {x y z : WeightedSites C true} {n m k : SimplexOp}
  {f : x ⟶ y} {g : x ⟶ z}

open DG.DGCat

variable {T : I ⥤ I} (s : IndexedSubstitution.Map C C T) (hs : PreservesWiring true s)

local notation "S" => flipped s hs

variable (w : P ⟶ (mirrorMarkedContext s hs).obj Q)

def opMapLevel (n : SimplexOp) :
    simplicialLevel P n ⟶ (mirrorWeightedSites s hs).obj (simplicialLevel Q n) where
  app := opMap s hs w n
  natural := opMap_activeMap s hs w _
  split c := opMap_splitLimit s hs w _ _ c.complementary
  unit := opMap_emptyIso s hs w

def runMirror : run P ⟶ run Q ⋙ mirrorWeightedSites s hs where
  app := opMapLevel s hs w
  naturality _ _ φ := SplitDiagram.Hom.ext (funext (opMap_simplexMap s hs w φ))

lemma runMirror_pre (v : R ⟶ P) :
    runMirror s hs (v ≫ w) = runMap v ≫ runMirror s hs w := by
  refine NatTrans.ext (funext fun n => SplitDiagram.Hom.ext (funext fun x => ?_))
  change opMap s hs (v ≫ w) n x = limitMap v n x ≫ opMap s hs w n x
  exact opProjection_ext Q s hs (fun A => by
    rw [opMap_componentProj, assoc, opMap_componentProj, limitMap_componentProj_assoc]
    rfl)

lemma runMirror_post (v : Q ⟶ R) :
    runMirror s hs (w ≫ (mirrorMarkedContext s hs).map v) =
      runMirror s hs w ≫ Functor.whiskerRight (runMap v) (mirrorWeightedSites s hs) := by
  refine NatTrans.ext (funext fun n => SplitDiagram.Hom.ext (funext fun x => ?_))
  change opMap s hs (w ≫ (mirrorMarkedContext s hs).map v) n x =
    opMap s hs w n x ≫ opp.map (limitMap v n ((S).obj x))
  refine opProjection_ext R s hs (fun A => ?_)
  rw [opMap_componentProj, assoc, opProjection, ← opp.map_comp, limitMap_componentProj,
      opp.map_comp,
    opMap_componentProj_assoc s hs w A]
  rfl

end DecoratedExpansion

end

end OAI.CategoryTheory.StrictBar
