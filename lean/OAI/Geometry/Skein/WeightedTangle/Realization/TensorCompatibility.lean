import OAI.CategoryTheory.DG.SimplicialCurvature.TwistedSystem
import OAI.Geometry.Skein.WeightedTangle.CentralPotential
import OAI.Geometry.Skein.WeightedTangle.InputLifting
import OAI.Geometry.Skein.WeightedTangle.Realization.Extension
import OAI.Geometry.Skein.WeightedTangle.Realization.InputLayouts

/-!
The two-input comparison lifts the input squares of a twisted diagram and gives a tensor
presentation.
-/

namespace OAI.Geometry.Skein.WeightedTangle.Realization.TensorCompatibility

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.lazyProjDelta false
set_option genInjectivity false

open Manifold.Gluing Set Function FramedFamily
open PhasedTangle hiding ordinaryUnary CompatibleAt

open _root_.CategoryTheory OAI.CategoryTheory.DG PortAction OAI.CategoryTheory.DG.BarGluing
open OAI.CategoryTheory.DG.CoherentSections hiding Component
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open ExtendEvaluation

universe w w'
variable {M N : Manifold.Collars.CollaredPiece 2} {n : ℕ}
  {L : Fin n → Manifold.Collars.CollaredPiece 2}
  {s : Site M} {t : ∀ i, Site (L i)}

section Wet
variable {S : SectionSystem.{w} SiteContexts} {T : SectionSystem.{w'} SiteContexts} {X : Labels}
  {E : TermEvaluation S X} {d : Prop}

lemma adjust {Q : OperationEvaluation E d} {W : FunctorialAction E.interpretation}
    (h : Q.Valid W.toContextAction)
    (A : StationaryOp t s) (j : A.dom) {x y : InputTerms X t} (r : EqualExcept j x y)
    {e u v} (k : E.Up d x e u) (l : E.Up d y e v) (p : ∀ i, i ≠ j.val → u i = v i)
    {m} (hm : At E m (x j) (y j)) (g : (u j).compTotal m = v j) :
    (Q.opIso A x e u).compTotal (ExtendEvaluation.transportHom W A j x y m) = Q.opIso A y e v := by
  obtain ⟨b, hb, kb, q⟩ := S.refl_exists e
  have qb (i) : slotHom S b i = .one (slotVal S e i) := q (slotAt t i)
  have leg : CommSquare (slotHom S b j) m (u j) (v j) := by
    rw [qb]
    exact ⟨(k.leg j).src, (k.leg j).dst.trans hm.src.symm,
      (l.leg j).src, (l.leg j).dst.trans hm.dst.symm,
      by rw [g, ← (l.leg j).src, BundledGrassmannHom.one_compTotal]⟩
  have fixed (i) (ne : i ≠ j.val) : CommutesAtSource (slotHom S b i) (u i) (v i) := by
    rw [p i ne, qb, ← (l.leg i).src]
    exact CommutesAtSource.one _
  have gg := h A j r b (by rw [hb]; exact k) (by rw [kb]; exact l)
    fixed (m.asHom hm.src hm.dst) (by rw [BundledGrassmannHom.put_asHom]; exact leg)
  rw [hb, kb, q, ← (Q.isoFromTo A l).src] at gg
  rw [ExtendEvaluation.transportHom, mapBundled_eq W _ hm]
  exact gg.w.trans (BundledGrassmannHom.one_compTotal _)

variable (C : SystemMap false (𝟭 SiteContexts) S T)

abbrev lower (s : Site M) : categoryAt S s ⟶ categoryAt T s :=
  C.app (oneSite s)

abbrev lowered (E : TermEvaluation S X) : TermEvaluation T X where
  eval {_ s} x := (lower C s).obj (E.eval x)

variable (D : FunctorialAction (lowered C E).interpretation)

def Compatible (W : FunctorialAction E.interpretation) : Prop :=
  ∀ {M N : Manifold.Collars.CollaredPiece 2} {s : Site M} {a : Site N} (A : Context X True a s)
    {x y b},
    At E b x y →
    (mapBundled W A x y b).map (lower C s) = mapBundled D A x y (b.map (lower C a))

lemma low {x e u} (h : E.Up d (t := t) x e u) :
    (lowered C E).Up d x (C.castLiftedObject e)
      (fun i => (u i).map (lower C (t i))) where
  hasFiniteFibers := h.hasFiniteFibers
  leg i := by
    have eqn := C.cast_objectVal (S.push e (slotAt t i))
    rw [C.cast_push] at eqn
    change slotVal T (t := t) (C.castLiftedObject e) i =
      (lower C (t i)).obj (slotVal S e i) at eqn
    rw [eqn]
    exact (h.leg i).run _

def Agrees (Q : OperationEvaluation E d) (q : OperationEvaluation (lowered C E) d) : Prop :=
  ∀ {M : Manifold.Collars.CollaredPiece 2} {n : ℕ} {L : Fin n → Manifold.Collars.CollaredPiece 2}
    {s : Site M} {t : ∀ i, Site (L i)} (A : StationaryOp t s)
    {x e u} (_h : E.Up d x e u),
    (Q.opIso A x e u).map (lower C s) =
      q.opIso A x (C.castLiftedObject e) (fun i => (u i).map (lower C (t i)))

variable {D C}

variable {V : OperationEvaluation E False} {W : FunctorialAction E.interpretation}

lemma cut_opIso (hv : V.Valid W.toContextAction) (law : Compatible C D W)
    (P : FiniteReplacement E) (A : StationaryOp t s) (j : A.dom)
    {I : Finset (Fin n)} {x e u} (k : FiniteOff E (insert j.val I) x e u) :
    (V.opIso A x e u).map (lower C s) =
      ((V.opIso A (P.cut j x) e (P.reset j x u)).map (lower C s)).compTotal
        (ExtendEvaluation.transportHom D A j (P.cut j x) x ((P.delta (x j)).map
              (lower C (t j)))) := by
  have old := P.change j.val k
  have shine := P.isoFromTo_cut j.val x
  have eqn := adjust hv A j (P.equalExcept j.val x) old.up k.up
    (fun _ h => P.reset_of_ne _ h _ _) (at_of shine)
    (P.link_reset j.val (k.leg j).dst)
  rw [← eqn, BundledGrassmannHom.map_compTotal _ ((V.isoFromTo A old.up).meet
    (transportHom_isoFromTo W A j (P.equalExcept j.val x) shine))]
  rw [ExtendEvaluation.transportHom, ExtendEvaluation.transportHom, law _ (at_of shine)]

lemma Agrees.extend {Q : OperationEvaluation E True} {q : OperationEvaluation (lowered C E) True}
    {v : OperationEvaluation (lowered C E) False}
    (ag : Agrees C Q q)
    (hv : V.Valid W.toContextAction) (hl : v.Valid D.toContextAction) (law : Compatible C D W)
    (dense : Dense E) (ext : ExtendEvaluation.Extends Q V) (ext' : ExtendEvaluation.Extends q v) :
    Agrees C V v := by
  obtain ⟨P⟩ := has_finiteReplacement dense
  intro M n L s t A
  suffices ∀ I : Finset (Fin n), ∀ {x e u}, FiniteOff E I x e u →
    (V.opIso A x e u).map (lower C s) =
      v.opIso A x (C.castLiftedObject e) (fun i => (u i).map (lower C (t i))) from
    fun _ _ _ h => this _ (finiteOff_univ h)
  intro I
  induction I using Finset.induction with
  | empty =>
    intro x e u k
    rw [ext A (up_empty k), ext' A (low C (up_empty k))]
    exact ag A (up_empty k)
  | @insert j I _ ih =>
    intro x e u k
    have old := P.change j k
    have same i (ne : i ≠ j) :
        (P.reset j x u i).map (lower C (t i)) = (u i).map (lower C (t i)) :=
      congrArg (fun u => BundledGrassmannHom.map u (lower C _)) (P.reset_of_ne j ne x u)
    by_cases hout : j ∈ A.dom
    · rw [cut_opIso hv law P A ⟨j, hout⟩ k, ih old]
      have shine := P.isoFromTo_cut j x
      exact adjust hl A ⟨j, hout⟩ (P.equalExcept j x) (low C old.up) (low C k.up) same
        (at_of (shine.run _)) ((BundledGrassmannHom.map_compTotal _ ((old.leg j).meet shine)).symm.trans
          (congrArg (fun u => BundledGrassmannHom.map u (lower C _)) (P.link_reset j (k.leg j).dst)))
    · have ne i (h : i ∈ A.dom) : i ≠ j := fun e => hout (e ▸ h)
      rw [← V.unused A old.up k.up (fun i h => P.equalExcept j x i (ne i h))
        (fun i h => P.reset_of_ne j (ne i h) x u), ih old]
      exact v.unused A (low C old.up) (low C k.up)
        (fun i h => P.equalExcept j x i (ne i h)) (fun i h => same i (ne i h))

lemma compatible_of_act
    (h : ∀ {M N : Manifold.Collars.CollaredPiece 2} {s : Site M} {a : Site N}
        (B : Context X True s a)
      {x y} (u : E.interpretation.homology x y),
      mapOnHomology (lower C a) (W.act (x := x) (y := y) B u) =
        D.act (x := x) (y := y) B (mapOnHomology (lower C s) u)) :
    Compatible C D W := by
  intro M N s a B x y b p
  rw [← b.put_asHom p.src p.dst, mapBundled_put, BundledGrassmannHom.map_put,
      BundledGrassmannHom.map_put, mapBundled_put]
  exact congrArg _ (Grassmann.ext (fun _ => h (x := x) (y := y) B _))

end Wet

section Input
open OAI.CategoryTheory.DG.SimplicialCurvature

namespace TensorAction

variable {A : OrdinaryTheory} (R : TwistModel A)

abbrev ambientCategory : Interpretation R.labels where
  category s := (R.ambient s).bundled
  eval x := (R.value x).obj

def PreservesTensor (D : FunctorialAction (ambientCategory R)) : Prop :=
  ∀ {M : Manifold.Collars.CollaredPiece 2} (c : TensorContext R.labels M)
    {x y : R.twistSystem.emptyBoundaryTerms M} (u : R.twistSystem.underlyingHom x y),
    R.underlyingMap _ _ (R.twistSystem.tensorHom c u) = D.act (x := x) (y := y) c.partialContext
      (R.underlyingMap x y u)

lemma preservesTensor {D : FunctorialAction (ambientCategory R)}
    (P : InterpretationMap (ambientCategory R) A.interpretation R.forgetfulLabels.termMap)
    (ink : PreservesAction P D A.action)
    (ff : ∀ {M : Manifold.Collars.CollaredPiece 2} {s : Site M} {x y : ClosedTerm R.labels True s}
        (u : (ambientCategory R).homology x y),
      mapOnHomology (R.enter s) (P.map (x := x) (y := y) u) = u) :
    PreservesTensor R D := by
  intro M c x y u
  let η := R.twistSystem.forgetAtEmpty (M := M)
  have eqn : P.map (x := x) (y := y) (R.underlyingMap x y u) = u :=
    (R.enter_bij (vac M) _ _).injective (ff (x := x) (y := y) _)
  have p := ink c.partialContext ((ambientCategory R).arrow x y (R.underlyingMap x y u))
  have q : P.mapArrow ((ambientCategory R).arrow x y (R.underlyingMap x y u)) =
      A.interpretation.arrow (η x) (η y) u := congrArg (A.interpretation.arrow _ _) eqn
  rw [q] at p
  have e := A.interpretation.arrow_injective (η (c.tensor x)) (η (c.tensor y))
    ((R.twistSystem.tensorHom_eq c u).trans p.symm)
  exact (congrArg (R.underlyingMap _ _) e).trans (ff (x := c.tensor x) (y := c.tensor y) _)

end TensorAction

variable {G : SectionSystem.{w} SiteContexts}

structure TwistPresentation (A : OrdinaryTheory) (K : TwistedSystem G) where
  enter {M : Manifold.Collars.CollaredPiece 2} (s : Site M) :
    (A.interpretation.category s.forgetWeights).dgCategory ⟶ (K.curvedFiber (oneSite s)).cat
  ff {M : Manifold.Collars.CollaredPiece 2} (s : Site M) (x y : A.interpretation.category s.forgetWeights) :
    ((enter s).map x y).QuasiIso
  es {M : Manifold.Collars.CollaredPiece 2} (s : Site M) (x : (K.curvedFiber (oneSite s)).cat.Obj) :
    ∃ y, (K.curvedFiber (oneSite s)).cat.bundled.Isomorphic ((enter s).obj y) x
  trivialPotential {M : Manifold.Collars.CollaredPiece 2} (s : Site M) (no : s.count = 0) : (K.curvedFiber (oneSite s)).P.IsZero
  X : Labels
  forgetfulLabels : ForgetfulLabels X A.labels
  coloredOp {M : Manifold.Collars.CollaredPiece 2} {s : Site M} (x : ClosedTerm X True s) :
    Curved.TwistingCochain (K.curvedFiber (oneSite s)).cat ((enter s).obj (A.interpretation.eval (forgetfulLabels.closedTerm x)))
  solves {M : Manifold.Collars.CollaredPiece 2} {s : Site M} (x : ClosedTerm X True s) :
    (coloredOp x).curvatureDefect (K.curvedFiber (oneSite s)).P = 0

namespace TwistPresentation

variable {A : OrdinaryTheory} {K : TwistedSystem G} (R : TwistPresentation A K)

abbrev twistModel : TwistModel A :=
  { R with
    labels := @R.X
    twist := @R.coloredOp
    zero_of_noPorts := @R.trivialPotential
    ambient := fun s => (K.curvedFiber (oneSite s)).cat
    potential := fun s => (K.curvedFiber (oneSite s)).P }

abbrev termEvaluation : TermEvaluation K.twistSystem R.X where
  eval x := R.twistModel.value x

abbrev reduced := lowered K.reduction R.termEvaluation

structure CompatibleEvaluations where
  D : FunctorialAction R.reduced.interpretation
  q : OperationEvaluation R.reduced False
  valid : q.Valid D.toContextAction
  preservesTensor : TensorAction.PreservesTensor R.twistModel D
  V : OperationEvaluation R.termEvaluation False
  agrees : Agrees K.reduction V q

end TwistPresentation
end Input

open OAI.CategoryTheory.DG.SimplicialCurvature OAI.CategoryTheory.BigradedDG.Curved
open MonoidalCategory

section
variable {A B : DGCat} {x y z : A.Obj}

abbrev pairedArrow (s : Grassmann.Support) (s₀ : A.bundled.cohomology x y) :
    BundledGrassmannHom A :=
  .put (Grassmann.monomial s s₀)

lemma sparks {a b : A.bundled.cohomology x y} (h : ∀ s, pairedArrow s a = pairedArrow s b) :
    a = b := by
  have eqn s : Grassmann.parityProj s a = Grassmann.parityProj s b := by
    simpa only [Grassmann.coeff_monomial, ite_eq_left] using congrArg (Grassmann.coeff s)
      (BundledGrassmannHom.put_injective (h s))
  have p (z : A.bundled.cohomology x y) :
      Grassmann.parityProj ∅ z + Grassmann.parityProj {0} z = z := by
    rw [Grassmann.parityProj_apply, Grassmann.parityProj_apply, Grassmann.paritySign_empty,
        Grassmann.paritySign_singleton]
    module
  rw [← p a, eqn, eqn, p]

lemma pairedArrow_run (f : A ⟶ B) (a : A.bundled.cohomology x y) (s) :
    (pairedArrow s a).map f = pairedArrow s (mapOnHomology f a) :=
  congrArg BundledGrassmannHom.put (GrassmannH.map_monomial ..)

lemma pairedArrow_left (s) (a : A.bundled.cohomology x y) {b : A.bundled.cohomology y z}
    (hb : Morita.Homogeneous 0 b) :
    (pairedArrow s a).compTotal (.plain b) = pairedArrow s (b ⋄ a) :=
  (BundledGrassmannHom.put_compTotal ..).trans (congrArg BundledGrassmannHom.put
      ((GrassmannH.post_pure_left _ hb _).trans (GrassmannH.map_monomial ..)))

lemma pairedArrow_right (s) {a : A.bundled.cohomology x y} (ha : Morita.Homogeneous 0 a)
    (b : A.bundled.cohomology y z) :
    (BundledGrassmannHom.plain a).compTotal (pairedArrow s b) = pairedArrow s (b ⋄ a) :=
  (BundledGrassmannHom.put_compTotal ..).trans (congrArg BundledGrassmannHom.put
      ((GrassmannH.post_pure_right _ _ ha).trans (GrassmannH.map_monomial ..)))

private lemma ident_eq :
    GrassmannH.ident (𝟙_ DGCat) () = GrassmannH.unitVec :=
  (GrassmannH.represents_one _ _).unique GrassmannH.represents_unitVec

private lemma pair_unit (a : BundledGrassmannHom A) :
    ((BundledGrassmannHom.one (A := 𝟙_ DGCat) ()).pair a).map (λ_ A).hom = a := by
  apply congrArg BundledGrassmannHom.put
  change GrassmannH.arrow (λ_ _).hom (GrassmannH.pair (GrassmannH.ident (𝟙_ DGCat) ()) a.val) =
    a.val
  erw [TensorCompatibility.ident_eq]
  exact GrassmannH.arrow_leftUnitor _

private lemma unit_pair (a : BundledGrassmannHom A) :
    a.map (λ_ A).inv = (BundledGrassmannHom.one (A := 𝟙_ DGCat) ()).pair a := by
  nth_rw 1 [← pair_unit a]
  rw [← BundledGrassmannHom.map_comp, Iso.hom_inv_id, BundledGrassmannHom.map_id]

lemma east_pair (a : A.Obj) (b : BundledGrassmannHom B) :
    b.map (includeRight a B) = (BundledGrassmannHom.one a).pair b := by
  have h : (λ_ B).inv ≫ (DGCat.point a ⊗ₘ 𝟙 B) = includeRight a B :=
    by rw [left_includeRight_inv, includeRight_nat, Category.id_comp]; rfl
  rw [← h, BundledGrassmannHom.map_comp, unit_pair, BundledGrassmannHom.map_pair,
      BundledGrassmannHom.map_one, BundledGrassmannHom.map_id]
  rfl

end

section
variable {A B C : DGCat} {x y : A.Obj} (f : A ⟶ B)

lemma pairedArrow_cross {x' y' : B.Obj} (u : A.bundled.cohomology x y)
    (v : B.bundled.cohomology x' y')
    {p : B.bundled.cohomology (f.obj x) x'} {q : B.bundled.cohomology (f.obj y) y'}
    {m n : BundledGrassmannHom B}
    (gp : Morita.Homogeneous 0 p) (gq : Morita.Homogeneous 0 q) (pm : BundledGrassmannHom.plain p =
        m) (qn : BundledGrassmannHom.plain q = n) :
    q ⋄ mapOnHomology f u = v ⋄ p ↔
      ∀ s, ((pairedArrow s u).map f).compTotal n = m.compTotal (pairedArrow s v) := by
  cases pm; cases qn
  simp_rw [pairedArrow_run, pairedArrow_left _ _ gq, pairedArrow_right _ gp]
  exact ⟨fun h _ => congrArg _ h, sparks⟩

end

section
variable {P : WithPotential} {x y : (twist.obj P).Obj} {u}
variable (h : IsoFromTo u x y)

lemma homogeneous_specialize : Morita.Homogeneous 0 (specialize h.val) :=
  (mapOnHomology (WithPotential.specialize.app P)).map_degree h.gr

lemma plain_specialize :
    BundledGrassmannHom.plain (specialize h.val) = u.map (WithPotential.specialize.app P) :=
  (BundledGrassmannHom.map_plain h.val (WithPotential.specialize.app P) rfl rfl).symm.trans
    (congrArg (fun v => BundledGrassmannHom.map v (WithPotential.specialize.app P)) h.plain_val)

end

/-! Binary `StationaryOp` geometry, with leg in slot zero. -/

abbrev profile (M : Manifold.Collars.CollaredPiece 2) : Fin 2 → Site M := fun _ => vac M

abbrev westSlot (M) := slotAt (profile M) 0

abbrev eastSlot (M) := slotAt (profile M) 1

section

lemma slot_live (i : Fin 2) :
    live (slotAt (profile M) i) = {i} := by

  exact (TermContext.pick_live (x := Families.bundleSites _) (fun _ : Fin 1 => i)
    (fun _ _ _ => Subsingleton.elim ..)).trans Set.range_const

lemma slotsCut (M) : Cuts (westSlot M) (eastSlot M) :=
  ⟨(inputIndex (profile M) 0).good, (inputIndex (profile M) 1).good, by
    rw [westSlot, eastSlot, slot_live, slot_live]
    change ({1} : Set (Fin 2)) = {0}ᶜ
    ext i
    fin_cases i <;> simp⟩

abbrev twosome {I : Type*} (x y : I) (i : Fin 2) : I :=
  if i = 0 then x else y

lemma is_zero (i : Fin 2) (h : i ≠ 1) : i = 0 := by
  fin_cases i
  · rfl
  · exact False.elim (h rfl)

def numerate : Bool → Fin 2 := fun b => if b then 1 else 0

lemma numerate_inj : Function.Injective numerate := by
  intro a b h
  cases a <;> cases b <;> simp_all [numerate]

variable {X : Labels} (c : TensorContext X M)

lemma finiteNonzeroFibers : WeightedTangle.FiniteNonzeroFibers c.regularOp.profile := by
  rw [c.clean]; exact FiniteNonzeroFibers.zero

def tensorOp : StationaryOp (profile M) (vac M) :=
  StationaryOp.resolvedTangle (t := profile M) numerate_inj c.regularOp (finiteNonzeroFibers c)

lemma resolvedTangle (i : Fin 2) : i ∈ (tensorOp c).dom := by
  fin_cases i
  · exact StationaryOp.resolvedTangle_mem numerate_inj _ _ false
  · exact StationaryOp.resolvedTangle_mem numerate_inj _ _ true

abbrev tensorInputTerms (x : ClosedTerm X True (vac M)) : InputTerms X (profile M) :=
  twosome c.leg x

lemma pace (x y) : EqualExcept 1 (tensorInputTerms c x) (tensorInputTerms c y) := by
  intro i h; rw [is_zero i h]; rfl

lemma partialContext (x) :
    (tensorOp c).partialContext (tensorInputTerms c x) ⟨1, resolvedTangle c 1⟩ = c.partialContext := by
  refine (StationaryOp.resolvedTangle_partialContext numerate_inj _ _ (tensorInputTerms c x) true).trans ?_
  apply Term.partialSubstitution_eq
  exact fun | false => fun _ => rfl | true => fun h => (h rfl).elim

lemma join_eq_tensor (x) : (tensorOp c).join (tensorInputTerms c x) = c.tensor x := by
  rw [← StationaryOp.partialContext_fill_self _ _ ⟨1, resolvedTangle c 1⟩, partialContext]
  rfl

end

namespace TwistPresentation.CompatibleEvaluations

variable {G : SectionSystem.{w} SiteContexts} {K : TwistedSystem G} {A : OrdinaryTheory}
  {R : TwistPresentation A K}
  (W : CompatibleEvaluations R) (c : TensorContext R.X M)
  (P : K.Split (westSlot M) (eastSlot M))

structure AtInputContext (x : ClosedTerm R.X True (vac M)) where
  e : K.twistSystem.LiftedObject (inputContext (profile M))
  atInput (i) : slotVal K.twistSystem e i = R.twistModel.value (tensorInputTerms c x i)

lemma nonempty_atInputContext (x) : Nonempty (AtInputContext c x) :=

  (Realization.enter K.twistSystem (profile M) (fun i => R.twistModel.value (tensorInputTerms c x i))).elim (fun e h => ⟨⟨e, h⟩⟩)

abbrev parallel : K.curvedFiber (inputContext (profile M)) ⟶ K.curvedFiber (oneSite (vac M)) :=
  K.activeMap ((tensorOp c).active (resolvedTangle c))

abbrev pass (x : ClosedTerm R.X True (vac M)) (i : Fin 2) :
    BundledGrassmannHom (categoryAt K.twistSystem (vac M)) :=
  .one (R.twistModel.value (tensorInputTerms c x i))

variable {c} {x y : ClosedTerm R.X True (vac M)}

lemma showUp (a : AtInputContext c x) : R.termEvaluation.Up False (tensorInputTerms c x) a.e (pass c x) :=
  ⟨fun _ => Term.hasFiniteFibers_false _, fun i => by rw [a.atInput]; exact IsoFromTo.one _⟩

abbrev atInputInputContext (a : AtInputContext c x) :
    TwistedObject (K.curvedFiber (inputContext (profile M))).P :=
  K.twistSystem.objectVal a.e

abbrev integralComparison (a : AtInputContext c x) :=
  W.V.opIso (tensorOp c) (tensorInputTerms c x) a.e (pass c x)

lemma left (a : AtInputContext c x) :
    IsoFromTo (P.twistSplit.splitIso a.e) ((twist.map P.δ).obj (atInputInputContext a))
      ((R.twistModel.value c.leg).externalTensor (R.twistModel.value x)) := by
  refine ⟨P.twistSplit.src a.e, ?_, P.twistSplit.invertible a.e⟩
  refine (P.twistSplit.dst a.e).trans ?_
  let d := K.curvedFiber (oneSite (vac M))
  have ha : slotVal K.twistSystem a.e 0 = R.twistModel.value c.leg := a.atInput 0
  have hb : slotVal K.twistSystem a.e 1 = R.twistModel.value x := a.atInput 1
  exact congrArg (WithPotential.tensorMap false d d).obj (congrArg₂ Prod.mk ha hb)

lemma right (a : AtInputContext c x) :
    IsoFromTo (W.integralComparison a) ((twist.map (parallel c)).obj (atInputInputContext a))
      (R.twistModel.value (c.tensor x)) := by
  have h := W.V.isoFromTo (tensorOp c) (showUp a)
  rw [K.twistSystem.push_objectVal _ ((tensorOp c).active (resolvedTangle c)), join_eq_tensor] at h
  exact h

/-! Read on reductions. -/

abbrev leave (a : AtInputContext c x) : K.baseSystem.LiftedObject (inputContext (profile M)) :=
  K.reduction.castLiftedObject a.e

abbrev supportedAt (x : ClosedTerm R.X True (vac M)) :
    BundledGrassmannHom (categoryAt K.baseSystem (vac M)) :=
  .one ((R.twistModel.value x).obj)

lemma pass_run (x : ClosedTerm R.X True (vac M)) (i : Fin 2) :
    (pass c x i).map (lower K.reduction _) = supportedAt (tensorInputTerms c x i) :=
  BundledGrassmannHom.map_one ..

abbrev rightOpIso (a : AtInputContext c x) :=
  W.q.opIso (tensorOp c) (tensorInputTerms c x) (leave a) (fun i => supportedAt (tensorInputTerms c x i))

lemma up (a : AtInputContext c x) :
    R.reduced.Up False (tensorInputTerms c x) (leave a) (fun i => supportedAt (tensorInputTerms c x i)) :=
  (funext fun i => pass_run (c := c) x i) ▸ low K.reduction (showUp a)

lemma plain_right (a : AtInputContext c x) :
    BundledGrassmannHom.plain (specialize (W.right a).val) = W.rightOpIso a :=
  (plain_specialize _).trans ((W.agrees _ (showUp a)).trans
    (congrArg _ (funext fun i => pass_run (c := c) x i)))

lemma plain_left (a : AtInputContext c x) :
    BundledGrassmannHom.plain (specialize (CompatibleEvaluations.left P a).val) =
      P.baseSplit.splitIso (leave a) :=
  (plain_specialize _).trans (P.reduction a.e).symm

variable (a : AtInputContext c x) (b : AtInputContext c y)
  (u : R.reduced.interpretation.homology x y)

lemma lift_inputs_on (s) :
    ∃ g : K.baseSystem.LiftedArrow (inputContext (profile M)),
      K.baseSystem.src g = leave a ∧ K.baseSystem.dst g = leave b ∧
      slotHom K.baseSystem g 0 = supportedAt c.leg ∧ slotHom K.baseSystem g 1 =
        pairedArrow s u := by
  obtain ⟨g, h, k, notes⟩ := lift_inputs K.baseSystem (profile M) (leave a) (leave b)
    (twosome (supportedAt c.leg) (pairedArrow s u))
    (by intro i; fin_cases i; exact ((up a).leg 0).src; exact ((up a).leg 1).src)
    (by intro i; fin_cases i; exact ((up b).leg 0).src; exact ((up b).leg 1).src)
  exact ⟨g, h, k, notes 0, notes 1⟩

private lemma valid_at (s) (g : K.baseSystem.LiftedArrow (inputContext (profile M)))
    (src : K.baseSystem.src g = leave a) (dst : K.baseSystem.dst g = leave b)
    (l : slotHom K.baseSystem g 0 = supportedAt c.leg) (r : slotHom K.baseSystem g 1 =
        pairedArrow s u) :
    CommSquare ((K.baseSystem.arrowVal g).map (parallel c).hom)
      (pairedArrow s (W.D.act c.partialContext u)) (W.rightOpIso a) (W.rightOpIso b) := by
  have fixed i (ne : i ≠ 1) :
      CommutesAtSource (slotHom K.baseSystem g i) (supportedAt (tensorInputTerms c x i))
        (supportedAt (tensorInputTerms c y i)) := by
    rw [is_zero i ne, l]
    erw [show tensorInputTerms c x 0 = c.leg from rfl]
    exact CommutesAtSource.one (supportedAt c.leg)
  have active :
      CommSquare (slotHom K.baseSystem g 1) (pairedArrow s u) (supportedAt (tensorInputTerms c x 1))
        (supportedAt (tensorInputTerms c y 1)) :=
    by rw [r]; exact CommSquare.verticalId (pairedArrow s u)
  have h := W.valid (tensorOp c) ⟨1, resolvedTangle c 1⟩ (pace c x y) g
    (by rw [src]; exact up a)
    (by rw [dst]; exact up b)
    fixed (Grassmann.monomial s u) active
  rw [src, dst, partialContext, GrassmannH.map_monomial, K.baseSystem.send_arrowVal _
      ((tensorOp c).active (resolvedTangle c))] at h
  exact h

abbrev mapArrow (u : R.reduced.interpretation.homology x y) :=
  mapOnHomology (includeRight (R.twistModel.value c.leg).obj (R.twistModel.ambientVacuum M)) u

lemma peel_at (s) (g : K.baseSystem.LiftedArrow (inputContext (profile M)))
    (src : K.baseSystem.src g = leave a) (dst : K.baseSystem.dst g = leave b)
    (l : slotHom K.baseSystem g 0 = supportedAt c.leg) (r : slotHom K.baseSystem g 1 =
        pairedArrow s u) :
    ((K.baseSystem.arrowVal g).map P.δ.hom).compTotal (P.baseSplit.splitIso (leave b)) =
      (P.baseSplit.splitIso (leave a)).compTotal (pairedArrow s (mapArrow (c := c) u)) := by
  have wing : (((slotHom K.baseSystem g 0).pair (slotHom K.baseSystem g 1)).map (𝟙 _)) =
      pairedArrow s (mapArrow (c := c) u) := by
    rw [l, r, BundledGrassmannHom.map_id]
    exact (east_pair (R.twistModel.value c.leg).obj (pairedArrow s u)).symm.trans
      (pairedArrow_run _ _ _)
  rw [← src, ← dst]
  exact (P.baseSplit.square g).trans (congrArg
      ((P.baseSplit.splitIso (K.baseSystem.src g)).compTotal) wing)

lemma leave_item : K.baseSystem.objectVal (leave a) = (atInputInputContext a).obj :=
  K.reduction.cast_objectVal _

lemma lift_inputs_square
    (f : (K.curvedFiber (inputContext (profile M))).cat.bundled.cohomology
        (atInputInputContext a).obj (atInputInputContext b).obj)
    (h' : ∀ s, ((pairedArrow s f).map P.δ.hom).compTotal (P.baseSplit.splitIso (leave b)) =
      (P.baseSplit.splitIso (leave a)).compTotal (pairedArrow s (mapArrow (c := c) u))) (s) :
    ((pairedArrow s f).map (parallel c).hom).compTotal (W.rightOpIso b) =
      (W.rightOpIso a).compTotal (pairedArrow s (W.D.act (x := x) (y := y) c.partialContext
            u)) := by
  obtain ⟨g, src, dst, l, r⟩ := lift_inputs_on a b u s
  have ns : (K.baseSystem.arrowVal g).src = (atInputInputContext a).obj := by
    rw [K.baseSystem.arrowVal_src, src]
    exact leave_item a
  have nt : (K.baseSystem.arrowVal g).dst = (atInputInputContext b).obj := by
    rw [K.baseSystem.arrowVal_dst, dst]
    exact leave_item b
  have note : pairedArrow s f = K.baseSystem.arrowVal g := by
    refine BundledGrassmannHom.same P.dk.1 ns.symm nt.symm ?_
    have ends : (P.baseSplit.splitIso (leave b)).src = P.δ.hom.obj (atInputInputContext b).obj :=
      (P.baseSplit.src _).trans (congrArg _ (leave_item b))
    exact (P.baseSplit.invertible _).solve_right _ _
      ends.symm ((congrArg P.δ.hom.obj nt).trans ends.symm)
      ((h' s).trans (peel_at P a b u s g src dst l r).symm)
  exact note.symm ▸ (W.valid_at a b u s g src dst l r).w.symm

include W in
lemma exists_tensorSpan (P : K.Split (westSlot M) (eastSlot M)) (c : TensorContext R.X M) :
    Nonempty (TensorSpan R.twistModel c) := by
  let inputContextWitness (x : ClosedTerm R.X True (vac M)) := (nonempty_atInputContext c x).some
  exact ⟨{
    source := (K.curvedFiber (inputContext (profile M))).cat
    potential := (K.curvedFiber (inputContext (profile M))).P
    l := P.δ.hom
    r := (parallel c).hom
    preservesTensorPotential := P.δ.sends
    preservesPotential := (parallel c).sends
    ff := fun x y => mapH_bijective _ (P.dk.1 x y)
    liftObj := fun y => atInputInputContext (inputContextWitness y)
    left := fun y => (CompatibleEvaluations.left P (inputContextWitness y)).iso
    right := fun y => (W.right (inputContextWitness y)).iso
    compatibleOnHom := by
      intro x y u f h
      rewrite [W.preservesTensor]
      let a := inputContextWitness x
      let b := inputContextWitness y
      let v : R.reduced.interpretation.homology x y := R.twistModel.underlyingMap x y u
      have h' := (pairedArrow_cross P.δ.hom f (mapArrow (c := c) v)
        (homogeneous_specialize (CompatibleEvaluations.left P a)) (homogeneous_specialize (CompatibleEvaluations.left P b))
        (plain_left P a) (plain_left P b)).mp h
      exact (pairedArrow_cross (parallel c).hom f (W.D.act (x := x) (y := y) c.partialContext v)
        (homogeneous_specialize (W.right a)) (homogeneous_specialize (W.right b))
        (W.plain_right a) (W.plain_right b)).mpr
          (W.lift_inputs_square P a b v f h')
  }⟩

end TwistPresentation.CompatibleEvaluations

variable {G : SectionSystem.{w} SiteContexts} {K : TwistedSystem G} {A : OrdinaryTheory}
  (R : TwistPresentation A K)

lemma TwistPresentation.tensorPresentation
    (split : ∀ M, Nonempty (K.Split (westSlot M) (eastSlot M)))
    (hit : LabelSurjective R.twistModel.integral)
    {Q : OperationEvaluation R.termEvaluation True} {q : OperationEvaluation R.reduced True}
    (ag : Agrees K.reduction Q q)
    {W : FunctorialAction R.termEvaluation.interpretation}
      {D : FunctorialAction R.reduced.interpretation}
    (valid : Q.Valid W.toContextAction) (valid' : q.Valid D.toContextAction)
    (law : Compatible K.reduction D W)
    (swings : TensorAction.PreservesTensor R.twistModel D) :
    TensorPresentation R.twistModel := by
  have dense : Dense R.termEvaluation := by
    intro _ s x
    obtain ⟨y, ⟨i⟩⟩ := hit s (R.twistModel.value x)
    exact ⟨_, Term.HasFiniteFibers.atom y, ⟨(IsoFromTo.of_iso i).symm.iso⟩⟩
  have dense' : Dense R.reduced := by
    intro _ s x
    obtain ⟨y, k, ⟨i⟩⟩ := dense x
    exact ⟨y, k, ⟨((IsoFromTo.of_iso i).run (lower K.reduction s)).iso⟩⟩
  obtain ⟨V, h, hv⟩ := ExtendEvaluation.unrestrictedEvaluation dense valid
  obtain ⟨v, l, hl⟩ := ExtendEvaluation.unrestrictedEvaluation dense' valid'
  let L : R.CompatibleEvaluations := ⟨D, v, hl, swings, V, Agrees.extend ag hv hl law dense h l⟩
  exact ⟨hit, fun {_} => L.exists_tensorSpan (split _).some⟩

end

end OAI.Geometry.Skein.WeightedTangle.Realization.TensorCompatibility
