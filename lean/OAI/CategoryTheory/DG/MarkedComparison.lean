import OAI.CategoryTheory.BigradedDG.KernelAdjunctions
import OAI.CategoryTheory.BigradedDG.Morita.Transposition
import OAI.CategoryTheory.DG.ArrowMonoid
import OAI.CategoryTheory.DG.DGCat.Opposite

/-!
Quasi-fully faithful marked arrows lift comparisons on cohomology. Right adjoint bimodules realize
opposite arrows.
-/

/-!
## Fully faithful arrows

Postcomposition is bijective onto marked arrows landing on corresponding labels.
-/

namespace OAI.CategoryTheory.DG

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor
open Function (Bijective Surjective Injective)
open OAI.Algebra.BigradedComplex BigradedDG

namespace MarkedDG
open ArrowMonoid ArrowUnit

section
variable {I J K : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J}
  {C : Morita.IndexedCategory K}
  {f : I → J} {g : J → K}
  {G : Morita.QuasiFunctor B C g} (ff : G.FullyFaithful) (r : Morita.RightAdjoint G)

private def liftArrow (ff : G.FullyFaithful) (r : Morita.RightAdjoint G)
    (H : Morita.QuasiFunctor A C (fun i => g (f i))) : Morita.QuasiFunctor A B f where
  bimodule := H.bimodule ⊚ r.bimodule
  mark i := H.mark i ⋈ r.generator (f i)
  degree_mark i := (H.degree_mark i).barPairing_zero (r.generator_gr _)
  universal i j := by
    simp only [Morita.barPairing_rightAction]
    apply (H.barPairing_bij ..).comp
    erw [← funext (@Morita.RightAdjoint.generator_turn _ _ _ _ _ _ r j (f i))]
    exact ((r.generator_corepresentable j).bij (g (f i))).comp (ff j (f i))

private lemma comp_liftArrow (F : Morita.QuasiFunctor A B f) :
    F.markedMap = (liftArrow ff r (F.compose G)).markedMap := by
  rw [marked_eq]
  refine ⟨Morita.QuasiFunctor.pathOfMark _ _ (r.insertUnitRight F.bimodule) ?_⟩
  intro i
  dsimp only [liftArrow, Morita.QuasiFunctor.compose]
  exact r.insertUnitRight_h _

private lemma liftArrow_comp (H : Morita.QuasiFunctor A C (fun i => g (f i))) :
    (liftArrow ff r H).markedMap ≫ G.markedMap = H.markedMap := by
  rw [← marked_comp, marked_eq]
  refine ⟨Morita.QuasiFunctor.pathOfMark _ _ (r.applyCounitRight H.bimodule) ?_⟩
  intro i
  dsimp only [liftArrow, Morita.QuasiFunctor.compose]
  exact r.applyCounitRight_h _

private lemma liftArrow_congr {H H' : Morita.QuasiFunctor A C (fun i => g (f i))}
    (e : H.markedMap = H'.markedMap) :
    (liftArrow ff r H).markedMap = (liftArrow ff r H').markedMap := by
  obtain ⟨p⟩ := marked_eq.mp e
  rw [marked_eq]
  refine ⟨⟨p.eqv.append r.bimodule, ?_⟩⟩
  intro i
  dsimp only [liftArrow]
  rw [Morita.Zigzag.append_barPairing, p.mark]

end

variable {W X Y Z : MarkedDG}
namespace QuasiFullyFaithful
variable {g : Y ⟶ Z} (ff : QuasiFullyFaithful g)

include ff

lemma lift_exists (h : X ⟶ Z) (f : X.Obj → Y.Obj)
    (hf : ∀ i, h.obj i = g.obj (f i)) :
    ∃ a : X ⟶ Y, a.obj = f ∧ a ≫ g = h := by
  induction g using induction with | named r G =>
  induction h using induction with | named p H =>
  have e : p = fun i => r (f i) := funext hf
  subst p
  have ff' : G.FullyFaithful := ff
  exact ⟨_, rfl, liftArrow_comp ff' G.rightAdjointData H⟩

lemma cancel {a b : X ⟶ Y} (hab : ∀ i, a.obj i = b.obj i) (e : a ≫ g = b ≫ g) :
    a = b := by
  induction g using induction with | named r G =>
  induction a using induction with | named f F =>
  induction b using induction with | named t B =>
  have eq : f = t := funext hab
  subst t
  have ff' : G.FullyFaithful := ff
  rw [comp_liftArrow ff' G.rightAdjointData F, comp_liftArrow ff' G.rightAdjointData B]
  rw [← marked_comp, ← marked_comp] at e
  exact liftArrow_congr ff' G.rightAdjointData e

omit ff in
noncomputable def lift (ff : QuasiFullyFaithful g) (h : X ⟶ Z) (f : X.Obj → Y.Obj)
    (hf : ∀ i, h.obj i = g.obj (f i)) : X ⟶ Y :=
  .mk f (by
    have w := ff.lift_exists h f hf
    exact w.choose_spec.1 ▸ w.choose.cls)

lemma lift_obj (h : X ⟶ Z) (f : X.Obj → Y.Obj) (hf) :
    (ff.lift h f hf).obj = f := rfl

lemma lift_comp (h : X ⟶ Z) (f : X.Obj → Y.Obj) (hf) :
    ff.lift h f hf ≫ g = h := by
  have w := ff.lift_exists h f hf
  have e : ff.lift h f hf = w.choose := by
    unfold QuasiFullyFaithful.lift
    have aux (a : X ⟶ Y) (t : X.Obj → Y.Obj) (e : a.obj = t) :
        Hom.mk t (e ▸ a.cls) = a := by cases e; rfl
    exact aux _ _ _
  rw [e]
  exact w.choose_spec.2

lemma comparison {a b : X ⟶ Y} {p : X.Obj → ArrowUnit Y.dg}
    (hp : ∀ i, RepresentsIso (a.obj i) (b.obj i) (p i))
    (e : Comparison (a ≫ g) (b ≫ g) (fun i => g.arrowUnit (p i))) :
    Comparison a b p := by
  let c := a.shift b.obj p hp
  have v : Comparison a c p := a.comparison_shift _ _ _
  have eq : c = b := ff.cancel (fun _ => rfl) ((v.post g).eq e)
  rwa [eq] at v

lemma comparison_lift {a b : X ⟶ Y} {q : X.Obj → ArrowUnit Z.dg}
    (e : Comparison (a ≫ g) (b ≫ g) q) :
    ∃ p, Comparison a b p ∧ ∀ i, g.arrowUnit (p i) = q i := by
  choose p hp hq using fun i => ff.arrowUnit_surj (i := a.obj i) (j := b.obj i) (e.representsIso i)
  exact ⟨p, ff.comparison hp (e.congr fun i => (hq i).symm), hq⟩

lemma isIso (bij : Bijective g.obj) : IsIso g := by
  let e := Equiv.ofBijective g.obj bij
  obtain ⟨a, ha, eq⟩ := ff.lift_exists (𝟙 Z) e.symm (fun i => (e.apply_symm_apply i).symm)
  refine ⟨a, ff.cancel ?_ ?_, eq⟩
  · intro i
    rw [comp_obj, id_obj, ha]
    exact e.symm_apply_apply i
  · rw [assoc, eq, id_comp, comp_id]

end QuasiFullyFaithful

lemma qff_id (X : MarkedDG) : QuasiFullyFaithful (𝟙 X) := by
  intro i j
  rw [funext id_map]
  exact Function.bijective_id

lemma obj_bij_of_iso (a : X ⟶ Y) [IsIso a] : Bijective a.obj :=
  (isIso_iff_bijective (labels.map a)).mp inferInstance

lemma qff_of_iso (a : X ⟶ Y) [IsIso a] : QuasiFullyFaithful a := by
  intro i j
  constructor
  · intro x y eq
    apply tag_inj
    calc
      _ = (inv a).monoidMap (a.monoidMap (tag x)) := by rw [← comp_monoidMap, IsIso.hom_inv_id, id_monoidMap]
      _ = (inv a).monoidMap (a.monoidMap (tag y)) := by rw [Hom.monoidMap_tag a,Hom.monoidMap_tag a,eq]
      _ = _ := by rw [← comp_monoidMap,IsIso.hom_inv_id,id_monoidMap]
  · intro y
    have h := (inv a).read (represents_tag y)
    have e (i) : (inv a).obj (a.obj i) = i :=
      congrFun (congrArg (fun f => f.obj) (IsIso.hom_inv_id a)) i
    rw [e, e] at h
    refine ⟨h.hom, tag_inj ?_⟩
    rw [← Hom.monoidMap_tag, h.tag_hom, ← comp_monoidMap, IsIso.inv_hom_id, id_monoidMap]

lemma Comparison.qff {a b : X ⟶ Y} {p : X.Obj → ArrowUnit Y.dg}
    (e : Comparison a b p) (ha : QuasiFullyFaithful a) : QuasiFullyFaithful b := by
  intro i j
  constructor
  · intro x y eq
    apply tag_inj
    apply ha.monoidMap_inj (represents_tag x) (represents_tag y)
    have en := e.natural (represents_tag x)
    have hy : b.monoidMap (tag x) = b.monoidMap (tag y) := by rw [Hom.monoidMap_tag,Hom.monoidMap_tag,eq]
    rw [hy, e.natural (represents_tag y)] at en
    exact (p j).isUnit.mul_right_cancel en.symm
  · intro y
    obtain ⟨m, hm, h⟩ :=
      ha.monoidMap_surj (((e.representsIso i).represents.mul (represents_tag y)).mul
          (e.representsIso j).inv.represents)
    refine ⟨hm.hom, tag_inj ?_⟩
    rw [← Hom.monoidMap_tag, hm.tag_hom]
    apply (p i).isUnit.mul_left_cancel
    rw [e.natural hm, h, mul_assoc, Units.inv_mul, mul_one]

/-- Fully faithful and essentially surjective. -/
structure DKEquivalence (a : X ⟶ Y) : Prop where
  qff : QuasiFullyFaithful a
  cover (y : Y.Obj) : ∃ x, ∃ p : ArrowUnit Y.dg, RepresentsIso y (a.obj x) p

lemma Comparison.dk {a b : X ⟶ Y} {p : X.Obj → ArrowUnit Y.dg}
    (e : Comparison a b p) (ha : DKEquivalence a) : DKEquivalence b where
  qff := e.qff ha.qff
  cover y := let ⟨x, _, h⟩ := ha.cover y; ⟨x, _, h.mul (e.representsIso x)⟩

lemma dk_of_iso (a : X ⟶ Y) [IsIso a] : DKEquivalence a where
  qff := qff_of_iso a
  cover y := by
    obtain ⟨x, rfl⟩ := (obj_bij_of_iso a).surjective y
    exact ⟨x, 1, representsIso_one.mpr rfl⟩

lemma DKEquivalence.comp {a : X ⟶ Y} {b : Y ⟶ Z} (ha : DKEquivalence a) (hb : DKEquivalence b) :
    DKEquivalence (a ≫ b) where
  qff := ha.qff.comp hb.qff
  cover z := by
    obtain ⟨y, _, p⟩ := hb.cover z
    obtain ⟨x, _, q⟩ := ha.cover y
    exact ⟨x, _, p.mul (b.representsIso q)⟩

lemma DKEquivalence.lift {b : Y ⟶ Z} (hb : DKEquivalence b) (h : X ⟶ Z) :
    ∃ a p, Comparison h (a ≫ b) p := by
  choose f p hp using fun i => hb.cover (h.obj i)
  let k := h.shift (fun i => b.obj (f i)) p hp
  obtain ⟨a, _, ha⟩ := hb.qff.lift_exists k f (fun _ => rfl)
  exact ⟨a, p, ha.symm ▸ h.comparison_shift _ _ _⟩

lemma DKEquivalence.of_comp_left {a : X ⟶ Y} {b : Y ⟶ Z} (hb : DKEquivalence b)
    (hc : DKEquivalence (a ≫ b)) :
    DKEquivalence a where
  qff := by
    intro i j
    obtain h := hc.qff i j
    rw [funext (comp_map a b)] at h
    exact (Function.Bijective.of_comp_iff' (hb.qff _ _) _).mp h

  cover y := by
    obtain ⟨x, _, p⟩ := hc.cover (b.obj y)
    obtain ⟨_, q, _⟩ := hb.qff.arrowUnit_surj (j := a.obj x) p
    exact ⟨x, _, q⟩

lemma DKEquivalence.of_comp_right {a : X ⟶ Y} {b : Y ⟶ Z} (ha : DKEquivalence a)
    (hc : DKEquivalence (a ≫ b)) :
    DKEquivalence b := by
  obtain ⟨s, _, p⟩ := ha.lift (𝟙 Y)
  have hs : DKEquivalence s := ha.of_comp_left (p.dk (dk_of_iso _))
  have q := p.post b
  rw [id_comp, assoc] at q
  exact q.symm.dk (hs.comp hc)

end MarkedDG

end

end OAI.CategoryTheory.DG

/-! ## Postcomposition with strict functors -/

namespace OAI.CategoryTheory.DG

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor
open Function (Bijective Surjective Injective)
open OAI.Algebra.BigradedComplex BigradedDG

namespace MarkedDG
open ArrowMonoid ArrowUnit

variable {I J K : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J}
  {C : Morita.IndexedCategory K} {f : I → J}

lemma post (F : Morita.QuasiFunctor A B f) (s : Morita.DGFunctor B C)
    (G : Morita.QuasiFunctor A C (fun i => s.obj (f i)))
    (z : Morita.DerivedMap F.bimodule (G.bimodule.resR s)) (mark : ∀ i, z.cohomMap (F.mark i) =
        G.mark i) :
    F.markedMap ≫ strict s = G.markedMap := by
  change (F.compose (Morita.toQuasiFunctor s)).markedMap = G.markedMap
  rw [marked_eq]
  refine ⟨Morita.QuasiFunctor.pathOfMark _ _ ((z.append _).trans (G.bimodule.returnMap s).toZigzag)
      ?_⟩
  intro i
  dsimp only [Morita.QuasiFunctor.compose]
  rw [Morita.Zigzag.trans_cohomMap, Morita.Zigzag.append_barPairing, Morita.BimoduleMap.toZigzag_h,
      Morita.Bimodule.returnMap_barPairing]
  exact mark i

def strictRight (s : Morita.DGFunctor B C) : Morita.RightAdjoint (Morita.toQuasiFunctor s) where
  bimodule := C.diagonal.resR s
  counit := (C.diagonal.returnMap s).toZigzag
  counit_bijective u y := by
    simp only [Morita.BimoduleMap.toZigzag_h, Morita.Bimodule.returnMap_barPairing]
    exact Function.bijective_id

lemma strictRight_generator (s : Morita.DGFunctor B C) (j) :
    (strictRight s).generator j = C.one (s.obj j) := by
  have h := (strictRight s).generator_contract j
  dsimp only [strictRight] at h
  rw [Morita.BimoduleMap.toZigzag_h, Morita.Bimodule.returnMap_barPairing] at h
  exact h

def restrictionCounit (P : Morita.Bimodule A C) (s : Morita.DGFunctor B C) :
    Morita.BalancedPairing P (strictRight s).bimodule (P.resR s) where
  pairing i j k := P.pairRight i j (s.obj k)
  balance _ _ _ _ _ _ _ := (P.underlying.assocRight ..).symm
  left _ _ _ _ _ _ _ := P.underlying.assoc' ..
  right _ _ _ _ _ _ _ := P.underlying.assocRight ..

lemma restrictionCounit_generator (P : Morita.Bimodule A C) (s : Morita.DGFunctor B C) {i j}
    (x : P.cohomology i (s.obj j)) :
    (restrictionCounit P s).barMap.mapCohomology (x ⋈ (strictRight s).generator j) = x := by
  rw [Morita.BalancedPairing.barPairing, strictRight_generator]
  exact Morita.rightAction_one x

def restrictionUnit (P : Morita.Bimodule A B) (s : Morita.DGFunctor B C) :
    Morita.DerivedMap P ((P ⊚ (Morita.toQuasiFunctor s).bimodule).resR s) :=
  ((strictRight s).insertUnitRight P).trans (restrictionCounit _ s).barMap.toZigzag

lemma restrictionUnit_h (P : Morita.Bimodule A B) (s : Morita.DGFunctor B C) {i j}
    (x : P.cohomology i j) :
    (restrictionUnit P s).cohomMap x = x ⋈ (Morita.toQuasiFunctor s).mark j := by
  rw [restrictionUnit, Morita.Zigzag.trans_cohomMap, Morita.RightAdjoint.insertUnitRight_h,
      Morita.BimoduleMap.toZigzag_h, restrictionCounit_generator]

lemma comparison_post (F : Morita.QuasiFunctor A B f) (s : Morita.DGFunctor B C) {g : I → K}
    (G : Morita.QuasiFunctor A C g)
    (z : Morita.DerivedMap F.bimodule (G.bimodule.resR s))
    (p : ∀ i, Morita.CohomologyIso C (s.obj (f i)) (g i)) (hp : ∀ i, z.cohomMap (F.mark i) =
        G.mark i ◁ (p i).val) :
    Comparison (F.markedMap ≫ strict s) G.markedMap (fun i => ofIso (p i)) := by
  have h := post F s (relabel G _ (fun i => (p i).symm)) z hp
  rw [h]
  exact (comparison_relabel G _ (fun i => (p i).symm)).symm.congr (by simp [ofIso_symm])

private lemma ground_action (P : Morita.Bimodule Morita.scalarAlgebra A) (i : I)
    (z : Morita.scalarAlgebra.semicategory.homComplex () ()) (t : (P.underlying.C i ()).V) :
    ((P.underlying.leftAct i () ()).e z) t = (show ℂ from z) • t := by
  let a : ℂ := z
  have e : z = a • Morita.scalarAlgebra.id () := (mul_one a).symm
  change _ = a • t
  rw [e, _root_.map_smul, LinearMap.smul_apply]
  exact congrArg (a • ·) (P.unital.b ..)

private def pointBimoduleMap {f : Unit → I} (F : Morita.QuasiFunctor Morita.scalarAlgebra A f) :
    Morita.BimoduleMap (A.unit (f ())).bimodule F.bimodule :=
  ⟨{
    f i _ := (F.represent ()).hom i
    right_natural _ _ _ _ _ := (F.represent ()).naturality ..
    left_natural := by
      intro i _ _ z t
      rw [ground_action, ground_action]
      exact map_smul ((F.represent ()).hom i).map _ _
  }⟩

lemma unit_marked {f : Unit → I} (F : Morita.QuasiFunctor Morita.scalarAlgebra A f) :
    strict (A.scalar (f ())) = F.markedMap := by
  change (A.unit (f ())).markedMap = F.markedMap
  rw [marked_eq]
  refine ⟨Morita.QuasiFunctor.pathOfMark _ _ (pointBimoduleMap F).toZigzag ?_⟩
  intro i
  rw [Morita.BimoduleMap.toZigzag_h]
  change mapH ((F.represent ()).hom _) (A.one (f ())) = F.mark ()
  rw [Morita.QuasiFunctor.represent_h, Morita.rightAction_one]

variable {X : MarkedDG}

def point (X : MarkedDG) (i : X.Obj) : Morita.scalarAlgebra.indexed ⟶ X :=
  strict (X.dg.scalar i)

lemma point_eq (a : Morita.scalarAlgebra.indexed ⟶ X) : X.point (a.obj ()) = a := by
  induction a using induction with | named _ F => exact unit_marked F

lemma point_ext {a b : Morita.scalarAlgebra.indexed ⟶ X} (e : a.obj () = b.obj ()) : a = b :=
  (point_eq a).symm.trans ((congrArg X.point e).trans (point_eq b))

lemma comparison_ground {a b : Morita.scalarAlgebra.indexed ⟶ X}
    {p : Morita.scalarAlgebra.indexed.Obj → ArrowUnit X.dg}
    (hp : RepresentsIso (a.obj ()) (b.obj ()) (p ())) : Comparison a b p := by
  have v := a.comparison_shift b.obj p (fun _ => hp)
  have eq : a.shift b.obj p (fun _ => hp) = b := point_ext rfl
  rwa [eq] at v

end MarkedDG

end

end OAI.CategoryTheory.DG

/-! Criterion at an enhanced operation, for contractibility of its truncated-mark component. -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Functor Category
open Function (Bijective Surjective Injective)
open OAI.Algebra.BigradedComplex BigradedDG

/-- Negative-Hom vanishing test via diagrams. In the intended stable setting, this lift property
is what we use of discreteness (up to homotopy) of the mapping space from x to y. -/
def LiftsCones {C : Type*} [Category* C] [Relative C] (x y : C) : Prop :=
  ∀ ⦃I : Type⦄ [SmallCategory I] (R : I ⥤ C),
  (∀ i, Nonempty (Ho.of (R.obj i) ≅ Ho.of y)) →
  ∀ p : ∀ i, DerivedHom x (R.obj i),
  (∀ ⦃i j⦄ (f : i ⟶ j), p i ≫ ho (R.map f) = p j) →
  ∃ z : DerivedHom ((const I).obj x) R, ∀ i, hoEval i z = p i

def DetectedOnCohomology {I J : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J}
    (P Q : Morita.Bimodule A B) :
    Prop :=
  ∀ ⦃u v : DerivedHom P Q⦄, (∀ i j (x : P.cohomology i j), u.fiberH x = v.fiberH x) → u = v

lemma LiftsCones.iso {C : Type*} [Category* C] [Relative C] {x y x' y' : C}
    (h : LiftsCones x y) (e : Ho.of x ≅ Ho.of x') (d : Ho.of y ≅ Ho.of y') :
    LiftsCones x' y' := by
  intro I _ R k p n
  obtain ⟨z, hz⟩ := h R (fun i => (k i).map (· ≪≫ d.symm)) (fun i => e.hom ≫ p i)
    (by intros; rw [assoc, n])
  refine ⟨hoConst I e.inv ≫ z, fun i => ?_⟩
  rw [HoAction.comp, hoEval_hoConst, hz, Iso.inv_hom_id_assoc]

variable {I J : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J}

lemma DetectedOnCohomology.iso {P Q P' Q' : Morita.Bimodule A B} (h : DetectedOnCohomology P Q)
    (e : Ho.of P ≅ Ho.of P') (d : Ho.of Q ≅ Ho.of Q') :
    DetectedOnCohomology P' Q' := by
  intro u v k
  rw [← cancel_mono d.inv, ← cancel_epi e.hom]
  refine h (fun i j x => ?_)
  rw [DerivedHom.fiberH_comp, DerivedHom.fiberH_comp, k, DerivedHom.fiberH_comp,
      DerivedHom.fiberH_comp]

namespace MarkedDG

/-- `CoherentEnd` criterion at operation a, all object labels taken as marks. Negative-End
rigidity + detection. -/
structure CoherentEnd {X Y : MarkedDG} (a : X ⟶ Y) : Prop where
  liftsCones : LiftsCones a.rep.bimodule a.rep.bimodule
  detectedOnCohomology : DetectedOnCohomology a.rep.bimodule a.rep.bimodule

lemma Comparison.models {X Y : MarkedDG} {a b : X ⟶ Y} {p} (h : Comparison a b p) :
    Nonempty (Ho.of a.rep.bimodule ≅ Ho.of b.rep.bimodule) :=
  let ⟨_, _, ⟨k⟩⟩ := h
  ⟨k.eqv.derivedIso⟩

lemma CoherentEnd.comparison {X Y : MarkedDG} {a b : X ⟶ Y} (ha : CoherentEnd a) {p}
    (h : Comparison a b p) :
    CoherentEnd b :=
  let ⟨e⟩ := h.models
  ⟨ha.liftsCones.iso e e, ha.detectedOnCohomology.iso e e⟩

lemma coherentEnd_marked {f} (F : Morita.QuasiFunctor A B f) :
    CoherentEnd F.markedMap ↔ LiftsCones F.bimodule F.bimodule ∧
      DetectedOnCohomology F.bimodule F.bimodule := by
  obtain ⟨k⟩ := marked_eq.mp (rep_marked F.markedMap)
  let e := k.eqv.derivedIso
  exact ⟨fun h => ⟨h.liftsCones.iso e e, h.detectedOnCohomology.iso e e⟩,
    fun h => ⟨h.1.iso e.symm e.symm, h.2.iso e.symm e.symm⟩⟩

end MarkedDG

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex BigradedDG
open _root_.CategoryTheory Category Functor
open Function (Bijective Surjective Injective)

open DG.ArrowMonoid DG.ArrowUnit

variable {I J K : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J}
  {C : Morita.IndexedCategory K}
variable {f g : I → J} {F : Morita.QuasiFunctor A B f} {G : Morita.QuasiFunctor A B g}

private def DG.MarkedDG.mate (r : Morita.RightAdjoint F) {Q : Morita.Bimodule B A}
    (z : Morita.DerivedMap A.diagonal (F.bimodule ⊚ Q)) : Morita.DerivedMap r.bimodule Q :=
  r.bimodule.rightUnit.symm.toDerivedMap.trans <|
    (z.prepend r.bimodule).trans <|
      r.applyCounitLeft Q

private lemma DG.MarkedDG.mate_generator (r : Morita.RightAdjoint F) {Q : Morita.Bimodule B A}
    (z : Morita.DerivedMap A.diagonal (F.bimodule ⊚ Q)) (i : I)
    {q : Q.cohomology (f i) i} (h : z.cohomMap (A.diagonalUnit i) = F.mark i ⋈ q) :
    (mate r z).cohomMap (r.generator i) = q := by
  rw [mate, Morita.Zigzag.trans_cohomMap, Morita.Zigzag.toDerivedMap_cohomMap,
      Morita.Bimodule.rightUnit_symm, Morita.Zigzag.trans_cohomMap,
    Morita.Zigzag.prepend_barPairing, h, Morita.RightAdjoint.applyCounitLeft_h]

private def DG.MarkedDG.reverseComparison (r : Morita.RightAdjoint F) (s : Morita.RightAdjoint G)
    (z : Morita.DerivedMap G.bimodule F.bimodule) :
    Morita.DerivedMap r.bimodule s.bimodule := mate r (s.unit.trans (z.append s.bimodule))

private lemma DG.MarkedDG.reverseComparison_generator (r : Morita.RightAdjoint F)
    (s : Morita.RightAdjoint G) (z : Morita.DerivedMap G.bimodule F.bimodule) (i : I)
    {x : B.cohomHom (g i) (f i)} (h : z.cohomMap (G.mark i) = F.mark i ◁ x) :
    (reverseComparison r s z).cohomMap (r.generator i) = x ▷ s.generator i := by
  apply mate_generator
  rw [Morita.Zigzag.trans_cohomMap, Morita.RightAdjoint.unit_point, Morita.Zigzag.append_barPairing,
      h, Morita.barPairing_balance]

section
variable {h : J → K} {H : Morita.QuasiFunctor B C h}

private def DG.MarkedDG.reverseComp (r : Morita.RightAdjoint F) (s : Morita.RightAdjoint H)
    (p : Morita.RightAdjoint (F.compose H)) : Morita.DerivedMap p.bimodule
      (s.bimodule ⊚ r.bimodule) :=
  mate p (r.unit.trans <|
    ((s.insertUnitLeft r.bimodule).prepend F.bimodule).trans <|
      (Morita.barAssociator F.bimodule H.bimodule _).toDerivedMap)

private lemma DG.MarkedDG.reverseComp_generator (r : Morita.RightAdjoint F)
    (s : Morita.RightAdjoint H)
    (p : Morita.RightAdjoint (F.compose H)) (i : I) :
    (reverseComp r s p).cohomMap (p.generator i) = s.generator (f i) ⋈ r.generator i := by
  apply mate_generator
  rw [Morita.Zigzag.trans_cohomMap, Morita.RightAdjoint.unit_point, Morita.Zigzag.trans_cohomMap,
      Morita.Zigzag.prepend_barPairing,
    Morita.RightAdjoint.insertUnitLeft_h, Morita.Zigzag.toDerivedMap_cohomMap]
  exact Morita.barAssociator_pair ..

end

/-- Opposite of a degree-zero isomorphism. -/
def BigradedDG.Morita.CohomologyIso.opp {i j} (v : Morita.CohomologyIso A i j) :
    Morita.CohomologyIso A.op j i where
  val := Morita.opposite A v.val
  degree := v.degree
  inv := Morita.opposite A v.inv
  inv_degree := v.inv_degree
  inverse_laws := by
    constructor
    · rw [Morita.opposite_mul v.inv_degree v.degree, zero_koszulSign, one_smul, v.inv_val]
      rfl
    · rw [Morita.opposite_mul v.degree v.inv_degree, zero_koszulSign, one_smul, v.val_inv]
      rfl

lemma DG.MarkedDG.comparison_of_derivedMap (e : Morita.DerivedMap F.bimodule G.bimodule)
    (v : ∀ i, Morita.CohomologyIso B (f i) (g i))
    (he : ∀ i, e.cohomMap (F.mark i) = G.mark i ◁ (v i).val) :
    Comparison F.markedMap G.markedMap (fun i => ofIso (v i)) := by
  let p i := (v i).symm
  have fg : F.markedMap = (relabel G f p).markedMap :=
    marked_eq.mpr ⟨Morita.QuasiFunctor.pathOfMark _ _ e he⟩
  rw [fg]
  apply (comparison_relabel G f p).symm.congr
  intro i
  change (ofIso (v i).symm)⁻¹ = ofIso (v i)
  rw [ofIso_symm, inv_inv]

private lemma DG.MarkedDG.transpose_comp_right {X Y Y' Z : Cochain} (u : Pairing X Y Z)
    (g : BigradedDG.Hom Y' Y) (y : Y') (x : X) :
    (u.arg₂ g).braided.e y x = u.braided.e (g y) x := by
  induction x using X.cx.toGrading.induction with
  | A => simp [*]
  | H _ _ hx =>
    induction y using Y'.cx.toGrading.induction with
    | A => simp [*]
    | H _ _ hy =>
      rw [Pairing.braided_apply _ hx hy, Pairing.braided_apply _ hx
          (Morita.chainMap_preserves_degree g hy)]
      rfl

private def DG.MarkedDG.strictOppMap (s : Morita.DGFunctor A B) :
    Morita.BimoduleMap (strictRight s).bimodule.transpose (Morita.toQuasiFunctor (A := A.op)
        (B := B.op) s.op).bimodule :=
  Morita.BimoduleMap.ofComponents (fun i j => (B.homComplex (s.obj i) j).id)
    (fun _ _ _ _ _ => transpose_comp_right (B.compPair ..) (s.map ..) _ _)
    (fun _ _ _ _ _ => rfl)

private lemma DG.MarkedDG.reverseComparison_opp (r : Morita.RightAdjoint F)
    (s : Morita.RightAdjoint G)
    (v : ∀ i, Morita.CohomologyIso B (g i) (f i))
    (e : Comparison G.markedMap F.markedMap (fun i => ofIso (v i))) :
    Comparison r.opposite.markedMap s.opposite.markedMap (fun i => ofIso (v i).opp) := by
  obtain ⟨w, wv, ⟨z⟩⟩ := comparison_marked.mp e
  obtain rfl : w = v := funext (fun i => ofIso_inj (wv i))
  apply comparison_of_derivedMap (reverseComparison r s z.eqv.toDerivedMap).op
  intro i
  dsimp only [Morita.RightAdjoint.opposite, Morita.CohomologyIso.opp]
  rw [Morita.Zigzag.op_cohomMap, Morita.Bimodule.transpose_rightAction_zero _ _ (s.generator_gr _),
      reverseComparison_generator _ _ _ _]
  rw [Morita.Zigzag.toDerivedMap_cohomMap, z.app]

private lemma DG.MarkedDG.reverse_eq (r : Morita.RightAdjoint F) (s : Morita.RightAdjoint G)
    (e : G.markedMap = F.markedMap) :
    r.opposite.markedMap = s.opposite.markedMap := by
  obtain rfl : g = f := congrArg (fun t => t.obj) e
  have v := reverseComparison_opp r s (fun i => .refl B (g i))
    ((comparison_one.mpr e).congr (fun i => (ofIso_refl _).symm))
  apply comparison_one.mp
  refine v.congr (fun i => ?_)
  exact ofIso_refl _

private lemma DG.MarkedDG.reverseComp_marked {h : J → K} {H : Morita.QuasiFunctor B C h}
    (r : Morita.RightAdjoint F) (s : Morita.RightAdjoint H) (p : Morita.RightAdjoint
        (F.compose H)) :
    p.opposite.markedMap = r.opposite.markedMap ≫ s.opposite.markedMap := by
  rw [← marked_comp]
  exact marked_eq.mpr ⟨Morita.QuasiFunctor.pathOfMark _ _
    ((reverseComp r s p).op.trans (s.bimodule.transposeCompDerivedIso r.bimodule).toDerivedMap)
    (fun i => by
      dsimp only [Morita.RightAdjoint.opposite, Morita.QuasiFunctor.compose]
      rw [Morita.Zigzag.trans_cohomMap, Morita.Zigzag.op_cohomMap, reverseComp_generator,
          Morita.Zigzag.toDerivedMap_cohomMap,
        Morita.Bimodule.transposeCompDerivedIso_barPairing _ _ (s.generator_gr _) (r.generator_gr _), zero_koszulSign, one_smul])⟩

private lemma DG.MarkedDG.strictOpp (s : Morita.DGFunctor A B) :
    (strictRight s).opposite.markedMap = strict (DG.DGCat.opp.map s) := by
  change _ = (Morita.toQuasiFunctor (A := A.op) (B := B.op) s.op).markedMap
  exact marked_eq.mpr ⟨Morita.QuasiFunctor.pathOfMark _ _ (DG.MarkedDG.strictOppMap s).toZigzag
    (fun i => by
      dsimp only [Morita.RightAdjoint.opposite]
      rw [strictRight_generator, Morita.BimoduleMap.toZigzag_h]
      change mapH (B.homComplex _ _).id (B.one (s.obj i)) = B.one (s.obj i)
      rw [mapH_id]
      rfl)⟩

attribute [local irreducible] Morita.QuasiFunctor.rightAdjointData Morita.RightAdjoint.opposite
variable {X Y Z : DG.MarkedDG}

private def DG.MarkedDG.oppMap (a : X ⟶ Y) :
    X.dg.op.indexed ⟶ Y.dg.op.indexed :=
  a.rep.rightAdjointData.opposite.markedMap

private lemma DG.MarkedDG.oppMap_marked (r : Morita.RightAdjoint F) :
    oppMap F.markedMap = r.opposite.markedMap :=
  reverse_eq _ _ (rep_marked _).symm

attribute [local irreducible] DG.MarkedDG.strictRight
private lemma DG.MarkedDG.oppMap_strict {X Y : DG.DGCat} (f : X ⟶ Y) :
    oppMap (strict f) = strict (DG.DGCat.opp.map f) := by
  exact (oppMap_marked (strictRight (DG.toFun f))).trans (strictOpp (DG.toFun f))

private lemma DG.MarkedDG.oppMap_comp (a : X ⟶ Y) (b : Y ⟶ Z) :
    oppMap (a ≫ b) = oppMap a ≫ oppMap b := by
  induction a using induction with | named _ F =>
  induction b using induction with | named _ G =>
  rw [← marked_comp, oppMap_marked (F.compose G).rightAdjointData, oppMap_marked F.rightAdjointData,
      oppMap_marked G.rightAdjointData]
  exact reverseComp_marked ..

def DG.MarkedDG.opp : DG.MarkedDG ⥤ DG.MarkedDG where
  obj X := X.dg.op.indexed
  map := oppMap
  map_id X := oppMap_strict (𝟙 X.dgCat)
  map_comp := oppMap_comp

lemma DG.MarkedDG.opp_marked (r : Morita.RightAdjoint F) :
    opp.map F.markedMap = r.opposite.markedMap :=
  oppMap_marked r

lemma DG.MarkedDG.opp_strict {X Y : DG.DGCat} (f : X ⟶ Y) :
    opp.map (strict f) = strict (DG.DGCat.opp.map f) :=
  oppMap_strict f

lemma DG.MarkedDG.opp_map_map (a : X ⟶ Y) {i j : X.Obj} (x : X.dg.cohomHom i j) :
    (opp.map a).map (Morita.opposite X.dg x) = Morita.opposite Y.dg (a.map x) := by
  unfold opp
  dsimp only [oppMap]
  rw [marked_map, Morita.RightAdjoint.opposite_h]
  rw [← DG.MarkedArrowClass.map_opClass a.rep]
  exact congrArg _ (congrArg (·.map x) a.cls.rep_opClass)

lemma DG.MarkedDG.comparison_opposite {a b : X ⟶ Y} (v : ∀ i, Morita.CohomologyIso Y.dg (a.obj i)
      (b.obj i))
    (e : Comparison a b (fun i => ofIso (v i))) :
    Comparison (opp.map b) (opp.map a) (fun i => ofIso (v i).opp) :=
  reverseComparison_opp b.rep.rightAdjointData a.rep.rightAdjointData v (comparison_marked.mpr e)

private lemma DG.MarkedDG.iff_qff : QuasiFullyFaithful F.markedMap ↔ F.FullyFaithful := Iff.rfl

lemma DG.MarkedDG.qff_opp (a : X ⟶ Y) : QuasiFullyFaithful (opp.map a) ↔ QuasiFullyFaithful a := by
  induction a using induction with | named _ F =>
  rw [opp_marked F.rightAdjointData, iff_qff, iff_qff]
  exact F.rightAdjointData.opposite_ff

lemma DG.MarkedDG.DKEquivalence.opp {a : X ⟶ Y} (h : DKEquivalence a) :
    DKEquivalence (DG.MarkedDG.opp.map a) where
  qff := (qff_opp a).mpr h.qff
  cover y := by
    obtain ⟨x, t, ht⟩ := h.cover y
    exact ⟨x, _, representsIso_ofIso ht.iso.opp.symm⟩

end

end OAI.CategoryTheory

/-! ## Roofs under a `MarkedDG` operation, compared at all marks -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Functor Category
open Function (Bijective Surjective Injective)
open OAI.Algebra.BigradedComplex BigradedDG

namespace MarkedDG

variable {X Y : MarkedDG}

/-- A strict roof for a, right leg a strict `DKEquivalence`-equivalence, with mark comparisons. -/
structure StrictRightRoof (a : X ⟶ Y) where
  apex : DG.DGCat
  sourceLeg : X.dgCat ⟶ apex
  targetLeg : Y.dgCat ⟶ apex
  dk : DKEquivalence (strict targetLeg)
  component : X.Obj → ArrowUnit apex.marked.dg
  comparison : Comparison (strict sourceLeg) (a ≫ strict targetLeg) component

namespace StrictRightRoof
variable {a : X ⟶ Y}

@[ext]
structure Hom (M N : StrictRightRoof a) where
  map : M.apex ⟶ N.apex
  source_comm : M.sourceLeg ≫ map = N.sourceLeg
  target_comm : M.targetLeg ≫ map = N.targetLeg
  component_comm : ∀ x, (strict map).arrowUnit (M.component x) = N.component x

instance : Category (StrictRightRoof a) where
  Hom := StrictRightRoof.Hom
  id M := ⟨𝟙 _, by simp, by simp, fun _ => by rw [strict_id, id_arrowUnit]⟩
  comp f g := ⟨f.map ≫ g.map, by rw [← assoc,f.source_comm,g.source_comm], by rw [← assoc,f.target_comm,g.target_comm],
    fun x => by rw [strict_comp,comp_arrowUnit,f.component_comm,g.component_comm]⟩
  id_comp f := Hom.ext (id_comp _)
  comp_id f := Hom.ext (comp_id _)
  assoc f g h := Hom.ext (assoc ..)

lemma hom_ext {M N : StrictRightRoof a} {f g : M ⟶ N} (h : f.map = g.map) : f = g := Hom.ext h

end StrictRightRoof
end MarkedDG

end

end OAI.CategoryTheory.DG
