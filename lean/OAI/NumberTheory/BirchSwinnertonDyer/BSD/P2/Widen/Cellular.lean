module
public import OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.mappingCone.Cone
public import Mathlib.Algebra.Homology.Functor
public import Mathlib.CategoryTheory.ComposableArrows.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.Algebra.Category.Grp.AB
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cut
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Algebra.Homology.CochainComplexOpposite
import Mathlib.Algebra.Homology.Factorizations.CM5a
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Adjunction.Evaluation
import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.ExactColimits
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.HomologyLimit.Homology

/-!
# Relative cellular complexes and derived Kan extension
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
open _root_.CategoryTheory CategoryTheory Limits Category Preadditive
open SharedCat

namespace Widen

open Functor HomologicalComplex
variable {T U : Type*} [Category* T] [Category* U]
variable {C : Type*} [Category* C] [Abelian C]

/-- Relatively projective term. The predicate P tracks the
subcategory whose diagram is being left-extended: it will be the
null twists. -/
def RelProj (P : T → Prop) (X : T ⥤ C) : Prop :=
  ∀ ⦃Y Z : T ⥤ C⦄ (g : Y ⟶ Z), (∀ t, P t → Epi (g.app t)) →
    ∀ f : X ⟶ Z, ∃ h, h ≫ g = f

/-- Bounded above and termwise projective relative to P. -/
structure Cellular (P : T → Prop) (X : ChDiagram T C) : Prop where
  bounded : ∃ n, ∀ i > n, IsZero (X ⋙ eval C (ComplexShape.up ℤ) i)
  term (i : ℤ) : RelProj P (X ⋙ eval C (ComplexShape.up ℤ) i)

variable {P : T → Prop}

namespace RelProj
variable {X : T ⥤ C}

omit [Abelian C] in
lemma of_retraction (h : RelProj P X) {Y : T ⥤ C} (p : X ⟶ Y) (i : Y ⟶ X)
    (e : i ≫ p = 𝟙 Y) : RelProj P Y := by
  intro _ _ g hg f
  obtain ⟨a,ha⟩ := h g hg (p ≫ f)
  exact ⟨i ≫ a, by rw [assoc,ha, ←assoc,e,id_comp]⟩

omit [Abelian C] in
lemma of_iso (h : RelProj P X) {Y : T ⥤ C} (e : X ≅ Y) : RelProj P Y :=
  h.of_retraction _ _ e.inv_hom_id

lemma add {Y Z : T ⥤ C} (h : RelProj P X) (k : RelProj P Y)
    (p : X ⟶ Z) (u : Z ⟶ X) (q : Y ⟶ Z) (v : Z ⟶ Y)
    (e : u ≫ p + v ≫ q = 𝟙 Z) : RelProj P Z := by
  intro _ _ g hg f
  obtain ⟨a,ha⟩ := h g hg (p ≫ f)
  obtain ⟨b,hb⟩ := k g hg (q ≫ f)
  exact ⟨u ≫ a + v ≫ b, by rw [add_comp,assoc,ha,assoc,hb,
    ←assoc,←assoc,←add_comp,e,id_comp]⟩

omit [Abelian C] in
lemma leftAdjoint (h : RelProj P X)
    {D : Type*} [Category* D]
    {L : (T ⥤ C) ⥤ (U ⥤ D)} {R : (U ⥤ D) ⥤ (T ⥤ C)} {Q : U → Prop}
    (adj : L ⊣ R) (good : ∀ {Y Z : U ⥤ D} (g : Y ⟶ Z), (∀ t, Q t → Epi (g.app t)) →
      (∀ t, P t → Epi ((R.map g).app t))) :
    RelProj Q (L.obj X) := by
  intro Y Z g hg f
  obtain ⟨a,ha⟩ := h (R.map g) (good g hg) (adj.homEquiv _ _ f)
  refine ⟨(adj.homEquiv _ _).symm a, (adj.homEquiv _ _).injective ?_⟩
  rwa [adj.homEquiv_naturality_right, Equiv.apply_symm_apply]

omit [Abelian C] in
lemma precomp (h : RelProj P X) (e : U ≌ T) {Q : U → Prop}
    (he : ∀ t, P t → Q (e.inverse.obj t)) :
    RelProj Q (e.functor ⋙ X) :=
  h.leftAdjoint e.symm.congrLeft.toAdjunction (fun _ hg t ht => hg _ (he t ht))

end RelProj

namespace Cellular

variable {X Y : ChDiagram T C}

lemma of_iso (h : Cellular P X) (e : X ≅ Y) : Cellular P Y where
  bounded := by
    obtain ⟨n,hn⟩ := h.bounded
    exact ⟨n,fun i hi => (hn i hi).of_iso (isoWhiskerRight e.symm _)⟩
  term i := (h.term i).of_iso (isoWhiskerRight e _)

lemma precomp (h : Cellular P X) (e : U ≌ T) {Q : U → Prop}
    (he : ∀ t, P t → Q (e.inverse.obj t)) :
    Cellular Q (e.functor ⋙ X) where
  bounded := by
    obtain ⟨n,hn⟩ := h.bounded
    exact ⟨n,fun i hi => (isZero_iff _).mpr
      (fun _ => (isZero_iff _).mp (hn i hi) _)⟩
  term i := (h.term i).precomp e he

open _root_.CochainComplex.mappingCone CochainComplex.mappingCone

attribute [local instance] Abelian.hasFiniteBiproducts

lemma cone (f : X ⟶ Y) (h : Cellular P X) (k : Cellular P Y) :
    Cellular P (diagram f) where
  bounded := by
    obtain ⟨m,hm⟩ := h.bounded
    obtain ⟨n,hn⟩ := k.bounded
    refine ⟨max m n, fun i hi => (isZero_iff _).mpr (fun t => ?_)⟩
    have x := (isZero_iff _).mp (hm (i+1) (by omega)) t
    have y := (isZero_iff _).mp (hn i (by omega)) t
    refine (IsZero.iff_id_eq_zero _).mpr ?_
    exact ext_toX (f.app t) i (x.eq_of_tgt _ _) (y.eq_of_tgt _ _)
  term i := by
    refine (h.term (i+1)).add (k.term i)
      ⟨(fun t => inlX (f.app t) i), fun _ _ a => (inlX_map _ _ _ _ (f.naturality a).symm _).symm⟩
      ⟨(fun t => fstX (f.app t) i), fun _ _ a => map_fstX _ _ _ _ (f.naturality a).symm _⟩
      (whiskerRight (diagramInr f) _)
      ⟨(fun t => sndX (f.app t) i), fun _ _ a => map_sndX _ _ _ _ (f.naturality a).symm _⟩
      (NatTrans.ext (funext ?_))
    intro t
    exact fstX_inlX_add ..

end Cellular

variable {X Y : ChDiagram T C}

/-- Diagram of complexes viewed as complex of diagrams. -/
def asComplex (X : ChDiagram T C) : CochainComplex (T ⥤ C) ℤ where
  X i := X ⋙ eval C _ i
  d i j := whiskerLeft X (dNatTrans C _ i j)
  shape _ _ e := NatTrans.ext (funext fun t => (X.obj t).shape _ _ e)
  d_comp_d' _ _ _ _ _ := NatTrans.ext (funext fun t => (X.obj t).d_comp_d ..)

def asComplexMap (f : X ⟶ Y) : asComplex X ⟶ asComplex Y where
  f _ := whiskerRight f _
  comm' i j _ := NatTrans.ext (funext fun t => (f.app t).comm i j)

abbrev evalHomology (X : ChDiagram T C) (t : T) (i) :
    (X.obj t).homology i ≅ ((asComplex X).homology i).obj t :=
  ((asComplex X).sc i).mapHomologyIso ((evaluation T C).obj t)

namespace Cellular

private lemma partial_homotopy (h : Cellular P X) (f : X ⟶ Y)
    (k : ∀ t, P t → (Y.obj t).Acyclic) (i) :
    ∃ (a : (asComplex X).X i ⟶ (asComplex Y).X (i-1))
      (b : (asComplex X).X (i+1) ⟶ (asComplex Y).X i),
      (asComplexMap f).f i = a ≫ (asComplex Y).d (i-1) i +
        (asComplex X).d i (i+1) ≫ b := by
  let A := asComplex X
  let B := asComplex Y
  let F : A ⟶ B := asComplexMap f
  obtain ⟨n,hn⟩ := h.bounded
  let p (j i l) := ∃ (a : A.X i ⟶ B.X j) (b : A.X l ⟶ B.X i),
    F.f i = a ≫ B.d j i + A.d i l ≫ b
  change p _ i _
  induction i using Int.inductionOn' (b := n+1) with
  | zero =>
    exact ⟨0,0,(hn (n+1) (by omega)).eq_of_src _ _⟩
  | succ i hi _ =>
    exact ⟨0,0,(hn _ (by omega)).eq_of_src _ _⟩
  | pred l _ ih =>
    rw [sub_add_cancel]
    let i := l-1
    obtain ⟨b,c,w⟩ := ih
    change p _ i _
    have dz : (F.f i - A.d i l ≫ b) ≫ B.d i l = 0 := by
      rw [sub_comp, F.comm,w,comp_add,←assoc,←assoc,d_comp_d,zero_comp,
        add_zero,sub_self]
    have epi (t) (ht : P t) : Epi ((B.toCycles (i-1) i).app t) := by
      refine ((ExactPair.of_isCokernel _ (B.homologyIsCokernel _ i ?_)).app t).epi_iff.mpr ?_
      · simp
      · exact (((k t ht i).isZero_homology.of_iso (evalHomology Y t i).symm)).eq_of_tgt _ _
    have pr : RelProj P (A.X i) := h.term i
    obtain ⟨a,e⟩ := pr _ epi (B.liftCycles _ l (by simp [i]) dz)
    refine ⟨a,b,?_⟩
    rw [←sub_eq_iff_eq_add, ←liftCycles_i (hk := dz) (hj := by simp [i]), ←e, assoc, toCycles_i]

/-- Relative orthogonality, on cohomology (all that's needed). -/
lemma kills (h : Cellular P X) (f : X ⟶ Y)
    (k : ∀ t, P t → (Y.obj t).Acyclic) (t) (i) :
    homologyMap (f.app t) i = 0 := by
  obtain ⟨a,b,w⟩ := h.partial_homotopy f k i
  let a' : (X.obj t).X i ⟶ (Y.obj t).X (i-1) := a.app t
  let b' : (X.obj t).X (i+1) ⟶ (Y.obj t).X i := b.app t
  have w' : (f.app t).f i = a' ≫ (Y.obj t).d (i-1) i + (X.obj t).d i (i+1) ≫ b' :=
    NatTrans.congr_app w t
  rw [← cancel_epi ((X.obj t).homologyπ i),
    homologyπ_naturality, comp_zero, ← cancel_mono ((Y.obj t).homologyι i),
    assoc, homology_π_ι, ← assoc, cyclesMap_i, w']
  simp [comp_add]

lemma acyclic (h : Cellular P X)
    (k : ∀ t, P t → (X.obj t).Acyclic) (t) : (X.obj t).Acyclic := by
  intro i
  rw [exactAt_iff_isZero_homology, IsZero.iff_id_eq_zero]
  simpa using h.kills (𝟙 X) k t i

end Cellular
end Widen

namespace Widen

open Functor HomologicalComplex
variable {T U : Type} [SmallCategory T] [SmallCategory U]
variable {C : Type*} [Category* C] [Abelian C]

open Opposite

section Resolution
private lemma opposite_quasiIso {K L : CochainComplex Cᵒᵖ ℤ} (f : K ⟶ L) [QuasiIso f] :
    QuasiIso (((CochainComplex.opEquivalence C).inverse.map f).unop) := by

  refine (quasiIso_iff _).mpr (fun i => ?_)
  rw [quasiIsoAt_iff' _ (i-1) _ (i+1) (by simp) (by simp)]
  have := (quasiIsoAt_iff' f (-(i+1)) (-i) (-(i-1))
    (by simp; omega) (by simp; omega)).mp inferInstance
  exact ShortComplex.quasiIso_unopMap
    ((shortComplexFunctor' _ _ (-(i+1)) (-i) (-(i-1))).map f)

lemma projective_resolution [EnoughProjectives C]
    (K : CochainComplex C ℤ) (n : ℤ) (hk : K.IsLE n) :
    ∃ (Q : CochainComplex C ℤ) (p : Q ⟶ K),
      QuasiIso p ∧ (∀ i, Projective (Q.X i)) ∧ Q.IsStrictlyLE n := by
  let X := K.truncLE n
  let e := CochainComplex.opEquivalence C
  have : (e.functor.obj (op X)).IsStrictlyGE (-n) :=
    (CochainComplex.isStrictlyGE_iff ..).mpr
      (fun i hi => (X.isZero_of_isStrictlyLE n (-i) (by omega)).op)
  obtain ⟨L,f,q,j,b⟩ :=
    CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective
      (e.functor.obj (op X)) (-n)
  have : QuasiIso (K.ιTruncLE n) := (K.quasiIso_ιTruncLE_iff n).mpr hk
  have : QuasiIso (e.inverse.map f).unop := opposite_quasiIso f
  let u : (e.inverse.obj (e.functor.obj (op X))).unop ≅ K.truncLE n :=
    (e.unitIso.app (op X)).unop
  refine ⟨_,(e.inverse.map f).unop ≫ u.hom ≫ K.ιTruncLE n,
    inferInstance,fun i => ?_, ?_⟩
  · exact inferInstanceAs (Projective ((L.X (-i)).unop))
  · exact (CochainComplex.isStrictlyLE_iff ..).mpr
      (fun i hi => (L.isZero_of_isStrictlyGE (-n) (-i) (by omega)).unop)

end Resolution

section
variable [HasColimitsOfSize.{0,0} C] [EnoughProjectives C]

variable (T C) in
lemma diagram_has_enough : EnoughProjectives (T ⥤ C) where
  presentation X := by
    let A (t) := (evaluationLeftAdjoint C t).obj (Projective.over (X.obj t))
    have ha (t) : Projective (A t) :=
      (evaluationAdjunctionRight C t).map_projective _ inferInstance
    have : Projective (∐ A) := by
      constructor
      intro Y Z f e _
      refine ⟨Sigma.desc (fun t => Projective.factorThru (Sigma.ι A t ≫ f) e),
        Sigma.hom_ext _ _ (fun t => ?_)⟩
      rw [_root_.CategoryTheory.Limits.Sigma.ι_comp_desc_assoc, Projective.factorThru_comp]
    let p (t) : A t ⟶ X :=
      ((evaluationAdjunctionRight C t).homEquiv _ _).symm (Projective.π _)
    have : Epi (Sigma.desc p) := by
      rw [NatTrans.epi_iff_epi_app]
      intro t
      have : Epi ((p t).app t) := by
        have e : (evaluationAdjunctionRight C t).homEquiv _ _ (p t) = Projective.π _ :=
          Equiv.apply_symm_apply _ _
        rw [Adjunction.homEquiv_unit] at e
        exact epi_of_epi_fac e
      exact epi_of_epi_fac (NatTrans.congr_app (_root_.CategoryTheory.Limits.Sigma.ι_comp_desc p t) t)
    exact ⟨⟨_,Sigma.desc p⟩⟩

lemma exists_cellular {P : U → Prop} (i : T ⥤ U) [i.Full] [i.Faithful]
    (inside : ∀ t, P (i.obj t))
    (X : ChDiagram T C) (n : ℤ) (b : ∀ t, (X.obj t).IsLE n) :
    ∃ L : ChDiagram U C, Cellular P L ∧ DQRel (i ⋙ L) X := by
  have := diagram_has_enough T C
  have hb : (asComplex X).IsLE n := (CochainComplex.isLE_iff ..).mpr (by
    intro m hm
    rw [exactAt_iff_isZero_homology,isZero_iff]
    exact fun t => (((CochainComplex.isLE_iff ..).mp (b t) m hm).isZero_homology.of_iso
      (evalHomology X t m).symm))
  obtain ⟨Q,p,qp,PQ,bQ⟩ := projective_resolution _ _ hb
  have : (i.lan (H := C)).IsLeftAdjoint := (i.lanAdjunction C).isLeftAdjoint
  let L := (i.lan.mapHomologicalComplex _).obj Q
  refine ⟨L.asFunctor, ⟨⟨n,fun m hm => ?_⟩,fun m => ?_⟩, ?_⟩
  · exact i.lan.map_isZero (Q.isZero_of_isStrictlyLE n m hm)
  · have h : RelProj (fun _ => True) (Q.X m) := by
      intro _ _ g hg f
      have := (NatTrans.epi_iff_epi_app g).mpr (fun _ => hg _ trivial)
      exact Projective.factors f g
    exact h.leftAdjoint (i.lanAdjunction C) (fun _ hg t _ => hg _ (inside t))
  · let s (j) := asIso (i.lanUnit.app (Q.X j))
    let e : Q ≅ asComplex (i ⋙ L.asFunctor) :=
      Hom.isoOfComponents s
        (fun j k _ => (i.lanUnit.naturality (Q.d j k)).symm)
    exact (DQRel.iso (complexOfFunctorsToFunctorToComplex.mapIso e.symm)).trans
      (.step (complexOfFunctorsToFunctorToComplex.map p) ((quasiIso_iff_evaluation p).mp qp))

end

/-! Relative cellularity for complexes of arrows.
-/

open ZeroObject

variable (C) in
abbrev PairCat := Fin 2 ⥤ C

namespace PairCat

abbrev atPt (n : Fin 2) : PairCat C ⥤ C := (evaluation _ _).obj n

abbrev step : atPt (C:=C) 0 ⟶ atPt 1 :=
  (evaluation _ _).map (homOfLE (show (0 : Fin 2) ≤ 1 from by decide))

variable {P : T → Prop}

section
open ComposableArrows

variable {X : T ⥤ PairCat C}

private abbrev pair {Y Z : T ⥤ C} (f : Y ⟶ Z) : T ⥤ PairCat C :=
  (mk₁ f).flip

private def sq {X' : T ⥤ PairCat C} (a : X ⋙ atPt 0 ⟶ X' ⋙ atPt 0)
    (b : X ⋙ atPt 1 ⟶ X' ⋙ atPt 1)
    (e : whiskerLeft X step ≫ b = a ≫ whiskerLeft X' step) : X ⟶ X' :=
  show X.flip.flip ⟶ X'.flip.flip from flipping.inverse.map (homMk₁ (F := X.flip) (G := X'.flip) a b e)

lemma evalLast (h : RelProj P X) : RelProj P (X ⋙ atPt 1) := by
  intro Y Z g hg f
  let u : pair (𝟙 Y) ⟶ pair (𝟙 Z) :=
    sq g g ((id_comp g).trans (comp_id g).symm)
  let v : X ⟶ pair (𝟙 Z) :=
    sq (whiskerLeft X step ≫ f) f (comp_id (whiskerLeft X step ≫ f)).symm
  have epi (t) (ht : P t) : Epi (u.app t) := by
    rw [NatTrans.epi_iff_epi_app]
    intro i
    fin_cases i <;> exact hg _ ht
  obtain ⟨a,ha⟩ := h u epi v
  exact ⟨whiskerRight a (atPt 1),
    NatTrans.ext (funext fun t => NatTrans.congr_app (NatTrans.congr_app ha t) 1)⟩

lemma split (h : RelProj P X) : IsSplitMono (whiskerLeft X step) := by
  let Y := X ⋙ atPt 0
  let u : pair (𝟙 Y) ⟶ pair (0 : Y ⟶ 0) :=
    sq (𝟙 Y) 0 ((isZero_zero (T ⥤ C)).eq_of_tgt _ _)
  let v : X ⟶ pair (0 : Y ⟶ 0) :=
    sq (𝟙 Y) 0 ((isZero_zero (T ⥤ C)).eq_of_tgt _ _)
  have epi (t) (_ : P t) : Epi (u.app t) := by
    rw [NatTrans.epi_iff_epi_app]
    intro i
    fin_cases i
    · exact inferInstanceAs (Epi (𝟙 (Y.obj t)))
    · exact ((evaluation _ _).obj t |>.map_isZero (isZero_zero _)).epi _
  obtain ⟨a,ha⟩ := h u epi v
  refine ⟨⟨⟨whiskerRight a (atPt 1),NatTrans.ext (funext fun t => ?_)⟩⟩⟩
  exact ((a.app t).naturality _).trans (NatTrans.congr_app (NatTrans.congr_app ha t) 0)

end

abbrev endPt (A : ChDiagram T (PairCat C)) (n : Fin 2) : ChDiagram T C :=
  A ⋙ (atPt n).mapHomologicalComplex _

abbrev arrow (A : ChDiagram T (PairCat C)) : endPt A 0 ⟶ endPt A 1 :=
  whiskerLeft A (step.mapHomologicalComplex _)

variable {A : ChDiagram T (PairCat C)} (h : Cellular P A)
include h

lemma endPt_cellular (n : Fin 2) : Cellular P (endPt A n) where
  bounded := by
    obtain ⟨b,hb⟩ := h.bounded
    exact ⟨b,fun i hi => (isZero_iff _).mpr fun t =>
      (atPt n).map_isZero ((isZero_iff _).mp (hb i hi) t)⟩
  term i := by
    have k := evalLast (h.term i)
    fin_cases n
    · have := split (h.term i)
      exact k.of_retraction _ _ (IsSplitMono.id (whiskerLeft (A ⋙ eval _ _ i) step))
    · exact k

lemma mono : Mono (arrow A) := by
  rw [NatTrans.mono_iff_mono_app]
  intro t
  refine mono_of_mono_f _ (fun i => ?_)
  have := split (h.term i)
  exact (NatTrans.mono_iff_mono_app (whiskerLeft (A ⋙ eval _ _ i) step)).mp inferInstance t

omit h in
private lemma proj_right {X Y Z : T ⥤ C} {f : X ⟶ Y} {g : Y ⟶ Z} (e : IsSES f g)
    (splitf : IsSplitMono f) (hy : RelProj P Y) : RelProj P Z := by
  have := e.epi
  refine hy.of_retraction g (e.desc (𝟙 Y - retraction f ≫ f) (by simp)) ?_
  rw [← cancel_epi g,e.g_desc_assoc,sub_comp,id_comp,assoc,e.zero,comp_zero,
    sub_zero,comp_id]

lemma right_cellular {Z : ChDiagram T C} {g : endPt A 1 ⟶ Z} (e : IsSES (arrow A) g) :
    Cellular P Z := by
  have k (i : ℤ) : IsSES (whiskerRight (arrow A) (eval _ _ i)) (whiskerRight g (eval _ _ i)) :=
    IsSES.of_app (fun t => (e.app t).map (eval _ _ i))
  have hy := endPt_cellular h 1
  refine ⟨?_,fun i => proj_right (k i) (split (h.term i)) (hy.term i)⟩
  obtain ⟨b,hb⟩ := hy.bounded
  refine ⟨b,fun i hi => ?_⟩
  have := (k i).epi
  exact IsZero.of_epi (whiskerRight g _) (hb i hi)

end PairCat
end Widen

namespace Widen.Cellular

open HomologicalComplex Filter
universe u

variable {J : Type} [SmallCategory J] [IsFiltered J]
variable {T : Type*} [Category* T] {P : T → Prop}
variable {X : ChDiagram T AddCommGrpCat.{u}}

private abbrev H (t : T) (i : ℤ) : ChDiagram T AddCommGrpCat.{u} ⥤ AddCommGrpCat.{u} :=
  (evaluation _ _).obj t ⋙ homologyFunctor _ _ i

variable {Y : J ⥤ ChDiagram T AddCommGrpCat.{u}}

/-- Let Y be a filtered system. If each class in the system becomes
zero after some increase, on the indexing subcategory, the same
holds at all twists for classes coming from our complex. -/
lemma efface (h : Cellular P X) {j : J} (f : X ⟶ Y.obj j)
    (k : ∀ t, P t → ∀ (i : ℤ) (a : J) (y : ((Y.obj a).obj t).homology i),
      ∃ (b : J) (e : a ⟶ b), homologyMap ((Y.map e).app t) i y = 0)
    (t : T) (i : ℤ) (x : (X.obj t).homology i) :
    ∃ (b : J) (e : j ⟶ b), homologyMap ((Y.map e).app t) i (homologyMap (f.app t) i x) = 0 := by
  have := AB5OfSize_shrink.{0,0,u,u} AddCommGrpCat.{u}
  have := preservesFilteredColimitsOfSize_shrink.{0,u,0,u}
    (CategoryTheory.forget AddCommGrpCat.{u})
  let cone (t : T) (i : ℤ) :=
    isColimitOfPreserves (H t i) (colimit.isColimit Y)
  have ac (t : T) (ht : P t) : ((colimit Y).obj t).Acyclic := by
    intro i
    rw [exactAt_iff_isZero_homology, IsZero.iff_id_eq_zero]
    refine (cone t i).hom_ext (fun a => ?_)
    erw [comp_id,comp_zero]
    refine ConcreteCategory.hom_ext _ _ (fun y => ?_)
    obtain ⟨b,e,he⟩ := k t ht i a y
    erw [← Cocone.w _ e, ConcreteCategory.comp_apply]
    change ((Y ⋙ H t i).map e) y = 0 at he
    rw [he, map_zero]; rfl
  have z := h.kills (f ≫ colimit.ι Y j) ac t i
  obtain ⟨b,e,e',w⟩ := Concrete.isColimit_exists_of_rep_eq _ (cone t i)
    (i := j) (j := j) (homologyMap (f.app t) i x) 0 (by
      rw [map_zero]
      rw [NatTrans.comp_app, homologyMap_comp] at z
      exact ConcreteCategory.congr_hom z x)
  rw [map_zero] at w
  exact ⟨b,e,w⟩

/-- A sequence form of finite support: if every twist in P sees an
acyclic complex eventually (even degree by degree), each class at
any twist has zero image eventually. -/
lemma germ (h : Cellular P X) {F : ℕ → ChDiagram T AddCommGrpCat.{u}}
    (f : ∀ n, X ⟶ F n)
    (k : ∀ t, P t → ∀ i, ∀ᶠ n in atTop, ((F n).obj t).ExactAt i)
    (t : T) (i : ℤ) (x : (X.obj t).homology i) :
    ∀ᶠ n in atTop, homologyMap ((f n).app t) i x = 0 := by
  let Z (m : ℕ) (n : Set.Ici m) := F n
  let Y : ℕ ⥤ ChDiagram T AddCommGrpCat.{u} :=
    { obj := fun m => ∏ᶜ Z m
      map := fun {m l} e => Pi.lift (f := Z l) (fun n => Pi.π (Z m) ⟨n.val, le_trans e.le n.property⟩)
      map_id := by intro; exact Pi.hom_ext _ _ (by simp [Pi.lift_π])
      map_comp := by intros; exact Pi.hom_ext _ _ (by simp) }
  have empty (t) (ht : P t) (i) (a : ℕ) :
      ∃ b ≥ a, IsZero ((H t i).obj (Y.obj b)) := by
    obtain ⟨m,hm⟩ := eventually_atTop.mp (k t ht i)
    let b := max a m
    refine ⟨b,le_max_left .., ?_⟩
    have : PreservesLimitsOfShape (Discrete (Set.Ici b))
        (homologyFunctor AddCommGrpCat.{u} (ComplexShape.up ℤ) i) :=
      HomologyLimit.preserves_of_exact i
    refine (IsZero.iff_id_eq_zero _).mpr
      ((isLimitOfPreserves (H t i) (productIsProduct (Z b))).hom_ext (fun n =>
        (hm _ (le_trans (le_max_right a m) n.as.property)).isZero_homology.eq_of_tgt _ _))
  let g : X ⟶ Y.obj 0 := Pi.lift (f := Z 0) (fun n => f n)
  obtain ⟨m,e,w⟩ := h.efface g (fun t ht i a y => by
    obtain ⟨b,e,z⟩ := empty t ht i a
    refine ⟨b,homOfLE e,?_⟩
    change ((H t i).map (Y.map (homOfLE e))) y = _
    rw [z.eq_of_tgt ((H t i).map (Y.map (homOfLE e))) 0]
    rfl) t i x
  filter_upwards [eventually_ge_atTop m] with n hn
  have fac : g ≫ Y.map e ≫ Pi.π (Z m) ⟨n,hn⟩ = f n := by simp [g,Y]
  rw [← fac, NatTrans.comp_app, NatTrans.comp_app, homologyMap_comp, homologyMap_comp,
    ConcreteCategory.comp_apply,ConcreteCategory.comp_apply,w,map_zero]

end Widen.Cellular

namespace Widen

open HomologicalComplex
variable {T : Type} [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]

abbrev incArrow (d : T) (u : Cut T) : d ⟶ d + u.val :=
  homOfLE (le_add_of_nonneg_right u.2)

universe u

def Torsion (X : ChDiagram T AddCommGrpCat.{u}) (W : Cut T → Prop) (d : T) : Prop :=
  ∀ (i : ℤ) (x : (X.obj d).homology i), ∃ p, W p ∧ homologyMap (X.map (incArrow d p)) i x = 0

variable {P : T → Prop} {X : ChDiagram T AddCommGrpCat.{u}} {W : Cut T → Prop}

lemma Cellular.torsion (h : Cellular P X)
    (zero : W 0) (add : ∀ p q, W p → W q → W (p+q))
    (ok : ∀ t p, P t → W p → P (t + p.val))
    (k : ∀ t, P t → Torsion X W t) (d) : Torsion X W d := by
  let J := Subtype W
  let b : J := ⟨0,zero⟩
  have : Nonempty J := ⟨b⟩
  have : IsDirectedOrder J := by
    exact ⟨fun p q => ⟨⟨_,add _ _ p.2 q.2⟩,
      le_add_of_nonneg_right q.1.2, le_add_of_nonneg_left p.1.2⟩⟩
  let steps : J ⥤ (T ⥤ T) :=
    { obj := fun p =>
        Monotone.functor (f := fun t => t + p.1.1) (fun _ _ h => add_le_add_left h _)
      map := fun e => { app := fun t => homOfLE (add_le_add_right (show _ ≤ (_ : T) from e.le) t) } }
  let Y := steps ⋙ (Functor.whiskeringRight _ _ _).obj X
  let f : X ⟶ Y.obj b :=
    { app := fun t => X.map (incArrow t b.val)
      naturality := fun {a z} g => by
        exact (X.map_comp g (incArrow z b.val)).symm.trans
          ((congrArg X.map (Subsingleton.elim (g ≫ incArrow z b.val)
            (incArrow a b.val ≫ (steps.obj b).map g))).trans (X.map_comp _ _)) }
  intro i x
  obtain ⟨p,e,hx⟩ := h.efface f (by
    intro t ht i p y
    obtain ⟨q,wq,hy⟩ := k _ (ok t _ ht p.2) i y
    refine ⟨⟨_, add _ _ p.2 wq⟩, homOfLE (le_add_of_nonneg_right q.property), ?_⟩
    let r : t + p.1.1 + q.val ⟶ t + (p.1.1 + q.val) := eqToHom (add_assoc ..)
    change homologyMap (X.map (incArrow _ q ≫ r)) i y = 0
    rw [X.map_comp, homologyMap_comp, ConcreteCategory.comp_apply,hy,map_zero]) d i x
  exact ⟨p.1,p.2, by
      rw [← ConcreteCategory.comp_apply,← homologyMap_comp] at hx
      change homologyMap (X.map _ ≫ X.map _) i x = 0 at hx
      rw [← X.map_comp] at hx
      exact hx⟩

end Widen
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
