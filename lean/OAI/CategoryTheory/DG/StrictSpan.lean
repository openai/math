import OAI.CategoryTheory.DGCat.PathObject
import OAI.Geometry.Skein.CohomologyEnhancement

/-!
A marked arrow admits a span of strict DG functors with a quasi-fully faithful left leg that fixes
the objects.
-/

/-!
## Strict span for a named arrow

For a named arrow from X to Y there is a strict span, with denominator identity-on-objects
and a quasi-equivalence, representing it exactly in `MarkedDG` (not up to change of names).
-/

namespace OAI.CategoryTheory.DG

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex BigradedDG
open _root_.CategoryTheory Category Functor
open Function (Bijective Surjective Injective)

namespace MarkedDG
open DGCat.PathObject ArrowMonoid ArrowUnit

variable {A B D : DG.DGCat}

lemma strict_qff_iff (u : A ⟶ D) :
    QuasiFullyFaithful (strict u) ↔ ∀ i j, (u.map i j).QuasiIso := by
  unfold QuasiFullyFaithful
  exact forall_congr' fun i => forall_congr' fun j => by
    rw [funext (strict_map u), quasi_iff_total]

namespace Span

section
variable (u : A ⟶ D)

def path (p : PathObj u) : ArrowMonoid D.marked.dg :=
  tag ((D.homComplex _ _).cl p.arrow p.closed.2 : D.marked.dg.cohomHom _ _)

private lemma liftEndpoint (p : PathObj u) :
    ∃ s : ArrowMonoid (mappingPath u).marked.dg, Represents (constant u p.src) p s ∧
      (strict (source u)).monoidMap s = 1 ∧
      (strict (target u)).monoidMap s = path u p := by
  let C := (constant u p.src).homComplex p
  have h : (A.unit p.src, p.arrow, 0) ∈ C.cx.cycles 0 := by
    apply (mem_cycles ..).mpr
    refine ⟨⟨A.unit_deg, A.unit_closed _⟩, p.closed, zero_mem _, ?_⟩
    change _ = (D.comp _ _ _).e p.arrow (u.map _ _ (A.unit _)) -
      (D.comp _ _ _).e p.arrow (D.unit _)
    rw [map_zero, u.map_unit, sub_self]
  let a : (mappingPath u).marked.dg.cohomHom (constant u p.src) p := C.cl _ h.2
  refine ⟨tag a, represents_tag _, ?_, ?_⟩
  · rw [Hom.monoidMap_tag, strict_map]
    exact tag_one (A := A.marked.dg) p.src
  · rw [Hom.monoidMap_tag, strict_map]
    rfl

lemma projectionComparison :
    ∃ t, Comparison (strict (source u) ≫ strict u) (strict (target u)) t ∧
      ∀ p, (t p : ArrowMonoid D.marked.dg) = path u p := by
  have q : QuasiFullyFaithful (strict (source u)) := (strict_qff_iff _).mpr (quasi_source u)
  have e : strict (inclusion u) ≫ strict (source u) = 𝟙 _ :=
    (strict_comp ..).symm.trans (congrArg strict (show inclusion u ≫ source u = 𝟙 _ from source_inclusion u))
  have e' : strict (inclusion u) ≫ strict (target u) = strict u :=
    (strict_comp ..).symm.trans (congrArg strict (show inclusion u ≫ target u = u from target_inclusion u))
  obtain ⟨s, w, h⟩ := q.comparison_lift (a := strict (source u) ≫ strict (inclusion u))
    (b := 𝟙 _) (comparison_one.mpr (by rw [assoc, e, id_comp, comp_id]))
  have k := w.post (strict (target u))
  rw [assoc, e', id_comp] at k
  refine ⟨_, k, fun p => ?_⟩
  obtain ⟨i, hi, h₁, h₂⟩ := liftEndpoint u p
  have hi' : i = ↑(s p) := q.monoidMap_inj hi (w.representsIso p).represents
    (h₁.trans (congrArg Units.val (h p)).symm)
  rw [hi'] at h₂
  exact h₂

end

section

private lemma bijective_precomp_iso {I : Type} {C : Morita.IndexedCategory I} {x y : I}
    (p : Morita.CohomologyIso C x y) (z : I) :
    Bijective (fun t : C.cohomHom y z => t ⋄ p.val) := by
  exact Function.bijective_iff_has_inverse.mpr
    ⟨fun t => t ⋄ p.inv,
      fun _ => by beta_reduce; rw [Morita.cohomComp_assoc,p.val_inv,Morita.cohomComp_id],
      fun _ => by beta_reduce; rw [Morita.cohomComp_assoc,p.inv_val,Morita.cohomComp_id]⟩

private lemma finish_quasi {x y : D.Obj} (p : Morita.CohomologyIso D.marked.dg x y)
    {k : D.homComplex x y} (h : ClosedZero D k)
    (e : (D.homComplex x y).cl k h.2 = p.val) (z : D.Obj) :
    (precomp z k h).QuasiIso := by
  rw [quasi_iff_total]
  have a (t : D.marked.dg.cohomHom y z) :
      mapH (precomp z k h) t = t ⋄ p.val := by
    obtain ⟨t, ht, rfl⟩ := (D.homComplex _ _).surj t
    rewrite [← e, Morita.IndexedCategory.mul, Pairing.H_cl]; rfl
  rewrite [funext a]
  exact bijective_precomp_iso p z

structure CospanData (A B D : DG.DGCat) where
  leftLeg : A ⟶ D
  rightLeg : B ⟶ D
  objectMap : A.Obj → B.Obj
  iso (i) : Morita.CohomologyIso D.marked.dg (leftLeg.obj i) (rightLeg.obj (objectMap i))

namespace CospanData
variable (s : CospanData A B D)

def node (i : A.Obj) : PathObj s.leftLeg :=
  let r := (s.iso i).degree.representative
  ⟨i, _, r.val, ⟨r.degree, r.closed⟩, finish_quasi (s.iso i) _ r.class_eq⟩

lemma node_path (i : A.Obj) :
    path s.leftLeg (s.node i) = tag (s.iso i).val :=
  congrArg tag (s.iso i).degree.representative.class_eq

end CospanData
end

variable {I : Type}

structure JointlyFaithfulSpan (I : Type) (A B : DG.DGCat) where
  leftObj : I → A.Obj
  rightObj : I → B.Obj
  homComplex : I → I → Cochain
  leftMap {i j} : BigradedDG.Hom (homComplex i j) (A.homComplex (leftObj i) (leftObj j))
  rightMap {i j} : BigradedDG.Hom (homComplex i j) (B.homComplex (rightObj i) (rightObj j))
  inj {i j} {x y : homComplex i j} : leftMap x = leftMap y → rightMap x = rightMap y → x = y
  gr {i j} {x : homComplex i j} {d} :
    leftMap x ∈ (A.homComplex _ _).G d → rightMap x ∈ (B.homComplex _ _).G d → x ∈ (homComplex i j).G d
  unit (i) : homComplex i i
  mul {i j k} : homComplex j k → homComplex i j → homComplex i k
  left_unit (i) : leftMap (unit i) = A.unit _
  right_unit (i) : rightMap (unit i) = B.unit _
  left_mul {i j k} (y : homComplex j k) (x : homComplex i j) : leftMap (mul y x) = (A.comp ..).e (leftMap y) (leftMap x)
  right_mul {i j k} (y : homComplex j k) (x : homComplex i j) : rightMap (mul y x) = (B.comp ..).e (rightMap y) (rightMap x)

namespace JointlyFaithfulSpan
variable (r : JointlyFaithfulSpan I A B)

def comp (i j k) : Pairing (r.homComplex j k) (r.homComplex i j) (r.homComplex i k) where
  e := by
    refine LinearMap.mk₂ ℂ r.mul ?_ ?_ ?_ ?_ <;>
      intros <;> apply r.inj <;> simp [left_mul, right_mul]
  deg _ _ _ _ hy hx := by
    apply r.gr
    · change r.leftMap (r.mul _ _) ∈ _
      rw [left_mul]
      exact (A.comp ..).deg (r.leftMap.preservesDegree hy) (r.leftMap.preservesDegree hx)
    · change r.rightMap (r.mul _ _) ∈ _
      rw [right_mul]
      exact (B.comp ..).deg (r.rightMap.preservesDegree hy) (r.rightMap.preservesDegree hx)
  diff d y hy x := by
    change (r.homComplex i k).d (r.mul y x) = r.mul _ _ + _ • r.mul _ _
    apply r.inj
    · rw [CochainMap.commute_d, CochainMap.map_add, CochainMap.map_smul, left_mul, left_mul,
          left_mul,
        CochainMap.commute_d, CochainMap.commute_d]
      exact (A.comp ..).diff (r.leftMap.preservesDegree hy) (r.leftMap x)
    · rw [CochainMap.commute_d, CochainMap.map_add, CochainMap.map_smul, right_mul, right_mul,
          right_mul,
        CochainMap.commute_d, CochainMap.commute_d]
      exact (B.comp ..).diff (r.rightMap.preservesDegree hy) (r.rightMap x)

def dg : DG.DGCat where
  Obj := I
  homComplex := r.homComplex
  comp := r.comp
  assoc' z y x := by
    change r.mul z (r.mul y x) = r.mul (r.mul z y) x
    apply r.inj
    · rw [left_mul, left_mul, left_mul, left_mul, A.assoc']
    · rw [right_mul, right_mul, right_mul, right_mul, B.assoc']
  units := {
    u := r.unit
    deg i := by
      dsimp only at *
      apply r.gr
      · rw [left_unit]; exact A.unit_deg
      · rw [right_unit]; exact B.unit_deg
    d i := by
      dsimp only at *
      apply r.inj
      · exact ((r.leftMap.commute_d _).trans ((congrArg (A.homComplex _ _).d (r.left_unit i)).trans
              (A.unit_closed _))).trans r.leftMap.map_zero.symm
      · exact ((r.rightMap.commute_d _).trans ((congrArg (B.homComplex _ _).d
                (r.right_unit i)).trans (B.unit_closed _))).trans r.rightMap.map_zero.symm
    before i _ x := by
      dsimp only at *
      change r.mul x (r.unit i) = _
      apply r.inj
      · rw [left_mul, left_unit, A.id_comp]
      · rw [right_mul, right_unit, B.id_comp]
    after _ i x := by
      dsimp only at *
      change r.mul (r.unit i) x = _
      apply r.inj
      · rw [left_mul, left_unit, A.comp_id]
      · rw [right_mul, right_unit, B.comp_id] }

def fst : r.dg ⟶ A where
  obj := r.leftObj
  map _ _ := r.leftMap
  map_comp y x := r.left_mul y x
  map_unit := r.left_unit

def snd : r.dg ⟶ B where
  obj := r.rightObj
  map _ _ := r.rightMap
  map_comp y x := r.right_mul y x
  map_unit := r.right_unit

end JointlyFaithfulSpan

namespace CospanData
variable (s : CospanData A B D)

abbrev homComplex (i j : A.Obj) : Cochain :=
  homotopyPullback ((s.node i).postcompMap (s.node j))
    ((precomp _ (s.node i).arrow (s.node i).closed).comp (s.rightLeg.map (s.objectMap i)
          (s.objectMap j)))

private def rebase {X Y Z W : Cochain} (f : BigradedDG.Hom X Z) (g : BigradedDG.Hom Y Z)
    (h : BigradedDG.Hom W Y) :
    BigradedDG.Hom (homotopyPullback f (g.comp h)) (homotopyPullback f g) where
  map := LinearMap.prodMap LinearMap.id (LinearMap.prodMap h.map LinearMap.id)
  preservesDegree := by
    intro i x hx
    obtain ⟨a, b, c⟩ := (homotopyPullback_grade ..).mp hx
    exact (homotopyPullback_grade ..).mpr ⟨a, h.preservesDegree b, c⟩
  comm _ := Prod.ext rfl (Prod.ext (h.comm _) rfl)

def p (i j : A.Obj) : BigradedDG.Hom (s.homComplex i j) ((s.node i).homComplex (s.node j)) :=
  rebase _ _ (s.rightLeg.map _ _)

def fork : JointlyFaithfulSpan A.Obj (mappingPath s.leftLeg) B where
  leftObj := s.node
  rightObj := s.objectMap
  homComplex := s.homComplex
  leftMap := s.p _ _
  rightMap := snd ..
  inj hp hq :=
    Prod.ext (Prod.mk.inj hp).1 (Prod.ext hq (Prod.mk.inj (Prod.mk.inj hp).2).2)
  gr hp hq := by
    obtain ⟨a, _, c⟩ := (homotopyPullback_grade ..).mp hp
    exact (homotopyPullback_grade ..).mpr ⟨a, hq, c⟩
  unit i := (A.unit i, B.unit (s.objectMap i), 0)
  mul y x :=
    let z := ((mappingPath s.leftLeg).comp _ _ _).e (s.p _ _ y) (s.p _ _ x)
    (z.1, (B.comp _ _ _).e y.2.1 x.2.1, z.2.2)
  left_unit i := Prod.ext rfl (Prod.ext (s.rightLeg.map_unit _) rfl)
  right_unit _ := rfl
  left_mul y x := Prod.ext rfl (Prod.ext (s.rightLeg.map_comp y.2.1 x.2.1) rfl)
  right_mul _ _ := rfl

abbrev left := s.fork.fst ≫ source s.leftLeg

lemma square :
    s.fork.fst ≫ target s.leftLeg = s.fork.snd ≫ s.rightLeg := rfl

lemma qff_left (hv : QuasiFullyFaithful (strict s.rightLeg)) :
    QuasiFullyFaithful (strict s.left) := by
  rw [strict_qff_iff] at hv ⊢
  intro i j
  exact quasi_fst _ _ (CochainMap.quasiIso_comp _ _ (hv _ _) ((s.node i).quasi_precomp _))

end CospanData

structure Leg (A B : DG.DGCat) (obj : A.Obj → B.Obj) where
  map (a b) : BigradedDG.Hom (A.homComplex a b) (B.homComplex (obj a) (obj b))
  comp' {a b c} (x : A.homComplex b c) (y : A.homComplex a b) :
    map a c ((A.comp ..).e x y) = (B.comp ..).e (map b c x) (map a b y)
  unit' (a) : map a a (A.unit a) = B.unit _

def leg (f : A ⟶ B) : Leg A B f.obj :=
  ⟨f.map, f.map_comp, f.map_unit⟩

def Leg.hom {o : A.Obj → B.Obj} (l : Leg A B o) : A ⟶ B :=
  ⟨o, l.map, l.comp', l.unit'⟩

end Span

variable {X Y : MarkedDG}

structure StrictLeftRoof (f : X ⟶ Y) where
  dg : Morita.IndexedCategory X.Obj
  leftLeg : Span.Leg dg.toCategory X.dgCat id
  rightLeg : Span.Leg dg.toCategory Y.dgCat f.obj
  qff' : QuasiFullyFaithful (strict leftLeg.hom)
  comm' : strict leftLeg.hom ≫ f = strict rightLeg.hom

namespace StrictLeftRoof
variable {f : X ⟶ Y} (c : StrictLeftRoof f)

def left : c.dg.toCategory ⟶ X.dgCat := c.leftLeg.hom

def right : c.dg.toCategory ⟶ Y.dgCat := c.rightLeg.hom

lemma qff : QuasiFullyFaithful (strict c.left) := c.qff'

lemma isIso : IsIso (strict c.left) := c.qff.isIso Function.bijective_id

lemma comm : strict c.left ≫ f = strict c.right := c.comm'

end StrictLeftRoof

namespace Span.CospanData

lemma realize (s : CospanData A B D) (f : A.marked ⟶ B.marked)
    (ho : ∀ i, f.obj i = s.objectMap i) (hv : QuasiFullyFaithful (strict s.rightLeg))
    (w : Comparison (strict s.leftLeg) (f ≫ strict s.rightLeg) (fun i => ofIso (s.iso i))) :
    strict s.left ≫ f = strict s.fork.snd := by
  apply hv.cancel ho
  obtain ⟨t, ht, et⟩ := projectionComparison s.leftLeg
  have wc := ht.pre (strict s.fork.fst)
  have ee : strict s.fork.fst ≫ strict (target s.leftLeg) =
      strict s.fork.snd ≫ strict s.rightLeg := by
    rw [← strict_comp, s.square, strict_comp]
  rw [ee, ← assoc, ← strict_comp] at wc
  rw [assoc]
  apply (w.pre (strict s.left)).eq
  apply wc.congr
  intro i
  apply Units.ext
  exact (et (s.node i)).trans (s.node_path i)

end Span.CospanData

lemma strictLeftRoof (f : X ⟶ Y) : Nonempty (StrictLeftRoof f) := by
  obtain ⟨D, u, v, p, hv, w⟩ := straighten f
  let s : Span.CospanData X.dgCat Y.dgCat D :=
    ⟨u, v, f.obj, fun i => (w.symm.representsIso i).iso⟩
  have ws : Comparison (strict u) (f ≫ strict v) (fun i => ofIso (s.iso i)) :=
    w.symm.congr (fun i => (w.symm.representsIso i).arrowUnit_iso.symm)
  exact ⟨⟨Morita.IndexedCategory.ofCategory s.fork.dg, Span.leg s.left, Span.leg s.fork.snd,
    s.qff_left hv.qff, s.realize f (fun _ => rfl) hv.qff ws⟩⟩

end MarkedDG

end

end OAI.CategoryTheory.DG

/-!
## Thin spans and cofibrancy

A variant of the span theorem, with surjectivity.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex BigradedDG
open _root_.CategoryTheory Category Functor
open Function (Bijective Surjective Injective)

namespace MarkedDG

variable {A B : DG.DGCat}

/-- Surjection on objects and surjective quasi-isomorphisms on complexes. -/
def SurjectiveQuasiIso (p : A ⟶ B) : Prop :=
  Surjective p.obj ∧
    ∀ i j, Surjective (p.map i j) ∧ (p.map i j).QuasiIso

lemma SurjectiveQuasiIso.section_exists {p : A ⟶ B} (h : SurjectiveQuasiIso p) :
    ∃ s, s ≫ strict p = 𝟙 _ := by
  have ff : QuasiFullyFaithful (strict p) := (strict_qff_iff _).mpr (fun i j => (h.2 i j).2)
  choose f hf using h.1
  obtain ⟨s, _, e⟩ := ff.lift_exists (𝟙 B.marked) f (fun i => (hf i).symm)
  exact ⟨s, e⟩

lemma surjectiveQuasiIso_strictLeftRoof {X Y : MarkedDG} (f : X ⟶ Y) :
    ∃ c : StrictLeftRoof f, SurjectiveQuasiIso c.left := by
  obtain ⟨D, u, v, p, hv, w⟩ := straighten f
  let s : Span.CospanData X.dgCat Y.dgCat D :=
    ⟨u, v, f.obj, fun i => (w.symm.representsIso i).iso⟩
  have ws : Comparison (strict u) (f ≫ strict v) (fun i => ArrowUnit.ofIso (s.iso i)) :=
    w.symm.congr (fun i => (w.symm.representsIso i).arrowUnit_iso.symm)
  have ff := s.qff_left hv.qff
  refine ⟨⟨Morita.IndexedCategory.ofCategory s.fork.dg, Span.leg s.left, Span.leg s.fork.snd, ff,
    s.realize f (fun _ => rfl) hv.qff ws⟩, Function.surjective_id, fun i j => ⟨?_, ?_⟩⟩
  · exact DGCat.PathObject.surjective_fst _ _
  · exact (strict_qff_iff _).mp ff i j

open Limits

variable [HasCofFactorization DG.DGCat] [HasInitial DG.DGCat]
  (tf : ∀ {X Y : DG.DGCat} (p : X ⟶ Y), trivialFib DG.DGCat p ↔ SurjectiveQuasiIso p)

include tf

lemma strict_of_free (h : Cofibrant A) (f : A.marked ⟶ B.marked) :
    ∃ g : A ⟶ B, strict g = f := by
  obtain ⟨c, hc⟩ := surjectiveQuasiIso_strictLeftRoof f
  have sq : CommSq (initial.to _) (initial.to A) c.left (𝟙 A) :=
    ⟨initial.hom_ext ..⟩
  have := h c.left ((tf _).mpr hc)
  exact ⟨sq.lift ≫ c.right, by
    rw [strict_comp, ← c.comm, ← assoc, ← strict_comp, sq.fac_right,
      strict_id, id_comp]⟩

lemma hasCofFactorization_locallySmall : LocallySmall.{0} MarkedDG where
  hom_small X Y := by
    obtain ⟨Z, i, p, _, hi, hp⟩ :=
      (cof DG.DGCat).factorizationData (trivialFib DG.DGCat) (initial.to X.dgCat)
    have hz : Cofibrant Z := by unfold Cofibrant; rwa [initial.hom_ext (initial.to Z) i]
    obtain ⟨s, e⟩ := SurjectiveQuasiIso.section_exists ((tf p).mp hp)
    apply small_of_surjective.{0} (f := fun g : Z ⟶ Y.dgCat => s ≫ strict g)
    intro a
    obtain ⟨g, h⟩ := strict_of_free (B := Y.dgCat) tf hz (strict p ≫ a)
    exact ⟨g, by beta_reduce; rw [h, ← assoc, e, id_comp]⟩

end MarkedDG

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex BigradedDG
open _root_.CategoryTheory Category Functor
open Function (Bijective Surjective Injective)

namespace MarkedDG

open MonoidalCategory BraidedCategory

variable {X Y Z : MarkedDG} {A B : DG.DGCat}

lemma natural_of_strict {C : Type*} [Category* C]
    (F G : MarkedDG ⥤ C) (t : ∀ X, F.obj X ⟶ G.obj X)
    (h : ∀ {A B : DG.DGCat} (u : A ⟶ B),
      F.map (strict u) ≫ t _ = t _ ≫ G.map (strict u))
    (f : X ⟶ Y) :
    F.map f ≫ t _ = t _ ≫ G.map f := by
  obtain ⟨c⟩ := strictLeftRoof f
  have := c.isIso
  rw [← cancel_epi (F.map (strict c.left)),
      ← assoc, ← map_comp, c.comm, h, ← assoc, h,
      assoc, ← map_comp, c.comm]

lemma PresentsObject.op (a : PresentsObject A X) :
    PresentsObject (DGCat.opp.obj A) (opp.obj X) := by
  cases a; rfl

lemma PresentsMorphism.op {u : A ⟶ B} {f : X ⟶ Y} (p : PresentsMorphism u f) :
    PresentsMorphism (DGCat.opp.map u) (opp.map f) := by
  cases p.src; cases p.tgt
  rw [← eq_of_heq p.eq, opp_strict]
  exact presentsMorphism _

private def double (X : MarkedDG) : X ≅ opp.obj (opp.obj X) :=
  Q.mapIso (DGCat.oppSquare.app X.dgCat)

private lemma PresentsObject.double_hom (a : PresentsObject A X) :
    PresentsMorphism (DGCat.oppSquare.hom.app A) (double X).hom := by
  cases a; exact presentsMorphism _

lemma presents_marked (A : DG.DGCat) : PresentsObject A A.marked := rfl

def oppSquare : 𝟭 MarkedDG ≅ opp ⋙ opp :=
  NatIso.ofComponents double
    (natural_of_strict (𝟭 MarkedDG) (opp ⋙ opp) (fun X => (double X).hom) (fun u =>
      PresentsMorphism.transfer ((presentsMorphism u).comp (presents_marked _).double_hom)
        ((presents_marked _).double_hom.comp (presentsMorphism u).op.op) (DGCat.oppSquare.hom.naturality u)))

lemma PresentsObject.sq (a : PresentsObject A X) :
    PresentsMorphism (DGCat.oppSquare.hom.app A) (oppSquare.hom.app X) :=
  a.double_hom

instance : opp.IsEquivalence :=
  inferInstanceAs ((CategoryTheory.Equivalence.mk opp opp oppSquare
        oppSquare.symm).functor.IsEquivalence)

private def opTensorIso (X Y : MarkedDG) : opp.obj X ⊗ opp.obj Y ≅ opp.obj (X ⊗ Y) :=
  Q.mapIso (Monoidal.μIso DGCat.opp X.dgCat Y.dgCat)

private def opUnitIso : 𝟙_ MarkedDG ≅ opp.obj (𝟙_ MarkedDG) :=
  Q.mapIso (Monoidal.εIso DGCat.opp)

private lemma PresentsObject.opTensorIso_hom (a : PresentsObject A X) (b : PresentsObject B Y) :
    PresentsMorphism (LaxMonoidal.μ DGCat.opp A B) (opTensorIso X Y).hom := by
  cases a; cases b; exact presentsMorphism _

private lemma opUnitIso_hom : PresentsMorphism (LaxMonoidal.ε DGCat.opp) opUnitIso.hom :=
  presentsMorphism _

lemma presents_unit : PresentsObject (𝟙_ DG.DGCat) (𝟙_ MarkedDG) := rfl

attribute [local irreducible] opp double oppSquare opTensorIso opUnitIso

private def oppCore : opp.CoreMonoidal where
  εIso := opUnitIso
  μIso := opTensorIso
  μIso_hom_natural_left f Z := by
    refine natural_of_strict (opp ⋙ tensorRight (opp.obj Z)) (tensorRight Z ⋙ opp)
      (fun X => (opTensorIso X Z).hom) ?_ f
    intro A B u
    have a := presents_marked A
    have b := presents_marked B
    have z := presentsObject Z
    have c := presentsMorphism u
    exact PresentsMorphism.transfer ((c.op.right z.op).comp (b.opTensorIso_hom z))
      ((a.opTensorIso_hom z).comp (c.right z).op)
      (LaxMonoidal.μ_natural_left ..)
  μIso_hom_natural_right Z f := by
    refine natural_of_strict (opp ⋙ tensorLeft (opp.obj Z)) (tensorLeft Z ⋙ opp)
      (fun X => (opTensorIso Z X).hom) ?_ f
    intro A B u
    have a := presents_marked A
    have b := presents_marked B
    have z := presentsObject Z
    have c := presentsMorphism u
    exact PresentsMorphism.transfer ((z.op.whisker c.op).comp (z.opTensorIso_hom b))
      ((z.opTensorIso_hom a).comp (z.whisker c).op)
      (LaxMonoidal.μ_natural_right ..)
  associativity X Y Z := by
    have a := presentsObject X
    have b := presentsObject Y
    have c := presentsObject Z
    exact PresentsMorphism.transfer
      (((a.opTensorIso_hom b).right c.op).comp (((a.tensor b).opTensorIso_hom c).comp (a.assoc b c).op))
      ((a.op.assoc b.op c.op).comp
        ((a.op.whisker (b.opTensorIso_hom c)).comp (a.opTensorIso_hom (b.tensor c))))
      (LaxMonoidal.associativity ..)

  left_unitality X := by
    have a := presentsObject X
    exact PresentsMorphism.transfer a.op.left
      ((opUnitIso_hom.right a.op).comp ((presents_unit.opTensorIso_hom a).comp a.left.op))
      (LaxMonoidal.left_unitality ..)
  right_unitality X := by
    have a := presentsObject X
    exact PresentsMorphism.transfer a.op.right
      ((a.op.whisker opUnitIso_hom).comp ((a.opTensorIso_hom presents_unit).comp a.right.op))
      (LaxMonoidal.right_unitality ..)

instance : opp.Monoidal := oppCore.toMonoidal

lemma PresentsObject.op_mu (a : PresentsObject A X) (b : PresentsObject B Y) :
    PresentsMorphism (LaxMonoidal.μ DGCat.opp A B) (LaxMonoidal.μ opp X Y) :=
  a.opTensorIso_hom b

lemma op_eps : PresentsMorphism (LaxMonoidal.ε DGCat.opp) (LaxMonoidal.ε opp) :=
  opUnitIso_hom

instance : opp.Braided where
  braided X Y := by
    have a := presentsObject X
    have b := presentsObject Y
    exact PresentsMorphism.transfer ((a.op_mu b).comp (a.swap b).op)
      ((a.op.swap b.op).comp (b.op_mu a)) (LaxBraided.braided ..)

instance : oppSquare.hom.IsMonoidal where
  unit := by
    have u := presents_unit
    exact PresentsMorphism.transfer (u.id.comp u.sq) (op_eps.comp op_eps.op)
      (NatTrans.IsMonoidal.unit (τ := DGCat.oppSquare.hom))
  tensor X Y := by
    have a := presentsObject X
    have b := presentsObject Y
    exact PresentsMorphism.transfer ((a.tensor b).id.comp (a.tensor b).sq)
      ((a.sq.tensor b.sq).comp ((a.op.op_mu b.op).comp (a.op_mu b).op))
      (NatTrans.IsMonoidal.tensor (τ := DGCat.oppSquare.hom) ..)

end MarkedDG

end

end OAI.CategoryTheory.DG

open scoped OAI.CategoryTheory.BigradedDG.Morita
namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open _root_.CategoryTheory Category

namespace CategoryTheory.DG.CohomologyCat

variable {X Y : CohomologyCat}

lemma op_mul {i j k : X.Obj} {x : X.dg.cohomHom j i} {y : X.dg.cohomHom k j} {p q}
    (hx : Morita.Homogeneous p x) (hy : Morita.Homogeneous q y) :
    X.dg.op.mul y x = koszulSign p q • (x ⋄ y) :=
  Morita.opposite_mul hx hy

private lemma mul_op (f : X ⟶ Y) {i j k} (x : X.dg.cohomHom j i) (y : X.dg.cohomHom k j) :
    f.map (X.dg.op.mul y x) = Y.dg.op.mul (f.map y) (f.map x) := by
  induction x using (X.dg.homComplex j i).coh.cx.toGrading.induction with
  | A => simp [*]
  | H _ _ hx =>
    induction y using (X.dg.homComplex k j).coh.cx.toGrading.induction with
    | A => simp [*]
    | H _ _ hy => rw [op_mul hx hy, map_smul, f.map_mul,
        op_mul (f.map.map_degree hx) (f.map.map_degree hy)]

/-- Opposite of a graded category. -/
def opp : CohomologyCat ⥤ CohomologyCat where
  obj X := X.dg.op.asBimoduleObject
  map f := ⟨f.obj, f.map, f.map_one, fun y x => mul_op f x y⟩
  map_id _ := rfl
  map_comp _ _ := rfl

lemma opp_map (f : X ⟶ Y) {i j} (x : X.dg.cohomHom i j) :
    (opp.map f).map (Morita.opposite X.dg x) = Morita.opposite Y.dg (f.map x) := rfl

end CategoryTheory.DG.CohomologyCat

namespace CategoryTheory.DG.MarkedDG

lemma cohomology_opp {X Y : MarkedDG} (f : X ⟶ Y) :
    (opp.map f).cohomology = CohomologyCat.opp.map f.cohomology :=
  CohomologyCat.ext (fun _ => rfl) (fun _ _ x => congrArg ArrowMonoid.tag (opp_map_map f x))

end CategoryTheory.DG.MarkedDG

namespace Geometry.Skein.DiskEnhancement.DGModel
open OAI.CategoryTheory.DG

variable {X Y : CohomologyCat} (A : DGModel X) (B : DGModel Y)

def op : DGModel (CohomologyCat.opp.obj X) where
  dg := A.dg.op
  link := CohomologyCat.opp.mapIso A.link
  label := A.label

end Geometry.Skein.DiskEnhancement.DGModel

end

end OAI
