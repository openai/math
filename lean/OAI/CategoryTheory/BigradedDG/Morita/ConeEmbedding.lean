import OAI.CategoryTheory.BigradedDG.Morita.BimoduleOperations
import OAI.CategoryTheory.DGCat.TriangularTwist

/-!
Every bigraded differential graded category embeds fully faithfully in a category admitting cones of
homogeneous maps.
-/

namespace OAI.CategoryTheory.BigradedDG.Morita.Saturation

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

variable {I : Type} {A : IndexedCategory I} {x y : I}

structure ConeTriangle (f : A.cohomHom x y) where
  cone : I
  inCone : A.cohomHom y cone
  connecting : A.cohomHom cone x
  inCone_comp : inCone ⋄ f = 0
  comp_connecting : f ⋄ connecting = 0
  ker {t} (a : A.cohomHom cone t) : a ⋄ inCone = 0 → ∃ b, a = b ⋄ connecting
  inverts {J : Type} {B : IndexedCategory J} (F : DGFunctor A B) :
    B.one (F.obj cone) = 0 → IsInvertible ((toQuasiFunctor F).mapCohomology f)

lemma inv_mul {z : I} {f : A.cohomHom x y} {g : A.cohomHom y z}
    (hf : IsInvertible f) (hg : IsInvertible g) : IsInvertible (g ⋄ f) := by
  obtain ⟨a, fa, af⟩ := hf
  obtain ⟨b, gb, bg⟩ := hg
  exact ⟨a ⋄ b, by rw [cohomComp_assoc,← cohomComp_assoc f,fa,id_cohomComp,gb],
    by rw [cohomComp_assoc,← cohomComp_assoc b,bg,id_cohomComp,af]⟩

def ConeTriangle.pre {a : I} {t : A.cohomHom a x} {w : A.cohomHom x a} {f : A.cohomHom x y}
    (c : ConeTriangle f) (h : AreInverses t w) : ConeTriangle (f ⋄ t) where
  cone := c.cone
  inCone := c.inCone
  connecting := w ⋄ c.connecting
  inCone_comp := by rw [← cohomComp_assoc,c.inCone_comp,map_zero,LinearMap.zero_apply]
  comp_connecting := by rw [cohomComp_assoc,← cohomComp_assoc t,h.1,id_cohomComp,c.comp_connecting]
  ker b k := by
    obtain ⟨d, rfl⟩ := c.ker b k
    exact ⟨d ⋄ t, by rw [cohomComp_assoc, ← cohomComp_assoc t, h.1, id_cohomComp]⟩
  inverts F hz := by
    rw [QuasiFunctor.mapCohomology_mul]
    exact inv_mul ⟨(toQuasiFunctor F).mapCohomology w,by rw [← QuasiFunctor.mapCohomology_mul,h.1,QuasiFunctor.mapCohomology_one],
      by rw [← QuasiFunctor.mapCohomology_mul,h.2,QuasiFunctor.mapCohomology_one]⟩ (c.inverts F hz)

open DGCat
namespace MappingCone
variable {R T : DGCategory} {i j k : R.Obj}

variable {f : R.homComplex i j} (p : TwistedComplex.ExtensionData R i j k f)

abbrev hU : (IndexedCategory.ofCategory R).cohomHom j k := (R.homComplex j k).cl p.inr p.d_inr

abbrev hV : (IndexedCategory.ofCategory R).cohomHom k i := (R.homComplex k i).cl p.fst p.d_fst

abbrev hF : (IndexedCategory.ofCategory R).cohomHom i j := (R.homComplex i j).cl f p.cocycle

lemma zero : hU p ⋄ hF p = 0 :=
  (Cochain.cl_eq0 ..).mpr ⟨_, p.d_inl⟩

lemma zero' : hF p ⋄ hV p = 0 := by
  unfold hF hV IndexedCategory.mul
  rw [Pairing.H_cl]
  exact (Cochain.cl_eq0 ..).mpr ⟨-p.snd, by rw [map_neg, p.d_snd, neg_neg]⟩

private lemma closed_last {a b c : R.Obj} (s : R.homComplex b c) {x : R.homComplex a b}
    (h : (R.homComplex _ _).d x = 0) :
    (R.homComplex a c).d ((R.comp a b c).e s x) = (R.comp a b c).e ((R.homComplex b c).d s) x := by
  rw [Pairing.deriv, h, map_zero, add_zero]

lemma ker {t : R.Obj} (a : (IndexedCategory.ofCategory R).cohomHom k t) (e : a ⋄ hU p = 0) :
    ∃ b, a = b ⋄ hV p := by
  obtain ⟨x, dx, rfl⟩ := (R.homComplex k t).surj a
  change (R.comp j k t).H.e _ ((R.homComplex _ _).cl _ _) = 0 at e
  rw [Pairing.H_cl] at e
  obtain ⟨y, dy⟩ := (Cochain.cl_eq0 ..).mp e
  let x' := x - (R.homComplex _ _).d ((R.comp k j t).e y p.snd)

  have dx' : (R.homComplex k t).d x' = 0 := by unfold x'; rw [map_sub,Cochain.dd,dx,sub_self]
  have killed : (R.comp j k t).e x' p.inr = 0 := by
    unfold x'
    rw [map_sub, LinearMap.sub_apply, ← closed_last _ p.d_inr, ← R.assoc', p.inr_snd,
        R.id_comp, dy, sub_self]
  let b := (R.comp i k t).e x' p.inl
  have split : x' = (R.comp k i t).e b p.fst := by
    calc
      _ = (R.comp k k t).e x' (R.unit k) := (R.id_comp _).symm
      _ = _ := by
        rw [← p.total, map_add, R.assoc', R.assoc', killed, map_zero, LinearMap.zero_apply,
            add_zero]
  have db : (R.homComplex i t).d b = 0 := by
    have d : (R.comp k i t).e ((R.homComplex i t).d b) p.fst = 0 := by
      rw [← closed_last _ p.d_fst, ← split, dx']
    rw [← R.id_comp ((R.homComplex i t).d b), ← p.inl_fst, R.assoc', d, map_zero,
        LinearMap.zero_apply]
  refine ⟨(R.homComplex i t).cl b db, ?_⟩
  change _ = (R.comp k i t).H.e _ ((R.homComplex k i).cl _ _)
  rw [Pairing.H_cl]
  exact (Cochain.cl_eq ..).mpr ⟨_, by rw [← split]; unfold x'; rw [sub_sub_cancel]⟩

lemma killed (h : (IndexedCategory.ofCategory R).one k = 0) : IsInvertible (hF p) := by
  obtain ⟨t, dt⟩ := (Cochain.cl_eq0 ..).mp h
  change (R.homComplex k k).d t = R.unit k at dt
  let x := (R.comp j k k).e t p.inr
  have dx : (R.homComplex _ _).d x = p.inr := by
    unfold x; rw [closed_last _ p.d_inr, dt, R.comp_id]
  let q := (R.comp j k i).e p.fst x
  have get {a} (y : R.homComplex a k) :
      (R.homComplex a i).d ((R.comp a k i).e p.fst y) =
      (R.comp a k i).e p.fst ((R.homComplex a k).d y) := by
    rw [Pairing.diff _ p.fst_degree, p.d_fst, sign_zero, one_smul, map_zero, LinearMap.zero_apply,
        zero_add]
  have dq : (R.homComplex j i).d q = 0 := by unfold q; rw [get,dx,p.inr_fst]
  refine ⟨(R.homComplex j i).cl q dq, ?_, ?_⟩
  · apply (Cochain.cl_eq ..).mpr
    refine ⟨-((R.comp j k j).e p.snd x), ?_⟩
    change (R.homComplex j j).d _ = (R.comp j i j).e f q - R.unit j
    rw [map_neg, Pairing.diff _ p.snd_degree, p.d_snd, sign_zero, one_smul, dx, p.inr_snd, map_neg,
        LinearMap.neg_apply, ← R.assoc']
    unfold q; abel

  · let y := (R.comp i j k).e x f - p.inl
    have dy : (R.homComplex i k).d y = 0 := by
      unfold y; rw [map_sub, closed_last _ p.cocycle, p.d_inl, dx, sub_self]
    apply (Cochain.cl_eq ..).mpr
    refine ⟨(R.comp i k i).e p.fst ((R.comp i k k).e t y), ?_⟩
    change (R.homComplex i i).d _ = (R.comp i j i).e q f - R.unit i
    rw [get, closed_last _ dy, dt, R.comp_id]
    unfold y q
    rw [map_sub, R.assoc', p.inl_fst]

def map (p : TwistedComplex.ExtensionData R i j k f) (F : DGCat.DGFunctor R T) :
    TwistedComplex.ExtensionData T (F.obj i) (F.obj j) (F.obj k) (F.map i j f) where
 degree := (F.map ..).preservesDegree p.degree
 cocycle := by rw [← CochainMap.commute_d,p.cocycle,CochainMap.map_zero]
 inl := F.map _ _ p.inl
 inr := F.map _ _ p.inr
 fst := F.map _ _ p.fst
 snd := F.map _ _ p.snd
 inl_degree := (F.map ..).preservesDegree p.inl_degree
 inr_degree := (F.map ..).preservesDegree p.inr_degree
 fst_degree := (F.map ..).preservesDegree p.fst_degree
 snd_degree := (F.map ..).preservesDegree p.snd_degree
 d_inl := by rw [← CochainMap.commute_d,p.d_inl,F.map_comp]
 d_inr := by rw [← CochainMap.commute_d,p.d_inr,CochainMap.map_zero]
 d_fst := by rw [← CochainMap.commute_d,p.d_fst,CochainMap.map_zero]
 d_snd := by rw [← CochainMap.commute_d,p.d_snd]; exact (CochainMap.map_neg (F.map ..) _).trans (congrArg Neg.neg (F.map_comp _ _))
 inl_fst := by rw [← F.map_comp,p.inl_fst,F.map_unit]
 inr_snd := by rw [← F.map_comp,p.inr_snd,F.map_unit]
 inr_fst := by rw [← F.map_comp,p.inr_fst]; exact CochainMap.map_zero _
 inl_snd := by rw [← F.map_comp,p.inl_snd]; exact CochainMap.map_zero _
 total := by rw [← F.map_comp,← F.map_comp,← CochainMap.map_add,p.total,F.map_unit]

def coneTriangle : ConeTriangle (hF p) where
  cone := k
  inCone := hU p
  connecting := hV p
  inCone_comp := zero p
  comp_connecting := zero' p
  ker := ker p
  inverts F hz := by
    rw [toQuasiFunctor_cohomology]
    exact killed (map p F) hz

end MappingCone

private def coneOfShift
    (small : ∀ {x y : I} {g : A.cohomHom x y}, Homogeneous step g → ConeTriangle g)
    {g : A.cohomHom x y} {d} (hg : Homogeneous d g)
    {b} {t : A.cohomHom x b} {w : A.cohomHom b x} (h : AreInverses t w)
    (hw : Homogeneous (-(d-step)) w) : ConeTriangle g := by
  have hw' := hg.mul hw
  rw [show d + -(d-step) = step by abel] at hw'
  have s := (small hw').pre h
  rwa [cohomComp_assoc, h.2, cohomComp_id] at s

private def coneOfRegrading {R : DGCategory}
    (small : ∀ {x y} {g : (IndexedCategory.ofCategory R).cohomHom x y}, Homogeneous step g →
        ConeTriangle g)
    {x y} {g : (IndexedCategory.ofCategory R).cohomHom x y} {d} (hg : Homogeneous d g)
    {b} (j : TwistedComplex.ShiftIso R x b (d-step)) : ConeTriangle g :=
  coneOfShift small hg
    (t := (R.homComplex _ _).cl _ j.hom_closed) (w := (R.homComplex _ _).cl _ j.inv_closed)
    ⟨Cochain.cl_congr _ j.inv_hom, Cochain.cl_congr _ j.hom_inv⟩
    ((R.homComplex _ _).cl_G _ j.inv_degree)

open Function

lemma bijH {X Y : Cochain} {f : Hom X Y} (h : Bijective f) : Bijective (mapH f) := by
  constructor
  · intro x y e
    obtain ⟨x, _, rfl⟩ := X.surj x
    obtain ⟨y, _, rfl⟩ := X.surj y
    rw [mapH_cl, mapH_cl] at e
    obtain ⟨z, dz⟩ := (Y.cl_eq ..).mp e
    obtain ⟨z, rfl⟩ := h.surjective z
    exact (X.cl_eq ..).mpr ⟨z, h.injective ((f.comm z).trans (dz.trans
      (f.map_sub ..).symm))⟩
  · intro y
    obtain ⟨y, dy, rfl⟩ := Y.surj y
    obtain ⟨x, rfl⟩ := h.surjective y
    exact ⟨X.cl x (h.injective ((f.comm x).trans (dy.trans f.map_zero.symm))), rfl⟩

structure ConeEmbedding (A : IndexedCategory I) where
  J : Type
  B : IndexedCategory J
  F : Morita.DGFunctor A B
  ff : (toQuasiFunctor F).FullyFaithful
  cone {x y d} {f : B.cohomHom x y} : Homogeneous d f → ConeTriangle f

private def coneEmbeddingOfFullyFaithful (T : DGCategory) (F : DGCat.DGFunctor A.toCategory T)
    (ff : TwistedComplex.FullyFaithful F)
    (op : ∀ {i j} {f : T.homComplex i j}, f ∈ (T.homComplex i j).G step → (T.homComplex i j).d f =
        0 →
      Σ k, TwistedComplex.ExtensionData T i j k f)
    (jump : ∀ i d, Σ j, TwistedComplex.ShiftIso T i j d) :
    ConeEmbedding A where
  J := T.Obj
  B := IndexedCategory.ofCategory T
  F := F
  ff i j := by
    rw [funext (toQuasiFunctor_cohomology _ i j)]
    exact bijH (f := F.map i j) (ff i j)
  cone {i j d f} h := coneOfRegrading (fun {x y g} hg => by
    have s : ConeTriangle (A := IndexedCategory.ofCategory T) (x := x) (y := y)
        ((T.homComplex x y).cl hg.representative.val hg.representative.closed) :=
      MappingCone.coneTriangle (op hg.representative.degree hg.representative.closed).2
    rwa [hg.representative.class_eq] at s) h (jump i _).2

def coneEmbedding (A : IndexedCategory I) : ConeEmbedding A :=
  coneEmbeddingOfFullyFaithful (TwistedComplex.hull A.toCategory)
    (TwistedComplex.hull.ι A.toCategory) TwistedComplex.fullyFaithful_inclusion
    (fun hf df => ⟨_, TwistedComplex.hull.extensionData hf df⟩)
    (fun i d => ⟨_, TwistedComplex.hull.shiftIso i d⟩)

end

end OAI.CategoryTheory.BigradedDG.Morita.Saturation
