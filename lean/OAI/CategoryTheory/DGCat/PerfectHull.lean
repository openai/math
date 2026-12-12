import OAI.CategoryTheory.Bigraded.IdempotentSplitting
import OAI.CategoryTheory.DGCat.CountableSum
import OAI.CategoryTheory.DGCat.GradedTriangles

/-!
The perfect hull is generated in the countable sum category by shifts, extensions and retracts.
-/

namespace OAI.CategoryTheory.DGCat.TwistedComplex.hull

open OAI.Algebra.BigradedComplex
open Function Bigraded BigradedDG DGCat
open scoped BigOperators
noncomputable section

open GradedTriangles
variable {R : DGCategory} {X Y Z X' : R.Obj}
namespace Cone

open GradedTriangles

def shiftSource (f : R.homComplex X Y) (s : ShiftIso R X X' (-step)) : R.homComplex X' Y :=
  chainComp f s.inv

private lemma shiftSource_degree (s : ShiftIso R X X' (-step)) {f : R.homComplex X Y}
    (h : f ∈ (R.homComplex X Y).G 0) :
 shiftSource f s ∈ (R.homComplex X' Y).G step := by
  have l := (R.comp X' X Y).deg h s.inv_degree
  simpa [shiftSource] using l

private lemma shiftSource_closed (s : ShiftIso R X X' (-step)) {f : R.homComplex X Y}
    (i : f ∈ (R.homComplex X Y).G 0)
  (d : (R.homComplex X Y).d f = 0) : (R.homComplex X' Y).d (shiftSource f s) = 0 := by
  unfold shiftSource chainComp; rw [(R.comp ..).diff i, d, s.inv_closed, map_zero, LinearMap.zero_apply, map_zero, smul_zero, add_zero]

set_option maxHeartbeats 800000 in
def coneData {f : R.homComplex X Y}
   (i : f ∈ (R.homComplex X Y).G 0) (d : (R.homComplex X Y).d f = 0) (J : ShiftIso R X X' (-step))
   (ν : ExtensionData R X' Y Z (shiftSource f J)) :
   GradedTriangles.ConeData f ν.inr (chainComp J.inv ν.fst) where
 first_degree := i
 second_degree := ν.inr_degree
 third_degree := by
   have Ix := (R.comp Z X' X).deg J.inv_degree ν.fst_degree
   simpa using Ix
 first_closed := d
 second_closed := ν.d_inr
 third_closed := by
   unfold chainComp; rw [(R.comp ..).diff J.inv_degree, J.inv_closed, ν.d_fst, map_zero, map_zero, LinearMap.zero_apply, smul_zero, add_zero]
 inl := chainComp ν.inl J.hom
 snd := ν.snd
 inl_degree := by
   have v := (R.comp X X' Z).deg ν.inl_degree J.hom_degree; simpa using v
 snd_degree := ν.snd_degree
 d_snd := by
   rw [ν.d_snd]; unfold shiftSource chainComp; rw [R.assoc']
 d_inl := by
   unfold chainComp; rw [(R.comp ..).diff ν.inl_degree, ν.d_inl, J.hom_closed, map_zero, smul_zero, add_zero]
   unfold shiftSource
   rw [← R.assoc', ← R.assoc', J.hom_inv, R.id_comp]
 inr_fst := by unfold chainComp; rw [← R.assoc',ν.inr_fst,map_zero]
 inl_fst := by
   unfold chainComp; rw [← R.assoc', @R.assoc' X X' Z X' ν.fst ν.inl J.hom, ν.inl_fst, R.comp_id, J.hom_inv]
 inr_snd := ν.inr_snd
 inl_snd := by unfold chainComp; rw [R.assoc',ν.inl_snd,map_zero]; rfl
 total := by unfold chainComp; rw [← R.assoc',@R.assoc' Z X' X X' J.hom J.inv ν.fst,J.inv_hom,R.comp_id, add_comm]; exact ν.total

private lemma has_cone {X Y : (hull R).Obj} (f : (hull R).homComplex X Y)
    (h : f ∈ ((hull R).homComplex X Y).G 0) (d : ((hull R).homComplex X Y).d f = 0) :
 ∃ (Z : (hull R).Obj) (g : (hull R).homComplex Y Z) (k : (hull R).homComplex Z X),
   Nonempty (GradedTriangles.ConeData f g k) := by
   let J := shiftIso X (-step)
   exact ⟨_, _, _, ⟨coneData h d J (extensionData (shiftSource_degree J h)
           (shiftSource_closed J h d))⟩⟩

private lemma unitClass_eq_zero (X : R.Obj) (h : R.unit X = 0) : GradedTriangles.unit R X = 0 := by
 unfold GradedTriangles.unit
 exact Eq.trans ((R.homComplex X X).cl_congr (k := map_zero _) h) ((R.homComplex X X).cl_zero _)

private lemma class_degree {v : R.homComplex X Y} {w : Degree} (f : v ∈ (R.homComplex X Y).G w)
    (u : (R.homComplex X Y).d v = 0) :
 (GradedTriangles.cohomologyGrading R X Y).HasDegree w ((R.homComplex X Y).cl v u) :=
   (hasDegree_iff_mem ..).mpr ((R.homComplex X Y).cl_G u f)

theorem cohomology_biproduct {R : DGCategory} {X Y Z : R.Obj} (H : BiproductData R X Y Z) :
 ∃ (f : GradedTriangles.cohomologyGrading R X Z) (p : GradedTriangles.cohomologyGrading R Z X)
   (h : GradedTriangles.cohomologyGrading R Y Z) (q : GradedTriangles.cohomologyGrading R Z Y),
            (GradedTriangles.cohomologyGrading R X Z).HasDegree 0 f ∧
              (GradedTriangles.cohomologyGrading R Z X).HasDegree 0 p ∧
            (GradedTriangles.cohomologyGrading R Y Z).HasDegree 0 h ∧
              (GradedTriangles.cohomologyGrading R Z Y).HasDegree 0 q ∧
            comp p f = GradedTriangles.unit R X ∧ comp q f = 0 ∧ comp p h = 0 ∧ comp q h =
              GradedTriangles.unit R Y ∧
            comp f p + comp h q = GradedTriangles.unit R Z := by
  refine ⟨(R.homComplex X Z).cl _ H.inl_closed, (R.homComplex Z X).cl _ H.fst_closed,
      (R.homComplex Y Z).cl _ H.inr_closed, (R.homComplex Z Y).cl _ H.snd_closed,
    class_degree (R := R) H.inl_degree _, class_degree (R := R) H.fst_degree _, class_degree (R := R) H.inr_degree _, class_degree (R := R) H.snd_degree _,
    ?_, ?_, ?_, ?_, ?_⟩
  · exact (R.homComplex X X).cl_congr H.inl_fst
  · exact Eq.trans ((R.homComplex X Y).cl_congr (k := map_zero _) H.inl_snd)
      ((R.homComplex X Y).cl_zero _)
  · exact Eq.trans ((R.homComplex Y X).cl_congr (k := map_zero _) H.inr_fst)
      ((R.homComplex Y X).cl_zero _)
  · exact (R.homComplex Y Y).cl_congr H.inr_snd
  unfold GradedTriangles.comp; rw (transparency := .default) [Pairing.H_cl, Pairing.H_cl, ← Cochain.cl_add]; exact (R.homComplex Z Z).cl_congr H.total

def cohomologyShiftIso {R : DGCategory} {X Y : R.Obj} {d : Bidegree} (H : ShiftIso R X Y d) :
    GradedIso d X Y :=
  { hom := (R.homComplex X Y).cl _ H.hom_closed
    inv := (R.homComplex Y X).cl _ H.inv_closed
    hom_degree := class_degree (R := R) H.hom_degree _
    inv_degree := class_degree (R := R) H.inv_degree _
    inv_hom := (R.homComplex Y Y).cl_congr H.inv_hom
    hom_inv := (R.homComplex X X).cl_congr H.hom_inv }

def zeroObj (R : DGCategory) : TriangularTwist (shiftClosure R) where
   toTwist := hull.zeroTwist (shiftClosure R) ⟨0, Fin.elim0⟩
   triangular i _ _ := Fin.elim0 i

end Cone

theorem pretriangulated (R : DGCategory) : GradedTriangles.HasTriangles (hull R) where
 cone := Cone.has_cone
 zero := by
   refine ⟨Cone.zeroObj R, Cone.unitClass_eq_zero _ ?_⟩
   apply funext; rintro ⟨i, j⟩; exact Fin.elim0 i
 biproduct X Y := ⟨biproduct X Y, Cone.cohomology_biproduct (biproductData X Y)⟩
 shift X d := ⟨shift X d, ⟨Cone.cohomologyShiftIso (shiftIso X d)⟩⟩

end

end OAI.CategoryTheory.DGCat.TwistedComplex.hull

namespace OAI.CategoryTheory.DGCat.TwistedComplex.CountableHull

open OAI.Algebra.BigradedComplex BigradedDG Function Bigraded
open scoped BigOperators Classical
noncomputable section

variable {A : DGCategory}
namespace twistedShifts
open GradedTriangles

lemma shiftSource_degree {R : DGCategory} {X X' Y : R.Obj} (s : ShiftIso R X X' (-step))
    {f : R.homComplex X Y} (h : f ∈ (R.homComplex X Y).G 0) :
 hull.Cone.shiftSource f s ∈ (R.homComplex X' Y).G step := by
  have l := (R.comp X' X Y).deg h s.inv_degree
  simpa [hull.Cone.shiftSource] using l

lemma shiftSource_closed {R : DGCategory} {X X' Y : R.Obj} (s : ShiftIso R X X' (-step))
    {f : R.homComplex X Y}
    (i : f ∈ (R.homComplex X Y).G 0) (d : (R.homComplex X Y).d f = 0) :
    (R.homComplex X' Y).d (hull.Cone.shiftSource f s) = 0 := by
  unfold hull.Cone.shiftSource GradedTriangles.chainComp
  rw [(R.comp ..).diff i, d, s.inv_closed, map_zero, map_zero, LinearMap.zero_apply, smul_zero,
      add_zero]

theorem pretriangulated (A) : GradedTriangles.HasTriangles (twistedShifts A) where
 cone {X Y} f h s := by
    let J := shiftIso X (-step)
    exact ⟨_, _, _, ⟨hull.Cone.coneData h s J (extensionData (shiftSource_degree J h)
            (shiftSource_closed J h s))⟩⟩
 zero := by
   refine ⟨zeroObj A, ?_⟩
   unfold GradedTriangles.unit
   exact Eq.trans (((twistedShifts A).homComplex _ _).cl_congr (k := map_zero _) (unit_zeroObj A))
     (((twistedShifts A).homComplex _ _).cl_zero _)
 biproduct X Y := ⟨biproduct X Y, hull.Cone.cohomology_biproduct (biproductData X Y)⟩
 shift X d := ⟨shift X d, ⟨hull.Cone.cohomologyShiftIso (shiftIso X d)⟩⟩

abbrev cohomologyCategory (A : DGCategory) :=
  GradedTriangles.cohomologyCategory (twistedShifts A) (pretriangulated A)

end twistedShifts

namespace CoproductData
variable {R : DGCategory} {I : Type} {X Y : R.Obj}
open Bigraded OAI.Algebra.BigradedComplex
open GradedTriangles

lemma desc_closed {g : I→R.Obj} (C : CoproductData R g X) {v : ∀ i, R.homComplex (g i) Y} {χ}
  (h : ∀ i, v i ∈ (R.homComplex (g i) Y).G χ)
  (z : ∀ i, (R.homComplex (g i) Y).d (v i) = 0) : (R.homComplex X Y).d (C.desc h) = 0 := by
 apply C.hom_ext
 intro i
 have t := (R.comp ..).diff (C.desc_degree h) (C.inc i)
 rw [C.inc_desc, z, C.inc_closed, map_zero, smul_zero, add_zero] at t
 rw [map_zero, LinearMap.zero_apply]
 exact t.symm

private lemma exists_cohomology_desc {X Y Z : R.Obj} (Rays : CoproductData R (fun _ : ℕ => X) Y)
    (f : ℕ → cohomologyGrading R X Z) (h : ∀ i, (cohomologyGrading R X Z).HasDegree 0 (f i)) :
 ∃ z : cohomologyGrading R Y Z, (cohomologyGrading R Y Z).HasDegree 0 z ∧ ∀ i,
   GradedTriangles.comp z ((R.homComplex X Y).cl _ (Rays.inc_closed i)) = f i := by
 classical
 choose v w m eq using fun i => Cochain.surj_G (R.homComplex X Z) ((hasDegree_iff_mem ..).1 (h i))
 let y := Rays.desc (u := v) w
 have e : (R.homComplex Y Z).d y = 0 := desc_closed Rays w m
 refine ⟨(R.homComplex Y Z).cl _ e, (hasDegree_iff_mem ..).2 ((R.homComplex Y Z).cl_G e
       (Rays.desc_degree w)), ?_⟩
 intro i; unfold GradedTriangles.comp; rw [← eq i]; exact Cochain.cl_congr _ (Rays.inc_desc (i := i) w)

lemma cohomology_eq_zero {X Y Z : R.Obj} (Rays : CoproductData R (fun _ : ℕ => X) Y)
     (f : cohomologyGrading R Y Z) (df : (cohomologyGrading R Y Z).HasDegree 0 f)
     (z : ∀ i, GradedTriangles.comp f ((R.homComplex X Y).cl _ (Rays.inc_closed i)) = 0) : f =
       0 := by
 obtain ⟨x, hx, d, rfl⟩ := Cochain.surj_G (R.homComplex Y Z) ((hasDegree_iff_mem ..).1 df)
 apply ((R.homComplex Y Z).cl_eq0 d).2
 classical
 choose t ht eq using (show ∀ i, ∃ v : R.homComplex X Z,
   v ∈ (R.homComplex X Z).G (-step) ∧ (R.homComplex X Z).d v = (R.comp X Y Z).e x (Rays.inc i) from by
    intro i
    have z' := z i
    obtain ⟨y, e⟩ :=
      ((R.homComplex X Z).cl_eq0 ((R.comp ..).deriv_closed d (Rays.inc_closed i))).1 z'
    have L := (R.comp X Y Z).deg hx (Rays.inc_degree i)
    simp only [add_zero] at L
    use (R.homComplex X Z).cx.proj (-step) y
    exact ⟨LinearMap.mem_range_self _ _, by rw [Cochain.proj_d]; erw [e, neg_add_cancel, (R.homComplex X Z).cx.mem_component.mp L]⟩)
 use Rays.desc ht; apply Rays.hom_ext; intro i
 have h0 := (R.comp ..).diff (Rays.desc_degree ht) (Rays.inc i)
 rw [Rays.inc_desc, eq, Rays.inc_closed, map_zero, smul_zero, add_zero] at h0
 exact h0.symm

private lemma cohomology_ext {X Y Z : R.Obj} (Rays : CoproductData R (fun _ : ℕ => X) Y)
     (f g : cohomologyGrading R Y Z) (df : (cohomologyGrading R Y Z).HasDegree 0 f)
       (dg : (cohomologyGrading R Y Z).HasDegree 0 g)
     (z : ∀ i, GradedTriangles.comp f ((R.homComplex X Y).cl _ (Rays.inc_closed i)) =
      GradedTriangles.comp g ((R.homComplex X Y).cl _ (Rays.inc_closed i))) : f=g := by
 apply sub_eq_zero.mp; apply cohomology_eq_zero Rays (f-g) (GradedSpace.HasDegree.sub df dg)
 intro i
 erw [(GradedTriangles.compBilinear ..).sub₁]; exact sub_eq_zero.mpr (z i)

noncomputable def telescopeData {X Y : R.Obj} (T : GradedTriangles.HasTriangles R)
    (D : CoproductData R (fun _ : ℕ => X) Y) :
    TriangleCategory.Telescope.CountableCopower (GradedTriangles.cohomologyCategory R T) X where
 obj := Y
 incl i := (R.homComplex X Y).cl _ (D.inc_closed i)
 incl_degree_zero i := class_degree _ (D.inc_degree i)
 desc f h := Classical.choose (exists_cohomology_desc D f h)
 desc_degree_zero f h := (exists_cohomology_desc D f h).choose_spec.1
 desc_incl f h i := (exists_cohomology_desc D f h).choose_spec.2 i
 hom_ext := fun {_W _f _g} df dg e => cohomology_ext D _ _ df dg e

end CoproductData

theorem twistedShifts.splits_idempotent (x : (twistedShifts A).Obj)
    (e : (twistedShifts.cohomologyCategory A).hom x x)
    (d : ((twistedShifts.cohomologyCategory A).hom x x).HasDegree 0 e)
      (h : (twistedShifts.cohomologyCategory A).comp e e = e) :
     ∃ z, Nonempty (TriangleCategory.Telescope.IdempotentSplitting
         (twistedShifts.cohomologyCategory A) x z e) := by
  let T : CoproductData (twistedShifts A) (fun _ : ℕ => x) _ :=
    CountableHull.coproductData _ _ (Function.Embedding.refl _)
  apply TriangleCategory.Telescope.CountableCopower.exists_idempotentSplitting _ d h
  exact T.telescopeData (twistedShifts.pretriangulated _)

end

end OAI.CategoryTheory.DGCat.TwistedComplex.CountableHull

namespace OAI.CategoryTheory.DGCat.TwistedComplex.CountableHull

open OAI.Algebra.BigradedComplex Bigraded BigradedDG Function
open scoped BigOperators Classical
noncomputable section

variable (A : DGCategory)
open CountableFamily BigradedDG.Cochain
namespace twistedShifts
namespace Singleton

def homMap (X Y : A.Obj) :
    Hom (A.homComplex X Y) ((sumClosure A).homComplex (CountableFamily.singleton A X)
        (CountableFamily.singleton A Y)) :=
 GradedProduct.collect fun i => (Coprod.put (homFamily A (CountableFamily.singleton A Y) X) i)

@[simp] lemma eval_homMap (X Y : A.Obj) (i : (CountableFamily.singleton A X).indices)
    (f : A.homComplex X Y) :
  GradedProduct.ev (fun _ : (CountableFamily.singleton A X).indices => column A
      (CountableFamily.singleton A Y) X) (homMap A X Y f) i =
 Coprod.put _ i f := rfl

private theorem unique (x : A.Obj) (i j : (CountableFamily.singleton A x).indices) : i = j := by
 apply Subtype.ext
 have ii : i.val = 0 := Set.mem_singleton_iff.mp i.property; have jj : j.val = 0 := Set.mem_singleton_iff.mp j.property
 exact ii.trans jj.symm

def inclusion : DGFunctor A (sumClosure A) where
 obj := CountableFamily.singleton A
 map := homMap A
 map_comp x y := by
   apply GradedProduct.ext; intro i
   erw [eval_homMap, eval_comp, eval_homMap, applyColumn_inclusion, eval_homMap, precomposeColumn_inclusion]; rfl
 map_unit i := by
   apply GradedProduct.ext; intro i
   rfl

private def eval (X Y : A.Obj) :
    column A (CountableFamily.singleton A Y) X →ₗ[ℂ] A.homComplex X Y :=
    Coprod.casesL (fun _i => (LinearMap.id (M := A.homComplex X Y) (R := ℂ)))

private lemma eval_inclusion (X Y : A.Obj) (i : (CountableFamily.singleton A X).indices)
    (f : A.homComplex X Y) :
 eval A X Y (Coprod.put _ i f) = f := by unfold eval; rw (transparency:=.default) [Coprod.casesL_put]; rfl

private lemma inclusion_eval (X Y : A.Obj) (i : (CountableFamily.singleton A X).indices)
    (f : column A (CountableFamily.singleton A Y) X) :
   Coprod.put (homFamily A (CountableFamily.singleton A Y) X) i (eval A X Y f) = f := by
 induction f using Coprod.induction with
 | _zero => rw [map_zero]; exact (Coprod.put _ _).map_zero
 | _add f g hf hg => erw [map_add,(Coprod.put ..).map_add _ _, hf,hg]
 | _put j u => rw [unique A X j i]; congr 1; exact eval_inclusion A X Y i _

theorem bijective_homMap (X Y) : Bijective (homMap A X Y) := by
 let k : (CountableFamily.singleton A X).indices := ⟨0, by exact rfl⟩
 constructor
 · intro f g h; exact (eval_inclusion A X Y k f).symm.trans ((congrArg (fun q : CountableFamily.homMatrix A (CountableFamily.singleton A X) (CountableFamily.singleton A Y) => eval A X Y (GradedProduct.ev _ q k)) h).trans (eval_inclusion A X Y k g))
 intro f
 refine ⟨eval A X Y (GradedProduct.ev _ f k), GradedProduct.ext _ fun i => ?_⟩
 rw [unique A X i k]
 exact inclusion_eval A X Y k _

end Singleton
namespace ZeroTwist

 abbrev obj (x : A.Obj) : Twist A := ⟨x, 0, ((A.homComplex x x).G step).zero_mem, by simp⟩

def inclusion : DGFunctor A (twistCategory A) where
 obj x := obj A x
 map x y := {
   map := LinearMap.id
   preservesDegree i f h := h
   comm f := by
     change (A.homComplex x y).d f = Twist.differential A (obj A x) (obj A y) f
     rw [Twist.differential_apply]; simp [Twist.compLinear, obj] }
 map_comp _ _ := rfl
 map_unit _ := rfl

end ZeroTwist

def inclusion : DGFunctor A (twistedShifts A) :=
  (ZeroTwist.inclusion _).comp ((Singleton.inclusion (shiftClosure A)).comp (shiftInclusion A))

theorem fullyFaithful_inclusion : FullyFaithful (inclusion A) := by
  unfold inclusion; refine FullyFaithful.comp (fun x y => ?_) (FullyFaithful.comp (fun x y => ?_) (fullyFaithful_shiftInclusion))
  · change Bijective (_root_.id (α := _)); apply bijective_id
  exact Singleton.bijective_homMap _ _ _

end twistedShifts

end

end OAI.CategoryTheory.DGCat.TwistedComplex.CountableHull

namespace OAI.CategoryTheory.DGCat.TwistedComplex.CountableHull

open OAI.Algebra.BigradedComplex Bigraded BigradedDG Function
open scoped BigOperators Classical
noncomputable section

variable (A : DGCategory)

structure RetractData {X Y : A.Obj} where
  inclusion : GradedTriangles.cohomologyGrading A X Y
  projection : GradedTriangles.cohomologyGrading A Y X
  inclusion_degree : (GradedTriangles.cohomologyGrading A X Y).HasDegree 0 inclusion
  projection_degree : (GradedTriangles.cohomologyGrading A Y X).HasDegree 0 projection
  retract : GradedTriangles.comp projection inclusion = GradedTriangles.unit A X

inductive IsPerfect : (twistedShifts A).Obj→Prop where
  | generator (a:A.Obj): IsPerfect ((twistedShifts.inclusion A).obj a)
  | zero (x) (hx:(twistedShifts A).unit x=0) : IsPerfect x
  | shift {x y} {j} : IsPerfect x → ShiftIso (twistedShifts A) x y j → IsPerfect y
  | extension {x y z} {f : (twistedShifts A).homComplex x y} : IsPerfect x→ IsPerfect y → ExtensionData (twistedShifts A) x y z f → IsPerfect z
  | retract {x y} : IsPerfect y → RetractData (twistedShifts A) (X:=x) (Y:=y) → IsPerfect x

def perfectHull : DGCategory where
  Obj := {x : (twistedShifts A).Obj // IsPerfect A x}
  homComplex x y := (twistedShifts A).homComplex x.val y.val
  comp x y z := (twistedShifts A).comp x.val y.val z.val
  assoc' := (twistedShifts A).assoc'
  units := {
    u i := (twistedShifts A).unit i.val
    deg _ := (twistedShifts A).unit_deg
    d x := (twistedShifts A).unit_closed x.val
    before _i _j := (twistedShifts A).units.before _ _
    after _i _j := (twistedShifts A).units.after _ _ }

namespace perfectHull
variable {A}

def inclusion (A : DGCategory) : DGFunctor A (perfectHull A) where
 obj x := (⟨_, IsPerfect.generator x⟩ : {x : (twistedShifts A).Obj//IsPerfect A x})
 map x y := (twistedShifts.inclusion A).map x y
 map_comp x y := (twistedShifts.inclusion A).map_comp x y
 map_unit i := (twistedShifts.inclusion A).map_unit i

theorem fullyFaithful_inclusion (A : DGCategory) : FullyFaithful (inclusion A) :=
  twistedShifts.fullyFaithful_inclusion A

variable (A) in
def zero : (perfectHull A).Obj :=
  (⟨twistedShifts.zeroObj A, IsPerfect.zero _ (twistedShifts.unit_zeroObj A)⟩ :
      {x : (twistedShifts A).Obj//IsPerfect A x})

lemma unit_zero : (perfectHull A).unit (zero A) = 0 := twistedShifts.unit_zeroObj A

variable {X Y : (perfectHull A).Obj} {f : (perfectHull A).homComplex X Y}

def extension (q : f ∈ ((perfectHull A).homComplex X Y).G step)
    (h : ((perfectHull A).homComplex X Y).d f = 0) :
    (perfectHull A).Obj :=
  (⟨twistedShifts.extension (X := X.val) (Y := Y.val) q h, IsPerfect.extension X.property Y.property
        (twistedShifts.extensionData q h)⟩ : {x : (twistedShifts A).Obj // IsPerfect A x})

def extensionData (q : f ∈ ((perfectHull A).homComplex X Y).G step)
    (h : ((perfectHull A).homComplex X Y).d f = 0) :
    ExtensionData (perfectHull A) X Y (extension q h) f := by
 let x := twistedShifts.extensionData (X := X.val) (Y := Y.val) q h
 exact ⟨x.degree, x.cocycle, x.inl, x.inr, x.fst, x.snd, x.inl_degree, x.inr_degree, x.fst_degree,
     x.snd_degree,
      x.d_inl, x.d_inr, x.d_fst, x.d_snd, x.inl_fst, x.inr_snd, x.inl_snd, x.inr_fst, x.total⟩

def shift (X : (perfectHull A).Obj) (d : Degree) : (perfectHull A).Obj :=
  (⟨twistedShifts.shift X.val d, IsPerfect.shift X.property (twistedShifts.shiftIso X.val d)⟩ :
      {x : (twistedShifts A).Obj // IsPerfect A x})

def shiftIso (X : (perfectHull A).Obj) (d : Degree) : ShiftIso (perfectHull A) X (shift X d) d := by
 let J := twistedShifts.shiftIso X.val d
 exact ⟨J.hom, J.inv, J.hom_degree, J.inv_degree, J.hom_closed, J.inv_closed, J.hom_inv, J.inv_hom⟩

theorem pretriangulated (A : DGCategory) : GradedTriangles.HasTriangles (perfectHull A) where
 cone {X Y} f h d := by
    let J := shiftIso X (-step)
    exact ⟨_, _, _, ⟨hull.Cone.coneData h d J (extensionData (twistedShifts.shiftSource_degree J h)
            (twistedShifts.shiftSource_closed J h d))⟩⟩
 zero := by
   refine ⟨zero A, ?_⟩
   unfold GradedTriangles.unit
   exact Eq.trans (((perfectHull A).homComplex _ _).cl_congr (k := map_zero _) unit_zero)
     (((perfectHull A).homComplex _ _).cl_zero _)
 biproduct X Y := ⟨ extension (Submodule.zero_mem _) (map_zero _), hull.Cone.cohomology_biproduct ((extensionData (X := X) (Y := Y) (f := 0) (Submodule.zero_mem _) (map_zero _)).biproductOfZero) ⟩
 shift X d := ⟨shift X d, ⟨hull.Cone.cohomologyShiftIso (shiftIso X d)⟩⟩

abbrev cohomologyCategory (A) :=
  GradedTriangles.cohomologyCategory (perfectHull A) (pretriangulated A)

set_option maxHeartbeats 800000 in
theorem splits_idempotent (X : (perfectHull A).Obj)
     (e : (cohomologyCategory A).hom X X) (h : (GradedTriangles.cohomologyGrading
           (perfectHull A) X X).HasDegree 0 e)
     (i : (cohomologyCategory A).comp (x := X) (y := X) (z := X) e e = e) :
     ∃ y, Nonempty (TriangleCategory.Telescope.IdempotentSplitting (cohomologyCategory A) X y
         e) := by
  let u := X.val
  obtain ⟨y, ⟨s⟩⟩ := twistedShifts.splits_idempotent u e h i
  have a : IsPerfect A y :=
    IsPerfect.retract X.property ⟨s.incl, s.proj, s.incl_degree_zero, s.proj_degree_zero,
        s.proj_incl⟩
  let Y : (perfectHull A).Obj := (⟨y, a⟩ : {x : (twistedShifts A).Obj // IsPerfect A x})
  exact ⟨Y, ⟨⟨s.proj, s.incl, s.proj_degree_zero, s.incl_degree_zero, s.incl_proj, s.proj_incl⟩⟩⟩

theorem induction (P : (perfectHull A).Obj → Prop)
    (atom : ∀ a, P ((inclusion A).obj a))
    (dull : ∀ a, (perfectHull A).unit a = 0 → P a)
    (inert : ∀ a b d, ShiftIso (perfectHull A) a b d → P a → P b)
    (splice : ∀ a b p f, ExtensionData (perfectHull A) a b p f → P a → P b → P p)
    (relay : ∀ a b, RetractData (perfectHull A) (X := a) (Y := b) → P b → P a)
      (x : (perfectHull A).Obj) : P x := by
 rcases x with ⟨x, h⟩
 induction h with
 | generator a => exact atom a
 | zero a h => exact dull _ h
 | @shift a b d e l ih =>
   refine inert (⟨a, e⟩ : {x : _//IsPerfect A x}) _ _ ⟨l.hom, l.inv, l.hom_degree, l.inv_degree,
       l.hom_closed, l.inv_closed, l.hom_inv, l.inv_hom⟩ ih
 | @extension a b p f w v g i j =>
   refine splice (⟨a, w⟩ : {x : _//IsPerfect A x}) (⟨b, v⟩ : {x : _//IsPerfect A x}) _ _
     ⟨g.degree, g.cocycle, g.inl, g.inr, g.fst, g.snd, g.inl_degree, g.inr_degree, g.fst_degree,
       g.snd_degree, g.d_inl, g.d_inr, g.d_fst, g.d_snd, g.inl_fst, g.inr_snd, g.inl_snd, g.inr_fst,
       g.total⟩ i j
 | @retract a b e k ih => exact relay _ (⟨b,e⟩:{x:_//IsPerfect A x}) ⟨k.inclusion,k.projection,k.inclusion_degree,k.projection_degree,k.retract⟩ ih

end perfectHull

end

end OAI.CategoryTheory.DGCat.TwistedComplex.CountableHull
