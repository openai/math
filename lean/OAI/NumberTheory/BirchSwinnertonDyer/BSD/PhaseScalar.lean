module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.MomentBasic

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Scalar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Linear

/-!
# Two scalar operations for phase transport

* head projection in PM categories
* action of scalar phase on slot sections

`timeScalar` is central for each allowed delay. Its action on sections is `timeSh`.

-/

@[expose] public section
noncomputable section

set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD
open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 P3.Vol _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log



variable {I J : Type*}
variable {C : Type*} [Category C] [Preadditive C] {W : C}

namespace P3.Vol.PMBase

/-! ## Head projection -/

variable {m n k : I → Shape}

/-- Project to constant term, still as a series. -/
abbrev projectMF (F : PMMF W m n) : PMMF W m n :=
  staticMF (W := W) fun i => Matrix.of fun x y => F i x y 0


private def proj : End (Formal.of W) →+* End (Formal.of W) :=
  (Formal.constRingHom W).comp
    { (Formal.head C).mapEnd (Formal.of W) with map_zero' := rfl, map_add' := fun _ _ => rfl }

lemma projectMF_mul (F : PMMF W m n) (G : PMMF W n k) :
    projectMF (F*G) = projectMF F * projectMF G := by
  have e {m n : I → Shape} (F : PMMF W m n) (i x y) :
      projectMF F i x y = proj (F i x y) := rfl
  ext i x y : 3
  simp only [e,MF.mul_apply,Matrix.mul_apply,map_sum,map_mul]

lemma projectMF_sub (F G : PMMF W m n) :
    projectMF (F-G) = projectMF F - projectMF G := by
  ext i x y : 3
  exact map_sub proj (F i x y) (G i x y)

variable [Linear ℝ C] [CostCat C] [CostLinear ℝ C]
variable (A : PMBase W I)

lemma envelope_project {F : PMMF W m n} {w}
    (h : Envelope A.u A.neg A.pos w F) :
    Envelope A.u A.neg A.pos w (projectMF F) := by
  obtain ⟨_,_,h⟩ := h
  exact A.envelope_static (PMWeight.head h)

lemma good_project {F : PMMF W m n} (h : A.Good F) :
    A.Good (projectMF F) :=
  ⟨h.row,h.col,fun i x y => (Formal.const_mem_support _).mpr (h.mem i x y 0),
    A.envelope_project h.wt⟩

lemma small_project {F : PMMF W m n} (h : A.Small F) :
    A.Small (projectMF F) := by
  obtain ⟨_,hc,h'⟩ := h.wt
  exact ⟨A.good_project h.good, _,hc,A.envelope_project h'⟩


abbrev projectTrans : Transform A.ctrl A.ctrl where
  shape := id
  map := projectMF
  map_good := A.good_project
  map_small := A.small_project
  map_sub hf _ := .of_eq hf.row hf.col (projectMF_sub ..)
  map_mul hf hg := .of_eq hf.row hg.col (projectMF_mul ..)

abbrev project : A.Cat ⥤ A.Cat :=
  A.projectTrans.functor

lemma project_mat {X Y : A.Cat} (f : X.Rep Y) :
    A.project.map f.arrow = (A.projectTrans.mapRep f).arrow := rfl

lemma project_static {X Y : A.arch.Cat} (f : X ⟶ Y) :
    A.project.map (A.static.functor.map f) = A.static.functor.map f := by
  induction f using Proj.Hom.induction
  rfl

lemma project_exact {X Y : A.arch.exact.Cat} (f : X ⟶ Y) :
    A.project.map (A.fromExact.map f) = A.fromExact.map f := rfl

end P3.Vol.PMBase

open P6

theorem P6.Precision.project_cut
    [Linear ℝ C] [CostCat C] [CostLinear ℝ C]
    {b : PBase W I} (p : Precision b) {X Y : PCat b} (f : X ⟶ Y) (hf : p.Ok f)
    (d e : PLevel b.u) :
    p.base.project.map (p.cut d e f hf) = p.embed.map (f.cut d e) := rfl


/-! ## Action of the center on objects -/

namespace P2
namespace Obj

variable {P : Type*} [Category* P] [Preadditive P]

variable (P) in
def center : CatCenter P →+* CatCenter (Obj P) :=
  (ObjLinear.center _).comp (ObjLinear.center P)

@[simp]
lemma center_reps (z : CatCenter P) (x : P) :
    (center P z).app ((reps P).obj x) = (reps P).map (z.app x) := rfl

lemma center_rel (z : CatCenter P) {X : Obj P} {x} (r : RepBy X x) :
    r.Rel r ((center P z).app X) (z.app x) := by
  unfold RepBy.Rel
  rw [← center_reps]
  exact (CatCenter.naturality ..).symm


end Obj

namespace Sh

variable {T : Type*} [Category* T]
variable {P : Type*} [Category* P]

open CategoryTheory.Functor

def scalar (X : Sh I T P) (z : CatCenter P) : X ⟶ X where
  app d := whiskerLeft (X.obj d) z
  naturality _ _ _ := NatTrans.ext (funext fun _ => z.naturality _)

@[reassoc]
lemma scalar_natural {X Y : Sh I T P} (z : CatCenter P) (f : X ⟶ Y) :
    f ≫ scalar Y z = scalar X z ≫ f :=
  NatTrans.ext (funext fun _ => NatTrans.ext (funext fun _ => z.naturality _))

lemma scalar_one (X : Sh I T P) : scalar X 1 = 𝟙 X := rfl

lemma scalar_mul (X : Sh I T P) (z₁ z₂ : CatCenter P) :
    scalar X (z₁*z₂) = scalar X z₂ ≫ scalar X z₁ := rfl

lemma Γmap_scalar [HasLimitsOfShape (Chart I) P] (X : Sh I T P) (z : CatCenter P)
    (d : T) :
    (Γmap (scalar X z)).app d = z.app ((Γ X).obj d) := by
  change limMap (whiskerLeft (X.obj d) z) = _
  apply limit.hom_ext
  intro c
  rw [limMap_π]
  exact z.naturality _

end Sh
end P2

namespace P3.Vol.PMBase

variable {T : Type*} [Category* T]
variable [Linear ℝ C] [CostCat C] [CostLinear ℝ C]
variable (A : PMBase W I) {t s : ℝ}

def timeScalar (ht : A.Allows t) : CatCenter A.Cat where
  app X := A.time X ht
  naturality _ _ f := (A.time_natural ht f).symm


lemma timeScalar_zero : A.timeScalar A.allows_zero = 1 :=
  NatTrans.ext (funext (fun X => A.time_zero X))

lemma timeScalar_add (hs : A.Allows s) (ht : A.Allows t) :
    A.timeScalar (hs.add ht) = A.timeScalar ht * A.timeScalar hs :=
  NatTrans.ext (funext (fun X => (A.time_comp_time X hs ht).symm))

/-- Scalar phase in the chart category over PM matrices. -/
def timeSh (X : Sh J T (Obj A.Cat)) (ht : A.Allows t) : X ⟶ X :=
  Sh.scalar X (Obj.center _ (A.timeScalar ht))

@[simp] lemma timeSh_zero (X : Sh J T (Obj A.Cat)) :
    A.timeSh X A.allows_zero = 𝟙 _ := by
  rw [timeSh,timeScalar_zero,map_one, Sh.scalar_one]

@[reassoc] lemma timeSh_comp_timeSh (X : Sh J T (Obj A.Cat)) (hs : A.Allows s) (ht : A.Allows t) :
    A.timeSh X hs ≫ A.timeSh X ht = A.timeSh X (hs.add ht) := by
  unfold timeSh
  rw [timeScalar_add,map_mul, Sh.scalar_mul]

@[reassoc] lemma timeSh_natural {X Y : Sh J T (Obj A.Cat)} (ht : A.Allows t) (f : X ⟶ Y) :
    A.timeSh X ht ≫ f = f ≫ A.timeSh Y ht :=
  (Sh.scalar_natural ..).symm

lemma timeSh_rel [HasLimitsOfShape (Chart J) (Obj A.Cat)] {X : Sh J T (Obj A.Cat)} (ht : A.Allows t) {d : T} {x : A.Cat}
    (r : RepBy ((Γ X).obj d) x) :
    r.Rel r ((Γmap (A.timeSh X ht)).app d) (A.time x ht) := by
  rw [timeSh,Sh.Γmap_scalar]
  exact Obj.center_rel _ _

end P3.Vol.PMBase
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
