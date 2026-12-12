import OAI.CategoryTheory.BigradedDG.TensorCategory
import OAI.Geometry.ExoticSphere.TraceCoefficients

/-!
The length filtration compares leading terms of bar cycles with the bar construction on cohomology.
When the internal differentials vanish, inserting a central family gives a homotopy between its left
and right actions.
-/

namespace OAI.CategoryTheory.BigradedDG.BarFiltration

noncomputable section

open BigradedDG OAI.Algebra.BigradedComplex
  OAI.Geometry.ExoticSphere.TraceRigidity.TraceCoefficients
open Set Function

/-- Ungraded ℂ-chain. -/
structure DifferentialModule where
  V : Type
  group : AddCommGroup V
  moduleStructure : @Module ℂ V _ group.toAddCommMonoid
  d : Module.End ℂ V
  d_sq_zero : d*d = 0
attribute [instance] DifferentialModule.group DifferentialModule.moduleStructure

instance : CoeSort DifferentialModule Type := ⟨DifferentialModule.V⟩

namespace DifferentialModule
variable (X : DifferentialModule)

abbrev Endomorphism := Module.End ℂ X

def forgetGrading (Y : Cochain) : DifferentialModule :=
  ⟨Y, inferInstance, inferInstance, Y.d, LinearMap.ext Y.dd⟩

abbrev Z := LinearMap.ker X.d

def B := (LinearMap.range X.d).comap X.Z.subtype

abbrev Cohomology := X.Z ⧸ X.B

abbrev quotientMap : X.Z →ₗ[ℂ] X.Cohomology := X.B.mkQ

def classOf (x : X) (h : X.d x = 0) := X.quotientMap ⟨x, h⟩

lemma class_eq_zero {x : X} (h) : X.classOf x h = 0 ↔ ∃ y, X.d y = x :=
  Submodule.Quotient.mk_eq_zero _

def CommutesWithDifferential {Y : DifferentialModule} (f : X →ₗ[ℂ] Y) := ∀ x, Y.d (f x) = f (X.d x)

variable {X}

structure Hom (X Y : DifferentialModule) where
  toLinearMap : X →ₗ[ℂ] Y
  commutes : X.CommutesWithDifferential (Y := Y) toLinearMap

variable {Y : DifferentialModule} (f : DifferentialModule.Hom X Y)

@[simp] lemma Hom.d_apply (x) : Y.d (f.toLinearMap x) = f.toLinearMap (X.d x) := f.commutes x

lemma Hom.mapsTo_cycles {x} (h : X.d x = 0) : Y.d (f.toLinearMap x) = 0 := by
  rw [f.d_apply, h, map_zero]

def Hom.mapCohomology : X.Cohomology →ₗ[ℂ] Y.Cohomology :=
  X.B.liftQ (Y.quotientMap.comp (f.toLinearMap.restrict (p := X.Z) fun x h => f.mapsTo_cycles h))
    (by
  rintro ⟨x, a⟩ hx; obtain ⟨y, i⟩ := hx; exact (Y.class_eq_zero (x := f.toLinearMap x) (f.mapsTo_cycles a)).mpr ⟨f.toLinearMap y, (f.commutes y).trans (congrArg f.toLinearMap i)⟩)

def toCohomologyAction {X : Cochain} (f : DifferentialModule.Hom (forgetGrading X)
      (forgetGrading X)) :
    CohomologyOperator X :=
  ⟨f.toLinearMap, (fun x => (f.commutes x).symm), f.mapCohomology, fun _ _ => rfl⟩

end DifferentialModule

end

end OAI.CategoryTheory.BigradedDG.BarFiltration

/-! Ungraded linear (not complete total, no topology, not assuming regular sequence). -/

namespace OAI.CategoryTheory.BigradedDG.BarFiltration

noncomputable section

open BigradedDG OAI.Geometry.ExoticSphere.TraceRigidity.TraceCoefficients DifferentialModule

universe q
variable {X Y Z : DifferentialModule} {J : Type q}

structure CommutingFamily (J : Type q) where
  X : DifferentialModule
  op : J→ X.Endomorphism
  commutes_d j : Commute X.d (op j)
  pairwise_commute i j : Commute (op i) (op j)

namespace CommutingFamily
variable (S : CommutingFamily J)

instance : CoeSort (CommutingFamily J) Type := ⟨(fun s => s.X.V)⟩

end CommutingFamily

end

end OAI.CategoryTheory.BigradedDG.BarFiltration

namespace OAI.CategoryTheory.BigradedDG.BarFiltration

noncomputable section
open OAI.Geometry.ExoticSphere.TraceRigidity
  OAI.Geometry.ExoticSphere.TraceRigidity.TraceCoefficients CommutingFamily DifferentialModule
  BigradedDG Function

section
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {R : Type*} [CommRing R] {X Y : DifferentialModule}

abbrev Endomorphism (V : Type*) [AddCommGroup V] [Module ℂ V] := Module.End ℂ V

end

/-- Only equations across the nine handle matches. -/
abbrev GradedMatching := HandleCurve × ℤ

inductive OperatorIndex | single (i : GradedMatching) | difference (x y : GradedMatching)

open Classical

structure MatchingOperators (V : DifferentialModule) where
  op : GradedMatching → V.Endomorphism
  commutes_d i : Commute V.d (op i)
  pairwise_commute i j : Commute (op i) (op j)

end

end OAI.CategoryTheory.BigradedDG.BarFiltration

/-! Equality of both placements in **H** categories suffices. -/

namespace OAI.CategoryTheory.BigradedDG.BarFiltration

noncomputable section
open OAI.Algebra.BigradedComplex

open BigradedDG DifferentialModule OAI.Geometry.ExoticSphere.TraceRigidity

structure CentralFamily (D : Semicategory) where
  value : ∀ a : D.Obj, D.homComplex a a
  commutes : ∀ a b x, (D.comp a b b).e (value b) x = (D.comp a a b).e x (value a)

namespace CentralFamily
variable {D : Semicategory} (M : LeftModule D) (c : CentralFamily D)

def left : M.UngradedMap M where
  f i := (M.act i i).e (c.value i)
  naturality := @fun a b x y => (M.assoc' (a := a) _ _ _).trans (by rw [c.commutes]; exact (M.assoc' x _ _).symm)

/-- Choose bar insertion by putting s at every possible height, with signs. -/
def insert : (n : ℕ) → (b : D.Obj) → M.T n b →ₗ[ℂ] M.T (n+1) b
 | 0,b => (M.cons 0 b b).e (c.value b)
 | n+1,b => (M.cons (n+1) b b).e (c.value b) -
      (show M.T (n+1) b →ₗ[ℂ] M.T (n+1+1) b from TensorSum.extendL (fun i => ((M.cons (n+1) i b).e.flip.comp (insert n i)).flip))

lemma insert_zero b x : c.insert M 0 b x = (M.cons 0 b b).e (c.value b) x := rfl

lemma insert_succ n a b x y :
    c.insert M (n+1) b ((M.cons n a b).e x y) = (M.cons (n+1) b b).e (c.value b)
      ((M.cons n a b).e x y)- (M.cons (n+1) a b).e x (c.insert M n a y) := by
  rw [insert, LinearMap.sub_apply]; exact congrArg₂ (·-·) rfl (TensorSum.extendL_apply ..)

lemma act_insert_sub n a b x u :
    (M.TailAction (n+1) a b).e x (c.insert M n a u) - c.insert M n b ((M.TailAction n a b).e x u) =
   (M.cons n a b).e ((D.comp a b b).e (c.value b) x) u - (M.cons n b b).e (c.value b)
     ((M.TailAction n a b).e x u) := by
  cases n with
  | zero=> rw [insert_zero,insert_zero,LeftModule.act_cons,c.commutes]
  | succ n=>
    induction u using M.cons_induction with
    | _zero=>simp
    | _add=> simp only [map_add, add_sub_add_comm, *]
    | _cons k y r=>
      rw [insert_succ, map_sub, LeftModule.act_cons, LeftModule.act_cons, LeftModule.act_cons, insert_succ, c.commutes]; abel

lemma boundary_insert_zero i x :
    M.τ 0 i (c.insert M 0 i x) = (c.left M).onTail 0 i x := M.τ_zero _ _

lemma boundary_insert_add n b u :
    M.τ (n+1) b (c.insert M (n+1) b u)+ c.insert M n b (M.τ n b u) = (c.left M).onTail
      (n+1) b u := by
  induction n generalizing b with
  | zero=>
    induction u using M.cons_induction with
    | _zero => simp
    | _add x y hx hy=> simp only [map_add,CochainMap.map_add]; rw [add_add_add_comm, hx,hy]
    | _cons => rw [insert_succ,CochainMap.map_sub,M.τ_cons, M.τ_cons, M.τ_zero,LeftModule.act_cons,boundary_insert_zero, sub_eq_iff_eq_add.mp (c.act_insert_sub M 0 _ _ _ _),LeftModule.UngradedMap.onTail_cons]; abel
  | succ n ih=>
    induction u using M.cons_induction with
    | _zero=> simp
    | _add x y hx hy=> simp only [map_add,CochainMap.map_add]; rw [add_add_add_comm, hx,hy]
    | _cons a x y=>
      rw [insert_succ, CochainMap.map_sub, M.τ_cons, M.τ_cons, LeftModule.act_cons, M.τ_cons, sub_eq_iff_eq_add.mp (c.act_insert_sub M (n+1) a b x y), map_sub, map_sub, insert_succ, LeftModule.UngradedMap.onTail_cons, ← ih, map_add]; abel

end CentralFamily

end

end OAI.CategoryTheory.BigradedDG.BarFiltration

namespace OAI.CategoryTheory.BigradedDG.BarFiltration

noncomputable section

open BigradedDG DifferentialModule OAI.Geometry.ExoticSphere.TraceRigidity
  OAI.Algebra.BigradedComplex

structure ZeroInternalDifferentials (W : BarData) : Prop where
  hom i j x : (W.D.homComplex i j).d x = 0
  right i x : (W.R.C i).d x = 0
  left i x : (W.L.C i).d x = 0

namespace ZeroInternalDifferentials
variable {W : BarData} (Q : ZeroInternalDifferentials W)
include Q
lemma tail n i x : (W.L.T n i).d x = 0 := by
 induction n generalizing i with
 | zero => exact Q.left i x
 | succ n ih=>
   induction x using W.L.cons_induction with
   | _zero=> simp
   | _add=> simp [*]
   | _cons => rw [Pairing.deriv, Q.hom, ih]; simp

lemma layer n x : (W.layer n).d x = 0 := by
 induction x using W.layer_induction with
 | _zero=> simp
 | _add=> simp [*]
 | _box => rw [Pairing.deriv, Q.right, Q.tail]; simp

lemma d_include_zero x : W.bar.d (W.inc 0 x) = 0 := by rw [W.d_inc_zero, Q.layer, map_zero]

lemma d_include_succ n x : W.bar.d (W.inc (n+1) x) = W.inc n (W.faceSum n x) := by
  rw [W.d_inc_succ, Q.layer, map_zero, smul_zero, add_zero]

end ZeroInternalDifferentials
variable {W : BarData}

lemma bar_induction (p : W.bar→ Prop) (z : p 0) (a : ∀ x y, p x→p y→p (x+y))
    (t : ∀ n x, p (W.inc n x)) x :
    p x :=
  W.lengthComplex.induction p z t a x

namespace CentralFamily
variable (c : CentralFamily W.D) (Q : ZeroInternalDifferentials W)

def actRightLayer (n) : Module.End ℂ (W.layer n) := TensorSum.extendL (fun a =>
   (W.pairLayer n a).e ∘ₗ (W.R.act a a).e.flip (c.value a))

lemma actRightLayer_tmul (n a z y) :
    c.actRightLayer n ((W.pairLayer n a).e z y) = (W.pairLayer n a).e
      ((W.R.act a a).e z (c.value a)) y :=
  TensorSum.extendL_apply ..

abbrev leftAction := c.left W.L

def actLeftLayer (n) : Module.End ℂ (W.layer n) := (leftAction (W := W) c).layer W.R n

lemma actLeftLayer_tmul (n a z y) :
    c.actLeftLayer n ((W.pairLayer n a).e z y) = (W.pairLayer n a).e z
      ((c.leftAction.onTail n a) y) :=
  (c.left _).layer_box ..

def insertLayer (n) : W.layer n →ₗ[ℂ] W.layer (n+1) :=
  TensorSum.extendL (fun a => (((W.pairLayer (n+1) a).e.flip).comp (c.insert W.L n a)).flip)

lemma insertLayer_tmul n a x y :
    c.insertLayer n ((W.pairLayer n a).e x y) = (W.pairLayer (n+1) a).e x (c.insert W.L n a y) :=
  TensorSum.extendL_apply ..

lemma homotopy_succ_tmul (n b z k) :
    W.faceSum (n+1) (c.insertLayer (n+1) ((W.pairLayer (n+1) b).e z k))+ c.insertLayer n
      (W.faceSum n ((W.pairLayer (n+1) b).e z k)) = (c.actRightLayer (n+1)-c.actLeftLayer (n+1))
      ((W.pairLayer (n+1) b).e z k) := by
 induction k using W.L.cons_induction with
 | _zero=> simp
 | _add _ _ hx hy=> simp only [map_add,CochainMap.map_add]; rw [add_add_add_comm,hx,hy]
 | _cons a x y=>
   set k := (W.L.cons n a b).e x y with ek
   rw [insertLayer_tmul, BarData.face_pairLayer, BarData.face_pairLayer, LinearMap.sub_apply,
       actRightLayer_tmul, actLeftLayer_tmul, ← c.boundary_insert_add]
   rw [map_sub (c.insertLayer n), insertLayer_tmul, ek, insert_succ,
       map_sub ( _ : (W.L.T (n+2) b) →ₗ[ℂ] W.layer (n+1))]
   rw [W.first_cons, W.first_cons, W.first_cons, insertLayer_tmul, map_add]; abel

lemma homotopy_succ (n x) :
    W.faceSum (n+1) (c.insertLayer (n+1) x)+ c.insertLayer n (W.faceSum n x) =
      (c.actRightLayer (n+1)-c.actLeftLayer (n+1)) x := by
  induction x using W.layer_induction with
  | _zero=> simp
  | _box=> exact c.homotopy_succ_tmul ..
  | _add _ _ hx hy=> simp only [map_add,CochainMap.map_add]; rw [add_add_add_comm,hx,hy]

lemma homotopy_zero (x) :
    W.faceSum 0 (c.insertLayer 0 x) = (c.actRightLayer 0-c.actLeftLayer 0) x := by
  induction x using W.layer_induction with
  | _zero=>simp
  | _add=>simp [*]; abel
  | _box=> rw [insertLayer_tmul,W.face_pairLayer,boundary_insert_zero,insert_zero,W.first_cons,LinearMap.sub_apply,actRightLayer_tmul,actLeftLayer_tmul]

def includeInsertion (n) : W.layer n →ₗ[ℂ] W.bar := W.inc (n+1) ∘ₗ c.insertLayer n

def includeRightAction (n) : W.layer n →ₗ[ℂ] W.bar := W.inc n ∘ₗ c.actRightLayer n

def actLeft : Module.End ℂ W.bar := (c.leftAction (W := W)).total W.R

def actRight : Module.End ℂ W.bar := W.lengthComplex.caseL c.includeRightAction

def homotopy : Module.End ℂ W.bar := W.lengthComplex.caseL c.includeInsertion

lemma homotopy_include (n x) : c.homotopy (W.inc n x) = W.inc (n+1) (c.insertLayer n x) :=
  W.lengthComplex.caseL_inc c.includeInsertion n x

lemma actLeft_include (n x) : c.actLeft (W.inc n x) = W.inc n (c.actLeftLayer n x) :=
  c.leftAction.total_inc ..

lemma actRight_include (n x) : c.actRight (W.inc n x) = W.inc n (c.actRightLayer n x) :=
  W.lengthComplex.caseL_inc c.includeRightAction n x

include Q
lemma homotopy_identity (x) :
    W.bar.d (c.homotopy x)+ c.homotopy (W.bar.d x) = c.actRight x-c.actLeft x := by
  induction x using bar_induction with
  | z=> simp
  | a _ _ hx hy=> simp only [map_add]; rw [add_add_add_comm,hx,hy,add_sub_add_comm]
  | t n x=>
    rw [c.actRight_include, c.actLeft_include, c.homotopy_include, Q.d_include_succ]
    cases n with
    | zero=> rw [Q.d_include_zero,map_zero,add_zero,c.homotopy_zero,LinearMap.sub_apply,map_sub]
    | succ n=> rw [Q.d_include_succ,c.homotopy_include,← map_add,c.homotopy_succ,LinearMap.sub_apply,map_sub]

lemma commutes_actLeft :
    (DifferentialModule.forgetGrading W.bar).CommutesWithDifferential
      (Y := DifferentialModule.forgetGrading W.bar) c.actLeft :=
  ((c.leftAction (W := W)).mapU W.R (fun i x => by rw [Q.left, Q.left, map_zero])).chain

set_option maxHeartbeats 1600000 in
lemma commutes_actRight :
    (DifferentialModule.forgetGrading W.bar).CommutesWithDifferential
      (Y := DifferentialModule.forgetGrading W.bar) c.actRight := by
  intro x
  change W.bar.d (c.actRight x) = c.actRight (W.bar.d x)
  have k (x) := Eq.symm (eq_sub_iff_add_eq.mp (c.homotopy_identity Q x))
  erw [k x, k (W.bar.d x), map_add, map_add, W.bar.dd, W.bar.dd, map_zero, zero_add, add_zero,
      show W.bar.d (c.actLeft x) = c.actLeft (W.bar.d x) from c.commutes_actLeft Q x]

def leftHom :
    DifferentialModule.Hom (DifferentialModule.forgetGrading W.bar)
      (DifferentialModule.forgetGrading W.bar) :=
  ⟨c.actLeft, c.commutes_actLeft Q⟩

def rightHom :
    DifferentialModule.Hom (DifferentialModule.forgetGrading W.bar)
      (DifferentialModule.forgetGrading W.bar) :=
  ⟨c.actRight, c.commutes_actRight Q⟩

lemma mapCohomology_right_eq_left : (c.rightHom Q).mapCohomology = (c.leftHom Q).mapCohomology := by
 apply LinearMap.ext; intro x; obtain ⟨x, h, rfl⟩ := W.bar.surj x

 exact (W.bar.cl_eq (x := c.actRight x) (y := c.actLeft x) _ _).mpr (by use c.homotopy x; simpa only [h, map_zero, add_zero] using (c.homotopy_identity Q x))

end CentralFamily

end

end OAI.CategoryTheory.BigradedDG.BarFiltration

namespace OAI.CategoryTheory.BigradedDG.BarFiltration

noncomputable section

open BigradedDG DifferentialModule OAI.Geometry.ExoticSphere.TraceRigidity
  OAI.Geometry.ExoticSphere.TraceRigidity.TraceCoefficients OAI.Algebra.BigradedComplex
variable (W : BarData)
attribute [local implicit_reducible] BarData.bar BarData.lengthComplex
abbrev decomposition := W.lengthComplex.filtration

abbrev DegreeLT (n) (x : W.bar) := (decomposition W).Below n x

lemma degreeLT_smul (n) (m : W.bar) (h : DegreeLT W n m) (k : ℂ) : DegreeLT W n (k • m) := by
 induction n generalizing m with
 | zero=> change m=0 at h; rw[h]; exact smul_zero _
 | succ n ih=>
    obtain ⟨x, y, rfl, e⟩ := h
    rw [smul_add]; exact ⟨_, k•y, congrArg (_+ ·) (map_smul _ _ _).symm, ih _ e⟩

def filtration (n : ℕ) : Submodule ℂ W.bar where
  carrier := {x| DegreeLT W n x}
  zero_mem' := (decomposition W).zero_below n
  add_mem' := LayerFiltration.add (decomposition W)
  smul_mem' a b h := degreeLT_smul W n b h a

abbrev project (i : ℕ) : W.bar→ₗ[ℂ] W.layer i := W.lengthComplex.get i

lemma project_eq_zero (i x) (t : x ∈ filtration W i) : project W i x = 0 :=
  (decomposition W).high le_rfl t

lemma mem_filtration_iff_projection_zero (i) (x : W.bar) (h : x ∈ filtration W (i+1)) :
    x ∈ filtration W i ↔ project W i x = 0 := by
  constructor
  · exact project_eq_zero W i x
  obtain ⟨x, y, rfl, v⟩ := h; intro e
  change (decomposition W).out i (x+_) = 0 at e
  rw [map_add, (decomposition W).high le_rfl v, (decomposition W).take, zero_add] at e; rw [e, map_zero, add_zero]; exact v

end

end OAI.CategoryTheory.BigradedDG.BarFiltration

/-! ## The actual internal-cohomology page -/

namespace OAI.CategoryTheory.BigradedDG.BarFiltration

open Function

noncomputable section
open OAI.Algebra.BigradedComplex BigradedDG
variable (W : BarData)

def cohomologyIndex (D : Semicategory) : Semicategory where
 Obj := D.Obj
 homComplex a b := (D.homComplex a b).coh
 comp a b c := (D.comp a b c).H
 assoc' := @fun _ _ _ _ _p _q _r => D.H_assoc ..

def cohomologyBar : BarData where
 D := cohomologyIndex W.D
 R := {
   C i := (W.R.C i).coh
   act i j := (W.R.act i j).H
   assoc' _x _y _z := W.R.H_assoc .. }
 L := {
   C i := (W.L.C i).coh
   act i j := (W.L.act i j).H
   assoc' := @fun _ _ _ _x _y _z => W.L.H_assoc .. }

lemma zeroInternalDifferentials_cohomologyBar : ZeroInternalDifferentials (cohomologyBar W) where
 hom _ _ _ := rfl
 right _ _ := rfl
 left _ _ := rfl

section
variable {ι : Type} (Z : ι → Cochain)

private def mapTensorSum {P U : ι→ Cochain} (f : ∀ i, P i ≃ₗ[ℂ] U i) :
    tensorSum Z P→ₗ[ℂ] tensorSum Z U :=
  TensorSum.extendL (fun i => (((TensorSum.wrap Z U i).e.flip).comp (f i).toLinearMap).flip)

private lemma mapTensorSum_tmul {P U : ι→ Cochain} (f : ∀ i, P i ≃ₗ[ℂ] U i) (i x y) :
    mapTensorSum Z f ((TensorSum.wrap Z P i).e x y) = (TensorSum.wrap Z U i).e x (f i y) :=
  TensorSum.extendL_apply ..

private lemma mapTensorSum_leftInverse {P U : ι→ Cochain} (f : ∀ i, P i ≃ₗ[ℂ] U i) :
    LeftInverse (mapTensorSum Z (fun i => (f i).symm)) (mapTensorSum Z f) := by
 intro x; induction x using TensorSum.induction with
 | zero=> simp
 | add=> simp [*]
 | step=> simp only [mapTensorSum_tmul,LinearEquiv.symm_apply_apply]

private def tensorSumEquiv {P U : ι→ Cochain} (f : ∀ i, P i ≃ₗ[ℂ] U i) :
    tensorSum Z P≃ₗ[ℂ] tensorSum Z U :=
  LinearEquiv.ofLinearMap (mapTensorSum Z f) (mapTensorSum Z fun i => (f i).symm)
    (LinearMap.ext (mapTensorSum_leftInverse Z (fun i => (f i).symm)))
    (LinearMap.ext (mapTensorSum_leftInverse Z f))

private def tensorCohomologyEquiv {B F : ι → Cochain} (g : ∀ i, B i ≃ₗ[ℂ] (F i).coh) :
    tensorSum (fun i => (Z i).coh) B ≃ₗ[ℂ] (tensorSum Z F).coh :=
  (tensorSumEquiv (fun i => (Z i).coh) g).trans (LinearEquiv.ofBijective (TensorSum.mergeH Z F).map
      (TensorSum.merge_bijective Z F))

private lemma tensorCohomologyEquiv_tmul {B F : ι → Cochain} (g : ∀ i, B i ≃ₗ[ℂ] (F i).coh)
    (i x y) :
    tensorCohomologyEquiv Z g ((TensorSum.wrap _ B i).e x y) = (TensorSum.wrap Z F i).H.e x
      (g i y) := by
  apply (congrArg _ (mapTensorSum_tmul (fun i => (Z i).coh) g i x y)).trans
    (TensorSum.mergeH_wrap Z F i x (g i y))

end
local notation "A" => cohomologyBar W
namespace CohomologyComparison

def tailEquiv : (n : ℕ) → (i : (cohomologyBar W).Obj) → (A).L.T n i ≃ₗ[ℂ] (W.L.T n i).coh
 | 0, _i=> LinearEquiv.refl ℂ _
 | n+1, i=> tensorCohomologyEquiv (fun j=> W.D.homComplex j i) (F:= W.L.T n) (tailEquiv n)

lemma tailEquiv_cons (n i j x y) :
    tailEquiv W (n+1) j (((A).L.cons n i j).e x y) = (W.L.cons n i j).H.e x
      (tailEquiv W n i y) := by
  rw [tailEquiv]; exact tensorCohomologyEquiv_tmul (fun i => W.D.homComplex i j) (F := W.L.T n) (tailEquiv W n) i x y

def layerEquiv (n) : (A).layer n ≃ₗ[ℂ] (W.layer n).coh :=
  tensorCohomologyEquiv W.R.C (F := W.L.T n) (tailEquiv W n)

lemma layerEquiv_tmul (n i x y) :
    layerEquiv W n (((A).pairLayer n i).e x y) = (W.pairLayer n i).H.e x (tailEquiv W n i y) :=
  tensorCohomologyEquiv_tmul W.R.C (tailEquiv W n) i x y

private lemma act_cons n b c a x y z :
    (W.L.TailAction (n+1) a b).H.e x ((W.L.cons n c a).H.e y z) = (W.L.cons n c b).H.e
      ((W.D.comp c a b).H.e x y) z := by
 obtain ⟨x, h, rfl⟩ := (W.D.homComplex a b).surj x; obtain ⟨y, k, rfl⟩ := (W.D.homComplex c a).surj y; obtain ⟨z, g, rfl⟩ := (W.L.T n c).surj z; exact (W.L.T (n+1) b).cl_congr (LeftModule.act_cons ..)

set_option maxHeartbeats 1600000 in
lemma tailEquiv_act n i k x u :
    tailEquiv W n k (((A).L.TailAction n i k).e x u) = (W.L.TailAction n i k).H.e x
      (tailEquiv W n i u) := by
  cases n with
  | zero=>rfl
  | succ n=>
    induction u using (A).L.cons_induction with
    | _zero=> simp
    | _add=> simp [*]
    | _cons c y z =>
      erw [(A).L.act_cons n x y z, tailEquiv_cons W n c k, tailEquiv_cons W n c i, act_cons W n k c i]; rfl

private lemma cl_sub (P : Cochain) (x y h v u) : P.cl (x-y) h = P.cl x v-P.cl y u :=
  P.onto.map_sub ⟨x, v⟩ ⟨y, u⟩

lemma boundary_zero_cons b c x y :
    mapH (W.L.τ 0 b) ((W.L.cons 0 c b).H.e x y) = (W.L.TailAction 0 c b).H.e x y := by
 obtain ⟨x, v, rfl⟩ := (W.D.homComplex c b).surj x; obtain ⟨y, h, rfl⟩ := (W.L.T 0 c).surj y; exact (W.L.T 0 b).cl_congr (LeftModule.τ_zero ..)

lemma boundary_succ_cons n b c x y :
    mapH (W.L.τ (n+1) b) ((W.L.cons (n+1) c b).H.e x y) = (W.L.TailAction (n+1) c b).H.e x y -
      (W.L.cons n c b).H.e x (mapH (W.L.τ n c) y) := by
 obtain ⟨x, v, rfl⟩ := (W.D.homComplex c b).surj x; obtain ⟨y, h, rfl⟩ := (W.L.T (n+1) c).surj y
 rw [Pairing.H_cl, Pairing.H_cl, mapH_cl, mapH_cl, Pairing.H_cl, ← cl_sub]; exacts [(W.L.T (n+1) b).cl_congr (W.L.τ_cons n _ _), by rw [map_sub, (W.L.TailAction (n+1) c b).deriv_closed v h, (W.L.cons n c b).deriv_closed v (map_closed _ h), sub_zero]]

set_option maxHeartbeats 1600000 in
lemma tailEquiv_boundary n b t :
    tailEquiv W n b ((A).L.τ n b t) = mapH (W.L.τ n b) (tailEquiv W (n+1) b t) := by
 induction n generalizing b with
 | zero=>
   induction t using (A).L.cons_induction with
   | _zero=> simp
   | _add a b p q=> simp [p,q]
   | _cons=> erw [LeftModule.τ_zero, tailEquiv_cons, boundary_zero_cons, tailEquiv_act]
 | succ n ih=>
   induction t using (A).L.cons_induction with
   | _zero=> simp
   | _add => simp [*]
   | _cons c x y =>
     erw [(A).L.τ_cons n x y, map_sub, tailEquiv_cons W n c b]
     conv_rhs => erw [tailEquiv_cons W (n+1) c b x y]
     erw [boundary_succ_cons W n, tailEquiv_act W, ih]

lemma firstFace_cons n a b x y z : (W.first n a).H.e x ((W.L.cons n b a).H.e y z)= (W.pairLayer n b).H.e ((W.R.act b a).H.e x y) z := by
 obtain ⟨x, h, rfl⟩ := (W.R.C a).surj x; obtain ⟨y, v, rfl⟩ := (W.D.homComplex b a).surj y; obtain ⟨z, g, rfl⟩ := (W.L.T n b).surj z
 exact (W.layer n).cl_congr (W.first_cons n x y z)

set_option maxHeartbeats 1600000 in
lemma layerEquiv_firstFace n a x y : layerEquiv W n (((A).first n a).e x y)= (W.first n a).H.e x (tailEquiv W (n+1) a y) := by
 induction y using (A).L.cons_induction with
 | _zero=> simp
 | _add=> simp [*]
 | _cons b p q =>
   erw [(A).first_cons n x p q, layerEquiv_tmul W n b, tailEquiv_cons W n b a, firstFace_cons W n a b]; rfl

lemma faceSum_tmul n i x y : mapH (W.faceSum n) ((W.pairLayer (n+1) i).H.e x y) = (W.first n i).H.e x y - (W.pairLayer n i).H.e x (mapH (W.L.τ n i) y) := by
 obtain ⟨x, h, rfl⟩ := (W.R.C i).surj x; obtain ⟨y, k, rfl⟩ := (W.L.T (n+1) i).surj y
 rw [Pairing.H_cl,Pairing.H_cl,mapH_cl,mapH_cl,Pairing.H_cl,← cl_sub]; exacts [(W.layer n).cl_congr (W.face_pairLayer n i x y), by rw [map_sub,(W.first n i).deriv_closed h k, (W.pairLayer n i).deriv_closed h (map_closed _ k),sub_zero]]

set_option maxHeartbeats 1600000 in
lemma layerEquiv_faceSum n t :
    layerEquiv W n ((A).faceSum n t) = mapH (W.faceSum n) (layerEquiv W (n+1) t) := by
 induction t using (A).layer_induction with
 | _zero=> simp
 | _add=> simp [*]
 | _box i x y =>
   erw [(A).face_pairLayer n i x y, map_sub, layerEquiv_tmul W n i ]
   conv_rhs => erw [layerEquiv_tmul W (n+1) i x y]
   erw [faceSum_tmul W n i, tailEquiv_boundary W n i, layerEquiv_firstFace W n i]

end CohomologyComparison
end

end OAI.CategoryTheory.BigradedDG.BarFiltration

/-! Only spectral algebra on actual enhanced modules. -/

namespace OAI.CategoryTheory.BigradedDG.BarFiltration

noncomputable section

open BigradedDG DifferentialModule OAI.Algebra.BigradedComplex
variable (W : BarData)
namespace LeadingTerm
attribute [local implicit_reducible] BarData.bar BarData.lengthComplex
@[simp] lemma project_include (n x) : project W n (W.inc n x) = x := W.lengthComplex.get_same ..

lemma project_include_of_ne (i j x) (h : i ≠ j) : project W i (W.inc j x) = 0 :=
  W.lengthComplex.get_else i j x h

lemma include_mem_filtration (i x) : W.inc i x ∈ filtration W (i+1) :=
  (decomposition W).put_below i x

lemma project_d (x) (n) :
    project W n (W.bar.d x) = W.faceSum n (project W (n+1) x) + (-1 : ℂ)^n • (W.layer n).d
      (project W n x) := by
  induction x using bar_induction with
  | z=> simp
  | a=> simp only [map_add,CochainMap.map_add,smul_add, *]; abel
  | t i x=>
    by_cases e : i = n
    · subst i; rw [project_include, project_include_of_ne W (n+1) n x (by omega), CochainMap.map_zero]
      cases n with
      | zero => rw [W.d_inc_zero,project_include]; simp
      | succ n=> rw [W.d_inc_succ,map_add,map_smul,project_include_of_ne _ _ _ _ (by omega),project_include]
    by_cases j : i = n+1
    · subst i; rw [W.d_inc_succ, map_add, project_include, project_include, map_smul, project_include_of_ne _ _ _ _ (by omega), project_include_of_ne _ _ _ _ (by omega), map_zero]; simp
    rw [project_include_of_ne W n i x (Ne.symm e), project_include_of_ne W (n+1) i x (Ne.symm j)]
    cases i with
    | zero=> rw [W.d_inc_zero,project_include_of_ne _ _ _ _ (by omega)]; simp
    | succ i=> rw [W.d_inc_succ,map_add,project_include_of_ne _ _ _ _ (by omega),map_smul,project_include_of_ne _ _ _ _ (by omega)]; simp

variable {W}

lemma leadingTerm_cycle {n} (x : W.bar) (h : x ∈ filtration W (n+1)) (g : W.bar.d x = 0) :
    (W.layer n).d (project W n x) = 0 := by
 have p := project_d W x n; rw [g, map_zero, project_eq_zero W _ _ h, CochainMap.map_zero, zero_add, eq_comm, smul_eq_zero] at p
 exact p.resolve_left (pow_ne_zero _ (by simp))

def leadingClass {n} (x : W.bar) (h : x ∈ filtration W (n+1)) (g : W.bar.d x = 0) :=
  (CohomologyComparison.layerEquiv W n).symm ((W.layer n).cl _ (leadingTerm_cycle x h g))

lemma leadingClass_cycle {n} (x : W.bar) (h : x ∈ filtration W (n+1)) (g : W.bar.d x = 0) :
    (cohomologyBar W).bar.d ((cohomologyBar W).inc n (leadingClass x h g)) = 0 := by
 cases n with
 | zero=> exact (zeroInternalDifferentials_cohomologyBar W).d_include_zero _
 | succ n =>
   rw [(zeroInternalDifferentials_cohomologyBar W).d_include_succ]
   suffices e : (cohomologyBar W).faceSum n (leadingClass x h g)=0 by rw [e,map_zero]
   apply (CohomologyComparison.layerEquiv W n).injective; rw [CohomologyComparison.layerEquiv_faceSum, leadingClass, LinearEquiv.apply_symm_apply, map_zero, mapH_cl, Cochain.cl_eq0]
   refine ⟨-((-1 : ℂ)^n • project W n x), ?_⟩
   have d := project_d W x n; rw [g, map_zero, eq_comm] at d; rw [map_neg, map_smul, eq_neg_of_add_eq_zero_left d]

lemma exists_lower_degree_representative {n} (x : W.bar) (h : x ∈ filtration W (n+1))
    (g : W.bar.d x = 0)
    {u : (cohomologyBar W).layer (n+1)} (v : leadingClass x h g = (cohomologyBar W).faceSum n u) :
      ∃ y, x-W.bar.d y ∈ filtration W n := by
  have j := congrArg (CohomologyComparison.layerEquiv W n) v; obtain ⟨b, a, p⟩ := (W.layer (n+1)).surj (CohomologyComparison.layerEquiv W (n+1) u)
  rw [CohomologyComparison.layerEquiv_faceSum, ← p, leadingClass, LinearEquiv.apply_symm_apply,
      mapH_cl] at j
  obtain ⟨w, t⟩ := ((W.layer n).cl_eq _ _).mp j
  refine ⟨W.inc (n+1) b + (-1 : ℂ)^n • W.inc n w, ?_⟩
  rw [map_add, W.d_inc_succ, a, map_zero, smul_zero, add_zero, map_smul]; apply (mem_filtration_iff_projection_zero W n _ ((filtration W (n+1)).sub_mem h ?_)).mpr
  · rw [map_sub, map_add, map_smul, project_d, project_include, project_include, project_include_of_ne _ _ _ _ (by omega), CochainMap.map_zero, zero_add, smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul, t]; abel
  exact (filtration W (n+1)).add_mem (include_mem_filtration _ n _) ((filtration W (n+1)).smul_mem _
      ((decomposition W).d_below (show DegreeLT W _ _ from include_mem_filtration W n w)))

end LeadingTerm

end

end OAI.CategoryTheory.BigradedDG.BarFiltration

namespace OAI.CategoryTheory.BigradedDG.HomologicalBound

noncomputable section
open Function Set OAI.Algebra.BigradedComplex BigradedDG TensorCategory

variable {K J : ℤ}

/-- Produce all classes, with one fixed degree shift. -/
structure SpanningFamily (A B : Cochain) (d : Degree) where
 I : Type
 maps : I→ (A.coh →ₗ[ℂ] B.coh)
 homogeneous a i (x : A.coh) (h : x ∈ A.coh.G i) : maps a x ∈ B.coh.G (d+i)
 spans : ⨆ i : I, LinearMap.range (maps i) = ⊤

structure PlanarComplexes where
 Chart : Type
 planar : Chart → Cochain
 concentrated : ∀ x : Chart, ∀ {j : Degree}, j.1 ≠ 0 → Subsingleton ((planar x).cx.Cohomology j)

inductive GeneratedBelow (A : PlanarComplexes) : Cochain → ℤ → Prop where
 | planar (v) : GeneratedBelow A (A.planar v) 0
 | bar (M : BarData) (s : M.Obj → ℤ) (k : ℤ)
    (x : ∀ i, GeneratedBelow A (M.R.C i) (k - s i)) (y : ∀ i, GeneratedBelow A (M.L.C i) (s i))
    (z : ∀ i j, GeneratedBelow A (M.D.homComplex i j) (s j + 1 - s i)) : GeneratedBelow A M.bar k
 | tensor (x y) {B C} (a : GeneratedBelow A B x) (b : GeneratedBelow A C y) : GeneratedBelow A (tensor B C) (x+y)
 | shiftSpan {B C k d} (v : SpanningFamily B C d) (h : GeneratedBelow A B k) : GeneratedBelow A C (d.1+k)
 | ofInjective {B C k} (v : Hom B.coh C.coh) (x : Injective v) (h : GeneratedBelow A C k) : GeneratedBelow A B k
 | mono {B k t} (e : k≤t) (h : GeneratedBelow A B k) : GeneratedBelow A B t

structure BarBound (A : PlanarComplexes) (B : Cochain) where
 system : BarData
 offset : system.Obj→ℤ
 upperBound : ℤ
 rightBound : ∀ i, GeneratedBelow A (system.R.C i) (upperBound-offset i)
 leftBound : ∀ i, GeneratedBelow A (system.L.C i) (offset i)
 homBound : ∀ i j, GeneratedBelow A (system.D.homComplex i j) (offset j + 1 - offset i)
 shift : Degree
 expanded : Cochain
 spanningFamily : SpanningFamily system.bar expanded shift
 inclusion : Hom B.coh expanded.coh
 injective : Injective inclusion

end

end OAI.CategoryTheory.BigradedDG.HomologicalBound
