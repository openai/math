import OAI.CategoryTheory.DGCat.Basic

/-!
A differential on graded arrows extends to paths by the signed Leibniz rule. Its square vanishes if
it vanishes on the generators.
-/

namespace OAI.CategoryTheory.BigradedDG.FreeCategory

noncomputable section

open Function OAI.Algebra.BigradedComplex DGCat Finsupp BigradedDG
variable {R : Type} [CommRing R] [_root_.Algebra ℂ R] {U : DGAlgebra ℂ R}
section
variable {χ : Type} (Γ : χ→χ→Type)

inductive Path : χ → χ → Type
 | nil (x) : Path x x
 | cons {c b a} (x : Γ b c) (xs : Path a b) : Path a c

variable {Γ} {a b c d : χ}

def Path.append (b a : χ) : {c : χ} → Path Γ b c → Path Γ a b → Path Γ a c
 | _,.nil _,v=> v
 | _,.cons x xs,v=> .cons x (append b a xs v)

abbrev Path.concat : Path Γ b c → Path Γ a b → Path Γ a c := Path.append b a
infixr:90 " ⋗ " => Path.concat
lemma Path.append_id (p : Path Γ a b) : p ⋗ .nil a = p := by induction p <;> simp_all [Path.append]

lemma Path.append_assoc (p : Path Γ c d) (q : Path Γ b c) (r : Path Γ a b) :
    (p ⋗ q) ⋗ r = p ⋗ q ⋗ r := by
  induction p <;> simp_all [Path.append]

abbrev PathModule (Γ : χ→χ→Type) (R : Type) [CommRing R] (a b) := Path Γ a b →₀ R

def compose : PathModule Γ R b c →ₗ[ℂ] PathModule Γ R a b →ₗ[ℂ] PathModule Γ R a c :=
 lsum ℂ fun x =>
    let f (x : Path Γ b c) (y : Path Γ a b) : R →ₗ[ℂ] R→ₗ[ℂ] PathModule Γ R a c :=
      (LinearMap.llcomp _ _ _ _ (lsingle (x⋗y))).comp (LinearMap.mul _ R)
    (lsum ℂ (fun y => (f x y).flip)).flip

lemma compose_single (u : Path Γ b c) (v : Path Γ a b) (x y : R) :
 compose (single u x) (single v y)=single (u ⋗ v) (x*y) := by simp [compose]

lemma compose_assoc (x : PathModule Γ R c d) (y : PathModule Γ R b c) (z : PathModule Γ R a b) :
 compose x (compose y z) = compose (compose x y) z := by
 induction x using induction_linear with
 | zero => simp
 | add x y h k=> simp [*]
 | single a r=>
   induction y using induction_linear with
   | zero=> simp
   | add x y h k=> simp [*]
   | single b s=>
     induction z using induction_linear with
     | zero=> simp
     | add x y h k=> simp [*]
     | single c t=> simp only [compose_single,mul_assoc, Path.append_assoc]

lemma compose_id (x : PathModule Γ R a b) : compose x (single (.nil a) 1) = x := by
 induction x using induction_linear with
 | zero=>simp
 | add=>simp [*]
 | single=>simp [compose_single,Path.append_id]

lemma id_compose (x : PathModule Γ R a b) : compose (single (.nil b) 1) x = x := by
 induction x using induction_linear with
 | zero=>simp
 | add=>simp [*]
 | single=>rw [compose_single,one_mul]; rfl

variable (w : ∀ {a b}, Γ a b→ Degree)

def Path.degree : {a b : χ} → Path Γ a b → Degree
 | _,_,.cons x xs=> w x+Path.degree xs
 | _,_,.nil _=>0

lemma Path.degree_append (u : Path Γ b c) (v : Path Γ a b) :
   (u ⋗ v).degree @w = u.degree @w + v.degree @w := by induction u <;> simp_all [append, degree,add_assoc]

variable {w}

lemma degree_compose {i j} (x : PathModule Γ R b c) (y : PathModule Γ R a b)
   (hx : x ∈ (U.weightedFinsupp (Path.degree @w)).component i)
   (hy : y ∈ (U.weightedFinsupp (Path.degree @w)).component j) :
    compose x y ∈ (U.weightedFinsupp (Path.degree @w)).component (i+j) := by
 apply U.toGrading.weightedFinsupp_induction (Path.degree @w) x hx (p := fun x => compose x y ∈
     (U.weightedFinsupp (Path.degree @w)).component (i+j)) (by simp)
 · intro u r hu
   apply U.toGrading.weightedFinsupp_induction (Path.degree @w) y hy
     (p := fun y => compose (single u r) y ∈ (U.weightedFinsupp (Path.degree @w)).component (i+j))
     (by simp)
   · intro v s hv; rw [compose_single]
     exact (U.single_mem_weightedFinsupp _ _ _ _).mpr (by rw [Path.degree_append]; convert U.mul_mem hu hv using 1; abel_nf)
   intro x _ y _ h k; rw [map_add]; exact Submodule.add_mem _ h k
 intro x _ y _ h k; rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ h k

lemma compose_act (x : PathModule Γ R b c) (y : PathModule Γ R a b) (r : R) :
   compose x (coeffAction _ U y r) = coeffAction _ U (compose x y) r := by
 induction x using induction_linear with
 | zero=> simp
 | add=> simp [*]
 | single=>
   induction y using induction_linear with
   | zero=>simp
   | add=>simp [*]
   | single=>rw [coeffAction_single,compose_single,compose_single,coeffAction_single,mul_assoc]

lemma act_compose (x : PathModule Γ R b c) (y : PathModule Γ R a b) (r : R) :
   compose (coeffAction _ U x r) y = coeffAction _ U (compose x y) r := by
 induction x using induction_linear with
 | zero=> simp
 | add=> simp [*]
 | single=>
   induction y using induction_linear with
   | zero=>simp
   | add=>simp only [map_add,LinearMap.add_apply, *]
   | single=>rw [coeffAction_single,compose_single,compose_single,coeffAction_single,mul_right_comm]

end

/-- End-linear over `U`, all scalars even cycles. -/
structure ScalarAction (U : DGAlgebra ℂ R) (C : DGCategory) where
   act : ∀ a b : C.Obj, C.homComplex a b →ₗ[ℂ] R→ₗ[ℂ] C.homComplex a b
   unital a b x : act a b x 1 = x
   assoc a b x p q : act a b (act a b x p) q = act a b x (p*q)
   degree_act a b {x i p j} : x ∈ (C.homComplex a b).G i → p ∈ U.component j → act a b x p ∈ (C.homComplex a b).G (i+j)
   commute a b (p : R) (x : C.homComplex a b) : act a b ((C.homComplex a b).d x) p = (C.homComplex a b).d (act a b x p)

   scalar_d_zero x : U.d x = 0
   even_scalars i : sign ℂ i ≠ 1 → U.component i = ⊥
   act_comp a b c y x p : (C.comp a b c).e (act b c y p) x = act a c ((C.comp a b c).e y x) p
   comp_act a b c y x p : (C.comp a b c).e y (act a b x p) = act a c ((C.comp a b c).e y x) p

namespace ScalarAction
variable {C : DGCategory} (T : ScalarAction U C)

abbrev homAction (a b : C.Obj) : Algebra.BigradedComplex.RightModule U (C.homComplex a b) := {
 (C.homComplex a b).cx with
 act := T.act a b
 unital := T.unital a b
 assoc := T.assoc a b
 act_mem := fun {x i p j} h => T.degree_act a b h
 leibniz := fun _ _ _ p=> by rw [T.scalar_d_zero,map_zero, smul_zero,add_zero,T.commute] }

end ScalarAction

variable {C D : DGCategory}

structure LinearFunctor (S : ScalarAction U C) (T : ScalarAction U D) where
   toFunctor : DGFunctor C D
   map_act a b p x : toFunctor.map a b (S.act a b x p) = T.act (toFunctor.obj a) (toFunctor.obj b) (toFunctor.map a b x) p

end

end OAI.CategoryTheory.BigradedDG.FreeCategory

/-! ## Paths as based modules, DG-free over chosen d values on generating arrows -/

namespace OAI.CategoryTheory.BigradedDG.FreeCategory

open OAI.Algebra.BigradedComplex DGCat Finsupp Function
noncomputable section

open FreeCategory BigradedDG
variable {R χ : Type} [CommRing R] [_root_.Algebra ℂ R] {U : DGAlgebra ℂ R} {Γ : χ→χ→Type}
  {a b c : χ}

-- Has scalar shape.
structure EvenScalars (U : DGAlgebra ℂ R) where
  d_zero (r) : U.d r = 0
  odd_eq_bot i : sign ℂ i ≠ 1 → U.component i = ⊥

structure GeneratorData (U : DGAlgebra ℂ R) (Γ : χ→χ→Type) where
  scalars : EvenScalars U
  degree : ∀ {a b}, Γ a b → Degree
  differential : ∀ {a b}, Γ a b → PathModule Γ R a b
  differential_mem {a b : χ} (x:Γ a b) : differential x ∈ (U.weightedFinsupp (Path.degree @degree)).component (degree x+step)

namespace GeneratorData
variable (M : GeneratorData U Γ)

def edge {Γ : χ→χ→Type} (x : Γ a b) := Path.cons x (.nil a)

abbrev pathDegree {a b} : Path Γ a b → Degree := Path.degree @M.degree

lemma pathDegree_cons (x : Γ b c) (v : Path Γ a b) :
    M.pathDegree (.cons x v) = M.degree x + M.pathDegree v := rfl

lemma pathDegree_edge (x : Γ a b) : M.pathDegree (edge x) = M.degree x := by
  rw [edge, M.pathDegree_cons]; exact add_zero _
attribute [local implicit_reducible] Path.degree Path.append
@[simp] lemma edge_compose {R : Type} [CommRing R] [_root_.Algebra ℂ R] (x : Γ b c)
    (v : Path Γ a b) :
   compose (single (edge x) 1 : PathModule Γ R b c) (single v 1)=single (.cons x v) 1:= by rw [compose_single,one_mul]; rfl

abbrev grading := U.weightedFinsupp (pathDegree (a := a) (b := b) M)

theorem singleton_grade (x : Path Γ a b) : single x 1 ∈ M.grading.component (M.pathDegree x) :=
  (U.single_mem_weightedFinsupp ..).2 (by rw [sub_self]; exact U.one_mem)

def pathDifferential : {a b : χ} → Path Γ a b → PathModule Γ R a b
 | _,_,.nil _=>0
 | _,_,.cons x v=> compose (M.differential x) (single v 1) + sign ℂ (M.degree x) • compose (single (edge x) 1) (pathDifferential v)

lemma pathDifferential_mem (u : Path Γ a b) :
    M.pathDifferential u ∈ M.grading.component (M.pathDegree u+step) := by
 induction u with
 | nil=> exact Submodule.zero_mem _
 | @cons c b a x v ih=>
   rw [pathDifferential]; apply Submodule.add_mem
   · convert degree_compose _ _ (M.differential_mem x) (M.singleton_grade v) using 1
     rw [M.pathDegree_cons]; abel_nf
   apply Submodule.smul_mem
   convert degree_compose _ _ (M.singleton_grade (edge x)) ih using 1
   rw [M.pathDegree_edge, M.pathDegree_cons]; abel_nf

def twist (a b) : BasisDifferential U (Path Γ a b) :=
  ⟨M.pathDegree, M.pathDifferential, M.pathDifferential_mem⟩

abbrev d (a b : χ) : Module.End ℂ (PathModule Γ R a b) := (M.twist a b).boundary U.left

lemma d_single (p : Path Γ a b) (r : R) :
    M.d _ _ (single p r) = coeffAction _ U (M.pathDifferential p) r := by
 rw [d, BasisDifferential.boundary_single, show U.left.d r = 0 from M.scalars.d_zero r,
     Finsupp.single_zero, smul_zero, add_zero]
 rfl

lemma d_basis (p : Path Γ a b) : M.d _ _ (single p 1) = M.pathDifferential p :=
  BasisDifferential.boundary_basis ..

lemma d_edge (x : Γ a b) : M.d _ _ (single (edge x) 1) = M.differential x := by
  rw [M.d_basis, edge, pathDifferential]; simp [pathDifferential, compose_id]

lemma pathDifferential_append (x : Path Γ b c) (y : Path Γ a b) :
    M.pathDifferential (x⋗y) = compose (M.pathDifferential x) (single y 1) +
      sign ℂ (M.pathDegree x) • compose (single x 1) (M.pathDifferential y) := by
 induction x with
 | nil=> rw [id_compose]; simp [pathDifferential,pathDegree,Path.degree]; rfl
 | cons x v h=>
   change M.pathDifferential (.cons x (v⋗y)) = _
   nth_rw 1 [pathDifferential]
   rw [h, ←edge_compose x v, map_add, smul_add, map_smul, ←compose_assoc]
   conv_rhs => rw [pathDifferential]
   rw [map_add, map_smul]
   rw [LinearMap.add_apply, LinearMap.smul_apply, compose_assoc, compose_assoc, compose_single,
       one_mul, M.pathDegree_cons, sign_add, mul_smul, add_assoc, ←compose_assoc (M.differential x),
       compose_single, one_mul]

lemma leibniz_single (x : Path Γ b c) (r : R) (y : Path Γ a b) (s : R) :
   M.d _ _ (compose (single x r) (single y s)) = compose (M.d _ _ (single x r)) (single y s)+ sign ℂ
     (M.pathDegree x)• compose (single x r) (M.d _ _ (single y s)) := by
 rw [compose_single, M.d_single, M.pathDifferential_append, M.d_single, M.d_single]
 rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
 conv_rhs =>
   rw [show single y s = _ from ((coeffAction_single (U := U) (1 : R) s y).trans
         (by rw [one_mul])).symm,
       show single x r = _ from ((coeffAction_single (U := U) (1 : R) r x).trans
           (by rw [one_mul])).symm,
       compose_act, act_compose, compose_act, act_compose]
 apply congrArg₂ (· + ·) ?_ (congrArg _ ?_) <;> (ext p; simp only [coeffAction_apply, mul_assoc, mul_comm, mul_left_comm])

include M in
lemma sign_even {x : R} (e : x ≠ 0) {j} (k : x ∈ U.component j) : sign ℂ j = 1 := by
  by_contra h; rw [M.scalars.odd_eq_bot j h, Submodule.mem_bot] at k; exact e k

lemma leibniz {i} (x : PathModule Γ R b c) (h : x ∈ M.grading.component i)
    (y : PathModule Γ R a b) :
   M.d _ _ (compose x y) = compose (M.d _ _ x) y+ sign ℂ i • compose x (M.d _ _ y) := by

 apply U.toGrading.weightedFinsupp_induction M.pathDegree x h (p := fun x => M.d _ _ (compose x y) =
     compose (M.d _ _ x) y + sign ℂ i • compose x (M.d _ _ y))

 · simp
 · intro u r k
   by_cases e : r = 0
   · simp [e]
   have ei : sign ℂ i = sign ℂ (M.pathDegree u) := by
     conv_lhs => congr;skip; rw [← sub_add_cancel i (M.pathDegree u)]
     rw [sign_add, M.sign_even e k, one_mul]
   induction y using induction_linear with
   | zero=> simp
   | add x y h g=> simp only [map_add,smul_add,h,g]; abel
   | single=> rw [ei]; apply M.leibniz_single
 intro x _ y _ hu hv; simp only [map_add, LinearMap.add_apply, hu, hv, smul_add]; abel

lemma d_act (x : PathModule Γ R a b) (r : R) :
    M.d _ _ (coeffAction _ U x r) = coeffAction _ U (M.d _ _ x) r := by
 induction x using M.grading.induction with
 | A x y p q=> simp only [map_add,LinearMap.add_apply,p,q]
 | H i x h=>
   have e := M.twist a b |>.leibniz U.left h r
   simp only [show U.left.d r = 0 from M.scalars.d_zero r, map_zero, smul_zero, add_zero] at e
   exact e

structure SquareZero (M : GeneratorData U Γ) : Prop where
 d_differential {a b : χ} (x:Γ a b) : M.d _ _ (M.differential x) = 0

lemma d_sq_basis (P : M.SquareZero) (u : Path Γ a b) : M.d _ _ (M.d _ _ (single u 1)) = 0 := by
 induction u with
 | nil=> rw [M.d_basis,pathDifferential,map_zero]
 | @cons c b a x v ih=>
   rw [← edge_compose (R := R) x v, M.leibniz _ (M.singleton_grade (edge x)), map_add, map_smul, M.d_edge, M.leibniz _ (M.differential_mem x), M.leibniz _ (M.singleton_grade (edge x)), M.d_edge, P.d_differential, ih];
   rw [M.pathDegree_edge]
   simp [sign_add]

lemma d_sq (P : SquareZero M) (x : PathModule Γ R a b) : M.d _ _ (M.d _ _ x) = 0 := by
 induction x using induction_linear with
 | zero=> simp
 | add=>simp [*]
 | single i r=> rw [show single i r=coeffAction _ U (single i 1) r from by simp,M.d_act,M.d_act,M.d_sq_basis P,map_zero,LinearMap.zero_apply]

def homComplex (P : M.SquareZero) (a b : χ) : BasedModule U (Path Γ a b) := {
 M.twist a b with
 sq_zero:= fun x=> by change M.d _ _ (M.pathDifferential x)=0; rw [← M.d_basis]; exact M.d_sq P _ }

attribute [local implicit_reducible] Cochain.bundle

def dgCategory (P : M.SquareZero) : DGCategory := let C (a b : χ) := Cochain.bundle (M.homComplex P a b).free.toComplex;{
 Obj := χ
 homComplex := C
 comp a b c := {e := compose
                deg := fun {i j x y} hx hy => degree_compose _ _ hx hy
                diff := fun {_ x} => M.leibniz x }
 assoc' := fun z y x => compose_assoc z y x
 units := {
 u p := single (.nil p) 1
 deg p := by
   change single _ _ ∈ M.grading.component 0
   exact M.singleton_grade (Path.nil p)
 d p:=by change M.d _ _ _=0; rw [M.d_basis,pathDifferential]
 after _ _ := id_compose
 before _ _ := compose_id } }

def scalarAction (P : M.SquareZero) : ScalarAction U (M.dgCategory P) where
 act _ _ := coeffAction _ U
 unital a b x:= by apply Finsupp.ext; intro p; erw [coeffAction_apply]; exact mul_one _
 assoc a b x p q:=by apply Finsupp.ext; intro k; erw [coeffAction_apply,coeffAction_apply,coeffAction_apply]; exact mul_assoc ..
 degree_act _ _ {x i p j} h := (M.homComplex P _ _).free.act_mem h
 commute _ _ r x := (M.d_act x r).symm
 scalar_d_zero := M.scalars.d_zero
 even_scalars := M.scalars.odd_eq_bot
 act_comp _ _ _ y x p := act_compose y x p
 comp_act _ _ _ y x p := compose_act y x p

end GeneratorData

end

end OAI.CategoryTheory.BigradedDG.FreeCategory

/-! Pure word calculus. -/

namespace OAI.CategoryTheory.BigradedDG.FreeCategory

open OAI.Algebra.BigradedComplex OAI.Algebra.BigradedComplex.BasedModule Finsupp DGCat
noncomputable section

open BigradedDG FreeCategory
variable {R χ : Type} [CommRing R] [_root_.Algebra ℂ R] {U : DGAlgebra ℂ R} {Γ : χ→χ→Type}
  {a b c d : χ}

variable {C : DGCategory}
variable (S : ScalarAction U C)
variable {ϕ : χ → C.Obj}
variable (k : ∀ {a b}, Γ a b → C.homComplex (ϕ a) (ϕ b))
namespace GeneratorData

def evalPath : {a b : χ}→ Path Γ a b → C.homComplex (ϕ a) (ϕ b)
 | _,_,.nil _=> C.unit _
 | _,_,.cons x xs=> (C.comp _ _ _).e (k x) (evalPath xs)

lemma evalPath_edge (x : Γ a b) : evalPath @k (edge x) = k x := C.id_comp (k x)

lemma evalPath_append (u : Path Γ b c) (v : Path Γ a b) :
    evalPath @k (u⋗v) = (C.comp _ _ _).e (evalPath @k u) (evalPath @k v) := by
 induction u with
 | nil=> erw [C.comp_id]; rfl
 | cons x xs ih=>
   change evalPath @k (.cons x _) = _
   rw [evalPath, ih]
   exact C.assoc' ..

def evalHom (a b) : PathModule Γ R a b→ₗ[ℂ] C.homComplex (ϕ a) (ϕ b) :=
  BasedModule.lift (S.homAction _ _) (evalPath @k)

lemma evalHom_single (v : Path Γ a b) (r : R) :
    evalHom S @k a b (single v r) = (S.act _ _ (evalPath @k v)) r :=
  BasedModule.lift_single ..

@[simp] lemma evalHom_basis (v : Path Γ a b) : evalHom S @k a b (single v 1) = evalPath @k v :=
  (evalHom_single S @k v 1).trans (S.unital ..)

lemma evalHom_compose (u : PathModule Γ R b c) (v : PathModule Γ R a b) :
    evalHom S @k _ _ (compose u v) = (C.comp _ _ _).e (evalHom S @k _ _ u)
      (evalHom S @k _ _ v) := by
 induction u using induction_linear with
 | zero=> simp
 | add=>simp only [map_add,LinearMap.add_apply, *]
 | single u r=>
   induction v using induction_linear with
   | zero=> simp
   | add=>simp only [map_add, *]
   | single v s=> rw [compose_single,evalHom_single, evalHom_single, evalHom_single,S.act_comp,S.comp_act,S.assoc,mul_comm r,evalPath_append]

lemma evalHom_mem (M : GeneratorData U Γ) (ν : ∀ a b (x:Γ a b), k x ∈ (C.homComplex _ _).G
      (M.degree x)) {i} {x : PathModule Γ R a b} (h : x ∈ M.grading.component i) :
 evalHom S @k _ _ x ∈ (C.homComplex _ _).G i := by
 have e {a b} (u : Path Γ a b) : evalPath @k u∈ (C.homComplex _ _).G (M.pathDegree u) := by induction u with
 | nil=> exact C.unit_deg
 | cons=> exact (C.comp _ _ _).deg (ν _ _ _) ‹_›
 apply U.toGrading.weightedFinsupp_induction M.pathDegree x h (p := fun x => evalHom S @k _ _ x ∈
     (C.homComplex _ _).G i)
 · simp
 · intro j r h
   rw [evalHom_single]; convert S.degree_act _ _ (e j) h using 1; abel_nf
 intro x _ y _ h g; rw [map_add]; exact Submodule.add_mem _ h g

lemma evalHom_act (_M : GeneratorData U Γ) (x : PathModule Γ R a b) (r : R) :
    evalHom S @k _ _ (coeffAction _ U x r) = S.act _ _ (evalHom S @k _ _ x) r := by
 induction x using induction_linear with
 | zero=> simp
 | add=> simp only [map_add,LinearMap.add_apply, *]
 | single=> rw [coeffAction_single,evalHom_single,evalHom_single,S.assoc]

lemma evalHom_d (M : GeneratorData U Γ) (ν : ∀ a b (x:Γ a b), k x ∈ (C.homComplex _ _).G
      (M.degree x))
    (h : ∀ a b (x:Γ a b), evalHom S @k _ _ (M.differential x) = (C.homComplex _ _).d (k x))
      (x : PathModule Γ R a b) :
   evalHom S @k _ _ (M.d _ _ x) = (C.homComplex _ _).d (evalHom S @k _ _ x) := by
 have e {a b} (u : Path Γ a b) :
     evalHom S @k _ _ (M.pathDifferential u) = (C.homComplex _ _).d (evalPath @k u) := by
   induction u with
   | nil=> rw [pathDifferential,map_zero,evalPath,C.unit_closed]
   | cons x xs ih=>
     rw [pathDifferential, map_add, map_smul, evalHom_compose, evalHom_compose, evalHom_basis,
         evalHom_basis, evalPath_edge, ih, evalPath, h, (C.comp _ _ _).diff (ν _ _ _)]
 induction x using induction_linear with
 | zero=> simp
 | add=>simp only [map_add, *]
 | single=> rw [M.d_single,evalHom_act S @k M,e,evalHom_single,S.commute]

def liftFunctor (M : GeneratorData U Γ) (P : M.SquareZero) (ν : ∀ a b (x:Γ a b), k x ∈
      (C.homComplex _ _).G (M.degree x))
    (h : ∀ a b (x:Γ a b), evalHom S @k _ _ (M.differential x) = (C.homComplex _ _).d (k x)) :
    LinearFunctor (M.scalarAction P) S := {
   toFunctor := {
     obj := ϕ
     map _a _b := ⟨evalHom S @k _ _, fun _ _ => evalHom_mem S @k M ν, evalHom_d S @k M ν h⟩
     map_comp := fun {_a _b _c} => evalHom_compose S @k
     map_unit _ := evalHom_basis S @k _ }
   map_act _a _b p x := evalHom_act S @k M x p }

end GeneratorData

end

end OAI.CategoryTheory.BigradedDG.FreeCategory

/-! ## Lifting strict DG representations through surjective quasi-isomorphisms -/

namespace OAI.CategoryTheory.BigradedDG.FreeCategory

open OAI.Algebra.BigradedComplex Function Finsupp DGCat
noncomputable section

open BigradedDG FreeCategory

namespace Resolution
variable {R : Type} [CommRing R] [_root_.Algebra ℂ R] {U : DGAlgebra ℂ R}
variable {C : DGCategory} {a b c : C.Obj} (S : ScalarAction U C)

open FreeCategory GeneratorData

attribute [local implicit_reducible] GeneratorData.dgCategory

variable {X Y : Cochain} (f : Hom X Y) (h : Function.Surjective f) (q : f.QuasiIso)
include h
private lemma exists_graded_lift {i} {y : Y} (p : y ∈ Y.G i) : ∃ x ∈ X.G i, f x = y := by
 suffices w : ∀ x:X, f (X.cx.proj i x)=Y.cx.proj i (f x) by obtain ⟨x,rfl⟩:=h y; exact ⟨_,⟨_,rfl⟩,(w x).trans (Y.cx.mem_component.mp p)⟩
 intro x; induction x using X.cx.toGrading.induction with
 | A => simp [*]
 | H j x e =>
   by_cases v : i = j
   · subst j; rw [X.cx.mem_component.mp e]; exact (Y.cx.mem_component.mp (f.preservesDegree e)).symm
   rw [X.cx.proj_eq_zero_of_ne v e, CochainMap.map_zero]; exact (Y.cx.proj_eq_zero_of_ne v (f.preservesDegree e)).symm
-- Differential x lift W. sign adjust using cone shift lemma.
include q
lemma exists_lift_of_d {i} (dx : X) (y : Y) (g : dx ∈ X.cx.cycles (i+step)) (A : y ∈ Y.G i)
    (e : f dx = Y.d y) : ∃ x ∈ X.G i, f x = y ∧ X.d x = dx := by
 have k := (CochainMap.quasiIso_iff_acyclic_cone f).mp q i
 let v : X×Y := (-dx, y); have i' : v ∈ f.cone.cycles i := CochainMap.mem_cone_cycles f |>.mpr ⟨Submodule.neg_mem _ g, A, by dsimp only [v]; rw [CochainMap.map_neg, e]; simp⟩
 obtain ⟨x, H, w, J, k, r⟩ := CochainMap.mem_cone_boundaries f|>.mp (k i'); change -dx = -X.d x at k; change y = f x+ Y.d w at r
 obtain ⟨z, T, xz⟩ := exists_graded_lift f h J
 refine ⟨x+X.d z, (X.G i).add_mem H (X.cx.d_mem_component (by rw [sub_add_cancel]) T), ?_, ?_⟩
 · rw [CochainMap.map_add]; erw [f.commute_d, xz]; exact r.symm
 rw [map_add, X.dd, add_zero]; exact Eq.symm (neg_inj.mp k)

end Resolution

end

end OAI.CategoryTheory.BigradedDG.FreeCategory
