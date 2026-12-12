import OAI.CategoryTheory.DGCat.BimoduleHom

/-!
Strings of composable morphisms index generators for the layers of a bar resolution.
-/

namespace OAI.CategoryTheory.DGCat.BimoduleHom

open OAI.Algebra.BigradedComplex BigradedDG
open scoped BigOperators
noncomputable section

open _root_.OAI.CategoryTheory.DGCat.BimoduleHom.HomComplex BigradedDG.DoubleComplex ProductTotalization

namespace HomTotalization
variable {A B : Semicategory} (P : BarSystem A B) (Q R : Bimodule A B)

private def signedMap {X Y : Cochain} (n : ℕ) (f : Hom X Y) : Hom X Y where
 map := (-1 : ℂ)^n • f.map
 preservesDegree i x h := (Y.G _).smul_mem _ (f.preservesDegree h)
 comm x := by
   simp only [LinearMap.smul_apply, CochainMap.map_coe, map_smul, f.commute_d]

abbrev pullbackBoundary (n : ℕ) := precomp (P.boundary n) Q

private lemma signedMap_apply {X Y : Cochain} (n : ℕ) (f : Hom X Y) (x) :
    signedMap n f x = (-1 : ℂ)^n • f x := rfl

def homSystem : ProductTotalization where
 level n := space (P.level n) Q
 horizontal n := signedMap n (pullbackBoundary P Q n)
 horizontal_sq n x := by
   rw [signedMap_apply, signedMap_apply]
   rw [CochainMap.map_smul, show pullbackBoundary P Q n.succ (pullbackBoundary P Q n x) = 0 from ?_,
       smul_zero, smul_zero]
   apply HomComplex.ext_of_eval
   intro a b y
   rw [CochainMap.map_zero];change _ = 0
   rw [HomComplex.eval_precomp, HomComplex.comp_ev, HomComplex.eval_precomp, HomComplex.comp_ev,
       HomComplex.eval_ofChainMap, HomComplex.eval_ofChainMap, P.boundary_sq, map_zero]

lemma homSystem_boundary (n : ℕ) x :
    (homSystem P Q).horizontal n x = (-1 : ℂ)^n • pullbackBoundary P Q n x := rfl

lemma internalDegree_eq (i n) :
    ProductTotalization.internalDegree i n = i + DoubleComplex.degreeShift n := by
  ext <;> simp only [ProductTotalization.internalDegree, DoubleComplex.degreeShift] <;> simp [sub_eq_add_neg]

lemma sign_internalDegree (i j : Degree) (n : ℕ) :
    koszulSign (ProductTotalization.internalDegree i n) j = koszulSign i j *
      DoubleComplex.braid j n := by
 rw [internalDegree_eq, add_koszulSign]
 congr
 induction n with
 | zero => simp [koszulSign]
 | succ n ih =>
   rw [degreeShift_succ, sub_eq_add_neg, add_koszulSign, ih, braid_succ]; congr 1
   have k : sign ℂ j ≠ 0 := fun h => by
     have := Algebra.BigradedComplex.sign_sq (k := ℂ) j; rw [h, zero_mul] at this; exact zero_ne_one this
   rw [koszulSign, Prod.fst_neg, neg_mul, zpow_neg];change ((-1 : ℂ)^(step.1*j.1))⁻¹ = sign ℂ j
   rw [show step.1 = 1 from rfl, one_mul]
   apply mul_right_cancel₀ k
   change (sign ℂ j)⁻¹ * sign ℂ j = sign ℂ j * sign ℂ j
   rw [inv_mul_cancel₀ k, Algebra.BigradedComplex.sign_sq]

variable {P Q}

private def restrictLevel (n : ℕ) {i} (θ : GradedMap P.total Q i) :
    GradedMap (P.level n) Q (ProductTotalization.internalDegree i n) :=
  ⟨fun a b => ⟨(θ.val a b).val.comp (P.inclusion n), fun j x h => by
     rw [internalDegree_eq, add_right_comm, add_assoc]
     exact HomComplex.map_degree _ ((P.componentSystem a b).inc_G h)⟩,by
   constructor
   · intro a b c x y
     change (θ.val a c).val (P.inclusion n _) = _
     rw [←P.rightAction_inclusion, θ.right_natural]; rfl
   intro a b c x y j h
   change (θ.val a c).val (P.inclusion n _) = _

   have v := P.leftAction_inclusion n (a := a) h y
   have b' : DoubleComplex.braid j n ≠ 0 := fun h => by
     have k := DoubleComplex.braid_sq j n
     rw [h, zero_mul] at k; exact zero_ne_one k
   apply smul_right_injective _ b'
   dsimp only [LinearMap.comp_apply]
   rw [←map_smul, ←v, θ.left_natural _ _ _ _ _ h, sign_internalDegree, smul_smul, mul_left_comm,
       braid_sq]
   simp ⟩

@[simp] private lemma restrictLevel_apply (n : ℕ) {i} (θ : GradedMap P.total Q i) (a b x) :
    ((restrictLevel n θ).val a b).val x = (θ.val a b).val (P.inclusion n x) := rfl

private def restriction (i n) :
    GradedMap P.total Q i →ₗ[ℂ] GradedMap (P.level n) Q (ProductTotalization.internalDegree i
        n) where
 toFun := restrictLevel n
 map_add' _f _g := GradedMap.ext (fun _ _ _ => rfl)
 map_smul' _r _f := GradedMap.ext (fun _ _ _ => rfl)

private def gradedComparison (i) :
    GradedMap P.total Q i →ₗ[ℂ] (homSystem P Q).HomogeneousPart i where
 toFun f := ⟨fun n => braid i n • BimoduleHom.HomComplex.inclusion _ (restrictLevel n f), fun n => ((space _ _).G _).smul_mem _ (BimoduleHom.HomComplex.inclusion_degree _)⟩
 map_add' f g := by
   apply Subtype.ext; ext n; change braid i n • BimoduleHom.HomComplex.inclusion _ (restrictLevel n (f+g)) = _
   rw [show restrictLevel n _ = restrictLevel n f + restrictLevel n g from map_add (restriction ..) f g, map_add, smul_add]; rfl
 map_smul' r f := by
   apply Subtype.ext; ext n; change braid i n • BimoduleHom.HomComplex.inclusion _ (restrictLevel n (r • f)) = _
   rw [show restrictLevel n _ = r • restrictLevel n f from map_smul (restriction ..) r f, map_smul, smul_comm];rfl

def comparisonLinear (P : BarSystem A B) (Q : Bimodule A B) :
    space P.total Q →ₗ[ℂ] (homSystem P Q).toChain :=
  GradedSum.desc fun i => (ProductTotalization.inclusion _).comp (gradedComparison i)

lemma comparisonLinear_inclusion {i} (x : GradedMap P.total Q i) :
    comparisonLinear P Q (BimoduleHom.HomComplex.inclusion i x) = (homSystem P Q).inclusion
      (gradedComparison i x) :=
  GradedSum.desc_inclusion ..

lemma comparisonLinear_degree {i x} (h : x ∈ (space P.total Q).G i) :
    comparisonLinear P Q x ∈ (homSystem P Q).toChain.G i := by
 obtain ⟨x, rfl⟩ := exists_graded_map h; rw [comparisonLinear_inclusion]; apply ProductTotalization.inclusion_degree

theorem gradedComparison_diff {i} (θ : GradedMap P.total Q i) :
    (homSystem P Q).gradedDiff i (gradedComparison i θ) = gradedComparison (i+step)
      (boundary _ _ i θ) := by
 apply Subtype.ext
 ext n
 change (homSystem P Q).totalDiff _ n = _
 cases n with
 | zero =>
   rw [ProductTotalization.totalDiff_zero]
   change (space _ _).d (@DoubleComplex.braid i 0 • BimoduleHom.HomComplex.inclusion _
       (restrictLevel 0 θ)) = DoubleComplex.braid (i+step) 0 • BimoduleHom.HomComplex.inclusion _
     (restrictLevel 0 (boundary P.total Q i θ))
   rw [braid_zero, braid_zero, one_smul, one_smul, BimoduleHom.HomComplex.d_inclusion]
   apply HomComplex.ext_of_eval
   intro a d x
   rw [componentMap_inclusion, componentMap_inclusion, HomComplex.ev_inclusion,
       HomComplex.ev_inclusion]
   change (DGCat.HomComplex.boundary _ _ _ _).val x = (DGCat.HomComplex.boundary _ _ _ _).val
     (P.inclusion 0 x)
   rw [HomComplex.boundary_apply, HomComplex.boundary_apply]
   change (Q.C a d).d ((θ.val a d).val (P.inclusion 0 x)) - sign ℂ (internalDegree i 0) •
     (θ.val a d).val _ = _
   rw [internalDegree_zero]
   congr 2

   exact congr_arg _ ((P.componentSystem a d).d_base x).symm
 | succ n =>
   rw [totalDiff_succ]
   erw [homSystem_boundary P Q]
   change (-1 : ℂ)^n • pullbackBoundary P Q _ (braid i n • BimoduleHom.HomComplex.inclusion _
       (restrictLevel n θ)) +
     (-1 : ℂ)^n.succ • (space (P.level _) Q).d (braid i n.succ • BimoduleHom.HomComplex.inclusion _ (restrictLevel n.succ θ)) =
     braid (i+step) n.succ • BimoduleHom.HomComplex.inclusion _ (restrictLevel n.succ (boundary P.total Q i θ))
   rw [CochainMap.map_smul, map_smul, BimoduleHom.HomComplex.d_inclusion]
   apply HomComplex.ext_of_eval; intro a b x
   simp only [CochainMap.map_add, CochainMap.map_smul, map_add, LinearMap.add_apply,
       LinearMap.smul_apply, map_smul]

   erw [HomComplex.eval_precomp]
   rw [HomComplex.comp_ev, HomComplex.eval_ofChainMap, componentMap_inclusion,
       componentMap_inclusion, componentMap_inclusion, HomComplex.ev_inclusion,
       HomComplex.ev_inclusion, HomComplex.ev_inclusion]
   change _ + _ • _ • ((DGCat.HomComplex.boundary _ _ _ _).val x) =
     _ • ((DGCat.HomComplex.boundary _ _ _ (θ.val a b)).val (P.inclusion _ x))
   rw [HomComplex.boundary_apply, HomComplex.boundary_apply]
   simp only [restrictLevel_apply, show (P.total.C a b).d (P.inclusion n.succ x) =
       P.inclusion n ((P.boundary n).f a b x) + (-1 : ℂ)^n.succ • P.inclusion n.succ (((P.level _).C a b).d x)
       from DoubleComplex.d_succ .., map_add, map_smul, braid_raise,
       internalDegree_eq, sign_degreeShift, sign_add, smul_sub, smul_add, smul_smul]

   simp only [pow_succ, braid_succ]
   let z : ℂ := (-1 : ℂ)^n; let w : ℂ := braid i n
   rw [show w*sign ℂ i*(z* -1)* sign ℂ i=-(z*w) from Eq.trans (by ring : _ = -(z*w)*(sign ℂ i*sign ℂ i))
       (by rw [Algebra.BigradedComplex.sign_sq, mul_one]), show z* -1*(w*sign ℂ i) =
       w*sign ℂ i*(z* -1) from mul_comm .., show z* -1*(w*sign ℂ i*(sign ℂ i*(z* -1))) =
       w*sign ℂ i*(z* -1)*(sign ℂ i*(z* -1)) from by ring, neg_smul]
   abel

theorem comparisonLinear_diff (P : BarSystem A B) (Q : Bimodule A B) (x : space P.total Q) :
    (homSystem P Q).toChain.d (comparisonLinear P Q x) = comparisonLinear P Q
      ((space P.total Q).d x) := by
 induction x using BimoduleHom.HomComplex.induction with
 | zero => simp
 | add => simp only [map_add, *]
 | letter i f => rw [comparisonLinear_inclusion,BimoduleHom.HomComplex.d_inclusion,ProductTotalization.d_inclusion,comparisonLinear_inclusion,gradedComparison_diff]

def comparison (P : BarSystem A B) (Q : Bimodule A B) :
    Hom (space P.total Q) (homSystem P Q).toChain where
 map := comparisonLinear P Q
 preservesDegree _ _ := comparisonLinear_degree
 comm x := (comparisonLinear_diff P Q x).symm

lemma injective_gradedComparison (i) :
    Function.Injective (gradedComparison (P := P) (Q := Q) i) := by
 intro f g t
 apply GradedMap.ext; intro a b x
 induction x using BarSystem.induction P with
 | zero => simp
 | add => simp only [map_add, *]
 | inc n x =>
   have j :
       braid i n • BimoduleHom.HomComplex.inclusion _ (restrictLevel n f) =
         braid i n • BimoduleHom.HomComplex.inclusion _ (restrictLevel n g) :=
     congrFun (congrArg Subtype.val t) n
   have ne : braid i n ≠ 0 := fun h => by
     have t := DoubleComplex.braid_sq i n
     rw [h, zero_mul] at t; exact zero_ne_one t
   have w := (HomComplex.injective_inclusion _) (smul_right_injective _ ne j)
   exact congrArg (fun z : GradedMap ..=> (z.val a b).val x) w

private def assemble (i) (x : ∀ n, GradedMap (P.level n) Q
      (ProductTotalization.internalDegree i n)) :
    GradedMap P.total Q i := by
 let f a b : P.total.C a b →ₗ[ℂ] Q.C a b :=
   (P.componentSystem a b).caseL (fun n => ((x n).val a b).val)
 have e {a b} n (y : (P.level n).C a b) : f a b (P.inclusion n y) = ((x n).val a b).val y :=
   DoubleComplex.caseL_inc ..
 refine ⟨fun a b => ⟨f a b, fun j y hy => ?_⟩, ?_⟩
 ·
   have tool (d : P.total.C a b → Prop)
       (z : d 0)
       (c : ∀ x y, d x → d y → d (x+y))
       (l : ∀ n x, x ∈ ((P.level n).C a b).G (j-DoubleComplex.degreeShift n) → d (P.inclusion n x)) : d y := DoubleComplex.part (P.componentSystem a b) d z l c hy
   refine tool (fun y => f a b y ∈ (Q.C a b).G (i+j)) (by simp)
     (fun _ _ w v => by rw [map_add]; exact Submodule.add_mem ((Q.C a b).G (i+j)) w v) (fun n r h => ?_)
   erw [e]
   refine (show ProductTotalization.internalDegree i n+(j-DoubleComplex.degreeShift n) = i+j from by rw [internalDegree_eq]; abel) ▸ HomComplex.map_degree _ h
 constructor
 · intro a b c y z
   induction y using BarSystem.induction P with
   | zero =>
     simp
   | add u w p q => simp only [map_add,LinearMap.add_apply,p,q]
   | inc n y =>
     change f a c _ = (Q.rightAct ..).e (f b c _) z
     rw [P.rightAction_inclusion, e, e]; exact (x n).right_natural ..
 intro a b c q y j h
 induction y using BarSystem.induction P with
 | zero => simp
 | add u v p r=> simp only [map_add,p,r,smul_add]
 | inc n y =>
   change f a c _ = koszulSign i j • (Q.leftAct a b c).e q (f a b _)
   rw [P.leftAction_inclusion n h, map_smul, e, e, (x n).left_natural _ _ _ _ _ h, smul_smul,
       sign_internalDegree, mul_left_comm, DoubleComplex.braid_sq, mul_one]

lemma surjective_gradedComparison (i) :
    Function.Surjective (gradedComparison (P := P) (Q := Q) i) := by
 intro w
 have v (n) := w.property n
 choose θ h using fun n => HomComplex.exists_graded_map (v n)
 use assemble i (fun n => braid i n • θ n)
 apply Subtype.ext
 funext n
 change braid i n • BimoduleHom.HomComplex.inclusion (ProductTotalization.internalDegree i n)
   (restrictLevel n _) = _
 have e : ∀n, restrictLevel n (assemble i (fun n => braid i n • θ n)) = braid i n • θ n := by
   intro n; apply GradedMap.ext; intro a b x
   exact DoubleComplex.caseL_inc (R := Q.C a b) (P.componentSystem a b)
     (fun j => ((braid i j • θ j : GradedMap (P.level j) Q (internalDegree i j)).val a b).val) n x

 rw [e, map_smul, smul_smul, DoubleComplex.braid_sq, one_smul]; exact h _

theorem surjective_on_degree {i} {y : (homSystem P Q).toChain}
    (h : y ∈ (homSystem P Q).toChain.G i) :
    ∃ x ∈ (space P.total Q).G i, comparison P Q x = y := by
 obtain ⟨y, rfl⟩ := ProductTotalization.exists_homogeneous_rep _ h
 obtain ⟨x, rfl⟩ := surjective_gradedComparison i y
 exact ⟨BimoduleHom.HomComplex.inclusion _ x, BimoduleHom.HomComplex.inclusion_degree _,
     comparisonLinear_inclusion x⟩

theorem injective_on_degree {i} {x z : (space P.total Q)} (u : x ∈ (space P.total Q).G i)
    (v : z ∈ (space P.total Q).G i)
    (h : comparison P Q x = comparison P Q z) : x = z := by
 obtain ⟨x, rfl⟩ := HomComplex.exists_graded_map u
 obtain ⟨z, rfl⟩ := HomComplex.exists_graded_map v
 change comparisonLinear P Q (BimoduleHom.HomComplex.inclusion i x) = comparisonLinear P Q
   (BimoduleHom.HomComplex.inclusion i z) at h
 rw [comparisonLinear_inclusion, comparisonLinear_inclusion] at h
 exact congrArg (BimoduleHom.HomComplex.inclusion i) (injective_gradedComparison i
     (ProductTotalization.injective_inclusion _ h))

theorem quasi_comparison (P : BarSystem A B) (Q : Bimodule A B) : (comparison P Q).QuasiIso := by
 intro i
 let C := homSystem P Q
 constructor
 · apply ((comparison P Q).injective_iff i).2
   intro x h u; obtain ⟨y, hy, r⟩ := u
   obtain ⟨z, k, e⟩ := surjective_on_degree hy
   refine ⟨z, k, ?_⟩
   apply injective_on_degree (P := P) (Q := Q) ((space P.total Q).cx.d_mem_component (by simp) k)
     h.1
   rw [CochainMap.commute_d, e]; exact r
 apply ((comparison P Q).surjective_iff i).2
 intro y h
 obtain ⟨x, u, rfl⟩ := surjective_on_degree (P := P) (Q := Q) h.1
 refine ⟨x, ⟨u, ?_⟩, ?_⟩
 · apply injective_on_degree ((space P.total Q).cx.d_mem u)
     ((space P.total Q).cx.component _).zero_mem
   rw [CochainMap.commute_d, CochainMap.map_zero]; exact h.2
 simp

end HomTotalization

end

end OAI.CategoryTheory.DGCat.BimoduleHom

namespace OAI.CategoryTheory.DGCat.BimoduleHom

open OAI.Algebra.BigradedComplex BigradedDG
open BigradedDG.Cochain.GradedProduct
open scoped BigOperators
noncomputable section

open _root_.OAI.CategoryTheory.DGCat.BimoduleHom.HomComplex

variable {A B C : Semicategory} (P Q : Bimodule A B) {i : Degree}

structure Generators where
  Index : Type
  src : Index → A.Obj
  tgt : Index → B.Obj
  complex : Index → Cochain
  inclusion x : Hom (complex x) (P.C (src x) (tgt x))

namespace Generators
variable {P Q}
variable (F : Generators P)

def factor (Q : Bimodule A B) (x : F.Index) :=
 DGCat.HomComplex.space (F.complex x) (Q.C (F.src x) (F.tgt x))

/-- Restriction to the generators. -/
def restrictHom (x : F.Index) : Hom (space P Q) (F.factor Q x) :=
 (HomComplex.pre _ (F.inclusion x)).comp (HomComplex.componentMap ..)

@[simp] lemma restrictHom_apply {θ : GradedMap P Q i} (x : F.Index) (z : F.complex x) :
    (HomComplex.ev ..).e (restrictHom F x (BimoduleHom.HomComplex.inclusion _ θ)) z =
    (θ.val _ _).val (F.inclusion x z) := by unfold restrictHom;erw [CochainMap.comp_apply,HomComplex.ev_pre,componentMap_inclusion,HomComplex.ev_inclusion]

def restrictGraded (x : F.Index) (j : Degree) :
    GradedMap P Q j →ₗ[ℂ] HomComplex.HomogeneousMap (F.complex x) (Q.C (F.src x) (F.tgt x)) j where
 toFun θ := ⟨(θ.val _ _).val.comp (F.inclusion x).map, fun _i _x h => HomComplex.map_degree _ ((F.inclusion _).preservesDegree h)⟩
 map_add' _ _ := Subtype.ext rfl
 map_smul' _ _ := Subtype.ext rfl

@[simp] lemma restrictHom_inclusion (x) (θ : GradedMap P Q i) :
    F.restrictHom x (BimoduleHom.HomComplex.inclusion _ θ) = DGCat.HomComplex.inclusion i (restrictGraded F x i θ) :=
 HomComplex.ev_ext' (fun y => by rw [restrictHom_apply, HomComplex.ev_inclusion];rfl)

structure Free (Q : Bimodule A B) : Prop where

  unique : ∀ i, Function.Injective (LinearMap.pi (fun x : F.Index => restrictGraded F x i (Q := Q)))
  extendsEvery : ∀ i, Function.Surjective (LinearMap.pi (fun x : F.Index => restrictGraded F x i (Q := Q)))

def restrictAll (Q : Bimodule A B) : Hom (space P Q) (Cochain.GradedProduct.product (F.factor Q)) :=
  collect (fun x => restrictHom F x)

@[simp] lemma restrictAll_inclusion (θ : GradedMap P Q i) (x) :
    ev (F.factor Q) (F.restrictAll Q (BimoduleHom.HomComplex.inclusion i θ)) x = DGCat.HomComplex.inclusion _
      (restrictGraded F x i θ) :=
  restrictHom_inclusion ..

lemma injective_on_degree {Q} (h : Free F Q) {j} {z y : space P Q} (hz : z ∈ (space P Q).G j)
    (hy : y ∈ (space P Q).G j)
    (e : restrictAll F Q z = restrictAll F Q y) : z = y := by
 obtain ⟨z, rfl⟩ := exists_graded_map hz; obtain ⟨y, rfl⟩ := exists_graded_map hy
 apply congrArg
 apply h.unique j
 funext x
 apply GradedSum.injective_inclusion (A := HomComplex.HomogeneousMap (F.complex x)
     (Q.C (F.src x) (F.tgt x))) j
 exact ((F.restrictAll_inclusion z x).symm.trans ((congrArg (ev (F.factor Q) · x) e).trans
       (F.restrictAll_inclusion y x)))

lemma surjective_on_degree (Q : Bimodule A B) (h : Free F Q) {j}
    (z : Cochain.GradedProduct.product (F.factor Q))
    (hz : z ∈ (Cochain.GradedProduct.product (F.factor Q)).G j) : ∃ y ∈ (space P Q).G j,
      restrictAll F Q y = z := by
 choose t u using fun x => HomComplex.homogeneous_expansion (i := j)
      ((mem_deg (F.factor Q)).mp hz x)
 obtain ⟨y, b⟩ := h.extendsEvery j t
 refine ⟨_, inclusion_degree y, Cochain.GradedProduct.ext _ (fun x => ?_)⟩
 rw [F.restrictAll_inclusion]; exact congr_arg _ (congrFun b x) |>.trans (u x)

lemma quasi_restrictAll {Q} (h : Free F Q) : (F.restrictAll Q).QuasiIso := by
 let R := F.restrictAll Q

 intro i
 constructor
 · apply (R.injective_iff i).2
   intro x c u; obtain ⟨y, v, d⟩ := u
   obtain ⟨z, k, e⟩ := F.surjective_on_degree _ h y v
   refine ⟨z, k, ?_⟩
   apply F.injective_on_degree h ((space P Q).cx.d_mem_component (by simp) k) c.1
   rw [CochainMap.commute_d, e]; exact d
 apply (R.surjective_iff i).2
 intro y c
 obtain ⟨x, t, rfl⟩ := F.surjective_on_degree _ h y c.1
 refine ⟨x, ⟨t, F.injective_on_degree h ((space P Q).cx.d_mem t)
       ((space P Q).cx.component _).zero_mem ?_⟩, ?_⟩
 · rw [CochainMap.commute_d, CochainMap.map_zero]; exact c.2
 change F.restrictAll Q x - F.restrictAll Q x ∈ _; simp

end Generators

end

end OAI.CategoryTheory.DGCat.BimoduleHom

namespace OAI.CategoryTheory.DGCat.BimoduleHom

open OAI.Algebra.BigradedComplex BigradedDG
open scoped Classical
noncomputable section

namespace BarWords
variable {A B : DGCategory}

variable (A) in
inductive Path : ℕ → A.Obj → Type
 | base (b : A.Obj) : Path 0 b
 | cons {n : ℕ} (a b : A.Obj) (s : Path n a) : Path (n+1) b

namespace Path
variable {n : ℕ} {b : A.Obj}

def origin : {n : ℕ} → {b : A.Obj}→ Path A n b → A.Obj
 | _, _, base b => b
 | _, _, cons _a b h => h.origin

def tensor : {n : ℕ} → {b : A.Obj} → Path A n b → Cochain
 | _, _, base b => TensorUnit.scalarComplex
 | _, _, cons a b h => BigradedDG.tensor (A.homComplex a b) h.tensor

private def left_assoc {X Y Z U E : Cochain} (p : Pairing Y Z U) (q : Pairing X U E) :
    Pairing (BigradedDG.tensor X Y) Z E :=
  (product _ _).post <| ((Tensor.lift q).comp (Tensor.map X.id (Tensor.lift p))).comp (Tensor.assocIso ..).hom

@[simp] private lemma left_prod {X Y Z U E : Cochain} (p : Pairing Y Z U) (q : Pairing X U E)
    (x y z) :
   (left_assoc p q).e ((product X Y).e x y) z = q.e x (p.e y z) := rfl

variable {L : LeftModule A.toSemicategory}

def insertion (L : LeftModule A.toSemicategory) : {n : ℕ} → {b : A.Obj} → (s : Path A n b) →
    Pairing s.tensor (L.C s.origin) (L.T n b)
 | _, _, base b => TensorUnit.scalarAction _
 | _+1, _, cons a b h => left_assoc (insertion L h) (L.cons _ a b)

@[simp] lemma insertion_base (x : ℂ) (b : A.Obj) (y) :
   ((base b).insertion L).e x y = x • y := rfl

@[simp] lemma insertion_cons {a} (s : Path A n a) (b x u v) :
   ((cons a b s).insertion L).e ((product _ _).e x u) v = (L.cons _ _ _).e x
     ((s.insertion L).e u v) := left_prod ..

variable {Z : Type} [AddCommGroup Z] [Module ℂ Z]

abbrev Pairings (L : LeftModule A.toSemicategory) (n : ℕ) (b : A.Obj) (Z : Type) [AddCommGroup Z]
    [Module ℂ Z] :=
  ∀ s : Path A n b, s.tensor →ₗ[ℂ] L.C s.origin →ₗ[ℂ] Z

private def fixHead (f : Pairings L (n+1) b Z) (a : A.Obj) :
    A.homComplex a b →ₗ[ℂ] Pairings L n a Z where
 toFun x s := (f (.cons a b s)).comp ((product _ _).e x)
 map_add' x y := funext fun s => by
   erw [map_add, LinearMap.comp_add]; rfl
 map_smul' r x := funext fun s => by
   erw [map_smul, LinearMap.comp_smul];rfl

private def combine {g : ∀ a, Pairings L n a Z →ₗ[ℂ] L.T n a →ₗ[ℂ] Z} (f : Pairings L (n+1) b Z) :
    L.T (n+1) b →ₗ[ℂ] Z :=
  Coprod.casesL fun a => Tensor.linear ((g a).comp (fixHead f a))

@[simp] private lemma combine_cons {g : ∀ a, Pairings L n a Z →ₗ[ℂ] L.T n a →ₗ[ℂ] Z}
    (f : Pairings L (n+1) b Z) (a x y) :
   combine (g := g) f ((L.cons _ a b).e x y) = (g a) (fixHead f a x) y := by
   unfold combine
   change Coprod.casesL _ (Coprod.put (fun t => BigradedDG.tensor (A.homComplex t b) (L.T n t)) a
       ((product _ _).e x y)) = _
   rw [Coprod.casesL_put, Tensor.linear_prod]; rfl

private lemma exists_linear_combination (n : ℕ) {g : ∀ a, Pairings L n a Z →ₗ[ℂ] L.T n a →ₗ[ℂ] Z} :
 ∃ l : Pairings L (n+1) b Z →ₗ[ℂ] L.T (n+1) b →ₗ[ℂ] Z, ∀ f, l f = combine (g := g) f := by
 refine ⟨{ toFun := fun f => combine (g := g) f, map_add' := fun f f' => ?_, map_smul' := fun c f => ?_}, fun _ => rfl⟩
 · apply LinearMap.ext
   intro t
   induction t using L.cons_induction with
   | _zero => simp
   | _add _ _ i j => erw [map_add,map_add]; rw [i,j]
   | _cons a x y =>
     simp only [combine_cons, LinearMap.add_apply]
     rw [show fixHead (f+f') a x = fixHead f a x+fixHead f' a x from ?_, map_add]; rfl
     funext s; apply LinearMap.ext; intro z; rfl
 · apply LinearMap.ext
   intro t
   induction t using L.cons_induction with
   | _zero => simp
   | _add _ _ i j => erw [map_add,map_add]; rw [i,j]
   | _cons a x y =>
     change _ = c • combine (g := g) f _
     rw [combine_cons, combine_cons, show fixHead (c • f) a x = c•fixHead f a x from ?_, map_smul];rfl
     funext s; apply LinearMap.ext; intro z; rfl

def desc (L : LeftModule A.toSemicategory) : (n : ℕ) → (b : A.Obj) →
    Pairings L n b Z →ₗ[ℂ] (L.T n b →ₗ[ℂ] Z)
 | 0, b => {
   toFun := fun f => f (.base b) (1 : ℂ)
   map_add' _ _ := rfl
   map_smul' _ _ := rfl }
 | n+1, b => (exists_linear_combination n (g:=desc L n) (b:=b)).choose

@[simp] private lemma desc_cons (f : Pairings L (n+1) b Z) (a x y) :
    desc L _ b f ((L.cons _ a b).e x y) = desc L n a (fixHead f a x) y := by
 rw [desc, (exists_linear_combination n (g := desc L n) (b := b)).choose_spec, combine_cons]

lemma tensor_ind {a} (s : Path A n a) (b : A.Obj) {p : (cons a b s).tensor → Prop} (x)
    (zero : p 0) (add : ∀ u v, p u→p v→p (u+v)) (prod : ∀ u v,
        p ((product (A.homComplex a b) s.tensor).e u v)) : p x :=
 Tensor.induction (A.homComplex a b) s.tensor p zero prod add x

lemma desc_insertion (f : Pairings L n b Z) (s : Path A n b) (x y) :
    desc L n b f ((s.insertion L).e x y) = f s x y := by
 induction s with
 | base b =>
   erw [insertion_base];let r : ℂ := x
   change f (.base b) (_ : TensorUnit.scalarComplex) (r • y) = _
   rw [map_smul]
   have h : x=r • (show (base b).tensor from (1:ℂ)) := by change r=r*1;rw [mul_one]
   rw [h]
   rw [map_smul]; rfl
 | @cons n a b s ih =>
   induction x using tensor_ind s b with
   | zero => simp
   | add => simp_all only [map_add,LinearMap.add_apply]
   | prod u v => rw (transparency := .default) [insertion_cons, desc_cons, ih];rfl

@[elab_as_elim] theorem graded_induction {L : LeftModule A.toSemicategory} {d : Degree}
    (z : L.T n b) {P : L.T n b→Prop}
    (q : z ∈ (L.T n b).G d) (zero : P 0) (add : ∀ x y, P x→ P y→ P (x+y))
    (letter : ∀ (s : Path A n b) j k x, x ∈ s.tensor.G j→ ∀ y, y ∈ (L.C s.origin).G k→ j+k = d →
            P ((s.insertion L).e x y)) : P z := by
  induction n generalizing b d with
  | zero =>
    have t := letter (Path.base b) 0 d (1 : ℂ) (TensorUnit.mem_degree_zero _) z q (zero_add _)
    rw (transparency := .default) [insertion_base, one_smul] at t
    exact t
  | succ n ih =>

    refine TensorSum.part (d := d)
      (A := fun a : A.Obj => A.homComplex a b) (B := fun a => L.T n a)
      P zero ?_ add q
    intro a r s j x hx y hy
    change P ((L.cons n a b).e x y)
    refine ih (d := s) y (P := fun v => P ((L.cons n a b).e x v)) hy ?_ ?_ ?_
    · rwa [map_zero]
    · intro i l u g;rw [map_add]; exact add _ _ u g
    intro t i l z u e w k
    rw (transparency := .default) [← insertion_cons]
    apply letter (.cons a b t) (r+i) l
    · exact (product _ _).deg hx u
    · exact w
    rw [add_assoc, k, ←j]

@[elab_as_elim] theorem induction {L : LeftModule A.toSemicategory} (z : L.T n b) {P : L.T n b→Prop}
    (zero : P 0) (add : ∀ x y, P x→ P y→ P (x+y))
    (letter : ∀ (s : Path A n b) x y,
            P ((s.insertion L).e x y)) : P z := by
 induction z using (L.T n b).cx.toGrading.induction with
 | A u v k j=>exact add _ _ k j
 | H j x h=> exact graded_induction x h zero add (fun s _ _ x _ y _ _ => letter s x y)

end Path
end BarWords

end

end OAI.CategoryTheory.DGCat.BimoduleHom

namespace OAI.CategoryTheory.DGCat.BimoduleHom

open OAI.Algebra.BigradedComplex BigradedDG
noncomputable section

namespace BarWords
variable {A B : DGCategory} (F : DGFunctor A B)

open Path

variable {n : ℕ} {c b : A.Obj}

namespace KoszulSign
variable {j : Degree}
open LinearMap _root_.OAI.CategoryTheory.DGCat.BimoduleHom.HomComplex

variable {Q : Bimodule A.toSemicategory B.toSemicategory}

def signMap (X : Cochain) (i : Degree) : X →ₗ[ℂ] X :=
  X.cx.sumMaps fun j => koszulSign i j • LinearMap.id

lemma signMap_apply {i j} {C : Cochain} {x} (h : x ∈ C.G j) : signMap C i x = koszulSign i j • x :=
  C.cx.sumMaps_apply h _

lemma signMap_degree {X : Cochain} (i j) {x : X} (h : x ∈ X.G j) : signMap X i x ∈ X.G j := by
  rw [signMap_apply h]; exact (X.G _).smul_mem _ h

lemma signMap_comp {r a b : B.Obj} (i : Degree) (x : B.homComplex r a) {y} {j}
    (h : y ∈ (B.homComplex a b).G j) :
 signMap _ i ((B.comp r a b).e y x) = koszulSign i j • ((B.comp ..).e y (signMap _ i x)) := by
  induction x using (B.homComplex r a).cx.toGrading.induction with
  | A => simp only [map_add,smul_add, *]
  | H k x hx => rw [signMap_apply ((B.comp ..).deg h hx),koszulSign_add,signMap_apply hx,map_smul,smul_smul]

end KoszulSign

end BarWords

end

end OAI.CategoryTheory.DGCat.BimoduleHom

namespace OAI.CategoryTheory.DGCat.BimoduleHom

open OAI.Algebra.BigradedComplex BigradedDG
noncomputable section
open scoped BigOperators

namespace HomotopyProjective
open _root_.OAI.CategoryTheory.DGCat.BimoduleHom.HomComplex

variable {S : Semicategory} {T : Semicategory} {A B : DGCategory} {X Y : Cochain}

structure HProjective (P : Bimodule A.toSemicategory B.toSemicategory) : Prop where
  acyclic_hom (Q : Bimodule A.toSemicategory B.toSemicategory) : Q.Unital A.units B.units → (∀ i j, (Q.C i j).cx.Acyclic)→ (space P Q).cx.Acyclic

lemma acyclic_mapping_target (Y) (h : Cochain.cx Y|>.Acyclic) :
    ∀ X, (DGCat.HomComplex.space X Y).cx.Acyclic := by
  intro X i
  apply (Vanishing.vanishesAt_iff_of_quasi (HomComplex.post_quasi (W := X)
        (CohomologySection.quasi_sectionMap Y)) i).1

  intro x hx
  obtain ⟨x, rfl⟩ := HomComplex.homogeneous_expansion hx.1
  suffices H : x = 0 from (by
    simp only [H, map_zero]; exact ((DGCat.HomComplex.space _ _).cx.boundaries i).zero_mem)
  apply Subtype.ext; apply LinearMap.ext; intro z
  change x.val z = 0
  induction z using X.cx.toGrading.induction with
  | H j z hz=>
    let := Vanishing.vanishesAt_iff_subsingleton.mp (h (i+j))
    rw [← Y.includeDegree_extract (HomComplex.map_degree x hz), Subsingleton.elim
        (Y.extract (i+j) (x.val z)) 0, map_zero]
  | A a b i j=> rw [map_add,i,j,zero_add]

lemma acyclic_of_free (C : Bimodule S T) (u : Generators C)
    (Q : Bimodule S T) (f : u.Free Q)
    (empty : ∀ i j, (Q.C i j).cx.Acyclic) : (space C Q).cx.Acyclic := by
 intro i
 apply (Vanishing.vanishesAt_iff_of_quasi (u.quasi_restrictAll f) i).2
 intro x hx
 apply (Cochain.GradedProduct.boundaries _ i).2
 intro j
 have e := (Cochain.GradedProduct.coord (u.factor Q) j).maps_cycles hx
 exact acyclic_mapping_target _ (empty _ _) _ _ e

theorem hProjective_total (D : BarSystem A.toSemicategory B.toSemicategory)
    (h : ∀ n, HProjective (D.level n)) :
    HProjective D.total where
 acyclic_hom Q q u i := by
   apply (Vanishing.vanishesAt_iff_of_quasi (HomTotalization.quasi_comparison D Q) i).2
   intro x ⟨hx, v⟩
   obtain ⟨x, rfl⟩ := (HomTotalization.homSystem D Q).exists_homogeneous_rep hx
   apply (HomTotalization.homSystem D Q).exact_of_base
     ((HomTotalization.homSystem D Q).closed_inclusion_iff.1 v)
     ((h 0).acyclic_hom Q q u i _) (fun n => (h n.succ).acyclic_hom Q q u _)
   refine ⟨?_, (HomTotalization.homSystem ..).base_closed x ?_⟩
   · change x.val 0 ∈ ((HomTotalization.homSystem D Q).level 0).G i; simpa using x.property 0
   exact (HomTotalization.homSystem ..).closed_inclusion_iff.1 v

end HomotopyProjective

end

end OAI.CategoryTheory.DGCat.BimoduleHom
