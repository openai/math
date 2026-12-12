import OAI.CategoryTheory.BigradedDG.Bimodule
import OAI.CategoryTheory.DGCat.HomComplex

/-!
We form the complex of graded maps compatible with both module actions.
-/

namespace OAI.CategoryTheory.DGCat.BimoduleHom

noncomputable section
open OAI.Algebra.BigradedComplex BigradedDG

variable {A B D : Semicategory}
open BigradedDG.DoubleComplex

structure BarSystem (A B : Semicategory) where
 level : ℕ → Bimodule A B
 boundary : ∀ n, Bimodule.Map (level (n+1)) (level n)
 boundary_sq : ∀ n a b x, (boundary n).f a b ((boundary (n+1)).f a b x) = 0

namespace BarSystem
variable (P : BarSystem A B)

abbrev componentSystem (a : A.Obj) (b : B.Obj) : DoubleComplex :=
  ⟨fun n => (P.level n).C a b, fun n => (P.boundary n).f a b, fun n => P.boundary_sq n a b⟩

def leftAction (a i j) :
    DoubleComplex.Act (B.homComplex i j) (P.componentSystem a i) (P.componentSystem a j) :=
 ⟨fun n => (P.level n).leftAct a i j, fun n x y => (P.boundary n).left_natural a i j x y⟩

def rightAction (i j b) :
    DoubleComplex.EndAct (P.componentSystem j b) (P.componentSystem i b) (A.homComplex i j) :=
 ⟨fun n => (P.level n).rightAct i j b, fun n x y => ((P.boundary n).right_natural i j b x y).symm⟩

def total : Bimodule A B where
 C a b := (P.componentSystem a b).tot
 rightAct i j b := (P.rightAction i j b).onTot
 leftAct i j k := (P.leftAction i j k).total
 assocLeft := @fun a _ _ _ x y z => (P.leftAction _ _ _).compose (P.leftAction _ _ _) (P.leftAction _ _ _) _ (fun n x y z => (P.level n).assocLeft a x y z) x y z
 assocRight := @fun i j k b x y z => by
   induction x using (P.componentSystem k b).induction with
   | _zero => simp
   | _add => simp only [map_add,LinearMap.add_apply, *]
   | _inc n x =>
     rw [EndAct.onTot_inc, EndAct.onTot_inc, EndAct.onTot_inc]
     exact congrArg _ ((P.level n).assocRight b x y z)
 assoc' := @fun a b i j q t r => by
   induction t using (P.componentSystem j a).induction with
   | _zero => simp
   | _add => simp [*]
   | _inc n t =>
     induction q using (B.homComplex a b).cx.toGrading.induction with
     | A => simp [*]
     | H l q h =>
       rw [DoubleComplex.Act.use_total _ h, map_smul, LinearMap.smul_apply, EndAct.onTot_inc,
           EndAct.onTot_inc, DoubleComplex.Act.use_total _ h]
       exact congrArg (_ • ·) <| congrArg _ <| (P.level n).assoc' q t r

abbrev inclusion {a : A.Obj} {b : B.Obj} (n : ℕ) :
    (P.level n).C a b →ₗ[ℂ] P.total.C a b := (P.componentSystem a b).inc n

lemma leftAction_inclusion (n) {a i j q x} (hx : x ∈ (B.homComplex i j).G q) (y) :
    (P.total.leftAct a i j).e x (P.inclusion n y) = braid q n • P.inclusion n
      (((P.level n).leftAct a i j).e x y) :=
  DoubleComplex.Act.use_total _ hx ..

lemma rightAction_inclusion (n) {a i j} x y :
    (P.total.rightAct i j a).e (P.inclusion n x) y = P.inclusion n
      (((P.level n).rightAct i j a).e x y) :=
   EndAct.onTot_inc ..

@[elab_as_elim]
lemma induction {i j} (x : P.total.C i j) {R : (P.total.C i j)→Prop} (zero : R 0)
    (add : ∀ x y, R x → R y → R (x+y)) (inc : ∀ n x, R (P.inclusion n x)) : R x :=
  (P.componentSystem i j).induction _ zero inc add x

end BarSystem
namespace BarComposition
variable (P : Bimodule A B) (Q : Bimodule B D)
local notation "K" => P.barData Q

private theorem inc_inj (n) (a d) : Function.Injective ((K a d).inc n) :=
 Function.LeftInverse.injective (show Function.LeftInverse (((K a d).lengthComplex.get n) :
       (K a d).bar → _)
    ((K a d).inc n) from fun _ => DoubleComplex.get_same ..)

private theorem braid_ne (i n) : braid i n ≠ 0 := fun h => by
 have g := braid_sq i n
 rw [h, zero_mul] at g
 exact zero_ne_one g

def layer (n : ℕ) : Bimodule A D where
 C i j := (K i j).layer n
 rightAct i j a := (P.terminalAct i j).carrier (Q.right a) n
 leftAct i j k := (Q.initialAct j k).carrier (P.left i) n
 assocRight := @fun i j k b x y z => by
    apply inc_inj P Q n i b
    rw [← LeftModule.TerminalAction.total_inc (Q.right b), ← LeftModule.TerminalAction.total_inc,
        ← LeftModule.TerminalAction.total_inc]
    exact (P.barCompose Q).assocRight b ((K k b).inc n x) y z
 assocLeft := @fun a i j k x y z => by
    induction x using (D.homComplex j k).cx.toGrading.induction with
    | A => simp [*]
    | H r x hx =>
      induction y using (D.homComplex i j).cx.toGrading.induction with
      | A => simp [*]
      | H s y hy =>
        apply inc_inj P Q n a k
        apply smul_right_injective _ (braid_ne (r+s) n)
        change braid .. • _ = braid .. • _
        nth_rw 1 [braid_add, mul_comm (braid r n), mul_smul]
        rw [←RightModule.InitialAction.total_inc _ (P.left a) _ hx]
        rw [←map_smul ((RightModule.InitialAction.total _ _).e x),
            ← RightModule.InitialAction.total_inc _ (P.left a) _ hy,
          ←RightModule.InitialAction.total_inc _ (P.left a) _ ((D.comp i j k).deg hx hy)]
        exact (P.barCompose Q).assocLeft a x y ((K a i).inc n z)
 assoc' := @fun a b i j q x p => by
   induction q using (D.homComplex a b).cx.toGrading.induction with
   | A => simp [*]
   | H r q hq =>
     apply inc_inj P Q n i b; apply smul_right_injective _ (braid_ne r n)
     change braid .. • _ = braid .. • _
     rw [← RightModule.InitialAction.total_inc _ (P.left i) _ hq,
         ← LeftModule.TerminalAction.total_inc,
       ← LeftModule.TerminalAction.total_inc, ←LinearMap.smul_apply, ←map_smul,
       ← RightModule.InitialAction.total_inc _ (P.left j) _ hq]
     exact (P.barCompose Q).assoc' q ((K j a).inc n x) p

def system : BarSystem A D where
 level := layer P Q
 boundary n :=
   { f := fun i j => (K i j).faceSum n
     left_natural := fun a i j x z => ((Q.initialAct i j).staged (P.left a)).horz n x z
     right_natural := fun i j b z x => ((P.terminalAct i j).staged (Q.right b)).horiz n z x |>.symm }
 boundary_sq n a b x := by apply (K a b).lengthComplex.bd_bd

end BarComposition

end

end OAI.CategoryTheory.DGCat.BimoduleHom

namespace OAI.CategoryTheory.DGCat.BimoduleHom.HomComplex

open OAI.Algebra.BigradedComplex BigradedDG
noncomputable section

open DGCat.HomComplex
variable {A B C : Semicategory} {P Q R U : Bimodule A B} {i j : Degree}

private abbrev components (P Q : Bimodule A B) (i) := ∀ a b, HomogeneousMap (P.C a b) (Q.C a b) i

def naturalSubmodule (P Q : Bimodule A B) (i : Degree) : Submodule ℂ (components P Q i) where
 carrier := { θ | (∀ a b c x y, (θ _ _).val ((P.rightAct a b c).e x y) =
      (Q.rightAct a b c).e ((θ _ _).val x) y) ∧
   ∀ a b c (x : B.homComplex b c) y j, x ∈ (B.homComplex b c).G j → (θ _ _).val ((P.leftAct a b c).e x y) =
      koszulSign i j • (Q.leftAct a b c).e x ((θ _ _).val y) }
 zero_mem' := ⟨fun a b c x y => by
    change (0 : (P.C a c) →ₗ[ℂ] Q.C a c) _ = (Q.rightAct a b c).e 0 y
    rw [LinearMap.zero_apply, map_zero]; rfl, fun _ _ _ _ _ _ _ => by
    simp only [Pi.zero_apply, Submodule.coe_zero, LinearMap.zero_apply, map_zero, smul_zero]⟩
 add_mem' := by
    intro f g u v; constructor
    · intro a b c x y
      change (f a c).val _+(g a c).val _ = _
      rw [u.1, v.1]
      exact (DFunLike.congr_fun (map_add (Q.rightAct a b c).e _ _) y).symm
    · intro a b c x y j h
      change (f a c).val _+(g a c).val _ = _
      rw [u.2 _ _ _ _ _ _ h, v.2 _ _ _ _ _ _ h, ← smul_add, ← map_add]
      rfl
 smul_mem' := by
    intro r f u;constructor
    · intro a b c x y
      change r • ((f a c).val _) = _
      rw [u.1]; exact (DFunLike.congr_fun (map_smul (Q.rightAct a b c).e r _) y).symm
    · intro a b c x y j h
      change r • ((f a c).val _) = _
      rw [u.2 _ _ _ _ _ _ h, smul_comm, ←map_smul]; rfl

abbrev GradedMap (P Q : Bimodule A B) (i : Degree) : Type := ↑(naturalSubmodule P Q i)

theorem GradedMap.right_natural (θ : GradedMap P Q i) (a b c x y) :
 (θ.val a c).val ((P.rightAct a b c).e x y) = (Q.rightAct a b c).e ((θ.val b c).val x) y :=
   θ.property.1 ..

theorem GradedMap.left_natural (θ : GradedMap P Q i) (a b c x y) {j}
    (h : x ∈ (B.homComplex b c).G j) :
 (θ.val a c).val ((P.leftAct a b c).e x y) = koszulSign i j • (Q.leftAct a b c).e x
   ((θ.val a b).val y) := θ.property.2 a b c x y j h

theorem GradedMap.ext {θ φ : GradedMap P Q i} (e : ∀ a b y, (θ.val a b).val y = (φ.val a b).val y) :
    θ = φ :=
 Subtype.ext (funext fun a => funext fun b => Subtype.ext (LinearMap.ext (e a b)))

private lemma boundary_natural (θ : GradedMap P Q i) :
    (fun a b => DGCat.HomComplex.boundary _ _ i (θ.val a b)) ∈ naturalSubmodule P Q (i+step) := by
 constructor
 · intro a b c x y
   induction x using (P.C b c).cx.toGrading.induction with
   | H j x h=>
      rw [boundary_apply, boundary_apply, θ.right_natural, (P.rightAct ..).diff h,
          (Q.rightAct ..).diff (map_degree _ h), map_add, map_smul, θ.right_natural,
          θ.right_natural]
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, sign_add, smul_add,
          smul_smul]
      abel
   | A x y h k=> simp only [map_add,LinearMap.add_apply,h,k]
 · intro a b c x y j h
   change (DGCat.HomComplex.boundary _ _ _ (_) : HomogeneousMap _ _ _).val _ = _
   rw [boundary_apply, boundary_apply, θ.left_natural _ _ _ _ _ h, map_smul, (P.leftAct ..).diff h,
       (Q.leftAct ..).diff h, map_add, map_smul, θ.left_natural _ _ _ _ _
       ((B.homComplex ..).cx.d_mem h), θ.left_natural _ _ _ _ _ h]
   simp only [map_sub, map_smul, koszulSign_add, add_koszulSign, koszulSign_step, step_koszulSign]

   simp only [smul_add, smul_sub, smul_smul, Cochain.d]
   rw [mul_left_comm (sign ℂ i), sign_sq, mul_one]
   rw [show sign ℂ i*(sign ℂ j*koszulSign i j) = koszulSign i j* sign ℂ j* sign ℂ i by ac_rfl]
   abel

def boundary (P Q : Bimodule A B) (i : Degree) : GradedMap P Q i →ₗ[ℂ] GradedMap P Q (i+step) where
 toFun θ := ⟨_, boundary_natural θ⟩
 map_add' _ _ := Subtype.ext (funext fun _ => funext fun _ => map_add _ _ _)
 map_smul' r f := Subtype.ext (funext fun a => funext fun b => map_smul (DGCat.HomComplex.boundary (P.C a b) (Q.C a b) i) r (f.val a b))

def space (P Q : Bimodule A B) : Cochain :=
  GradedSum.chain (GradedMap P Q) (BimoduleHom.HomComplex.boundary P Q)
  (@fun _i θ => Subtype.ext (funext fun a => funext fun b => boundary_sq (θ.val a b)))

abbrev inclusion (i) : GradedMap P Q i →ₗ[ℂ] BimoduleHom.HomComplex.space P Q :=
  GradedSum.inclusion i

lemma inclusion_degree (θ : GradedMap P Q i) :
    BimoduleHom.HomComplex.inclusion i θ ∈ (BimoduleHom.HomComplex.space P Q).G i :=
  GradedSum.inclusion_degree ..

lemma exists_graded_map {θ} (h : θ ∈ (BimoduleHom.HomComplex.space P Q).G i) :
    ∃ f : GradedMap P Q i, BimoduleHom.HomComplex.inclusion i f = θ := by
 change θ ∈ (GradedSum.grading (GradedMap P Q)).grading.component _ at h
 rw [GradedSum.degree_eq_range] at h;exact h

lemma injective_inclusion (i) :
    Function.Injective (BimoduleHom.HomComplex.inclusion (P := P) (Q := Q) i) :=
  GradedSum.injective_inclusion i

lemma d_inclusion (θ : GradedMap P Q i) :
    (BimoduleHom.HomComplex.space P Q).d (BimoduleHom.HomComplex.inclusion i θ) =
      BimoduleHom.HomComplex.inclusion _ (BimoduleHom.HomComplex.boundary P Q i θ) :=
  GradedSum.delta_inclusion ..

@[elab_as_elim]
lemma induction {P Q : Bimodule A B} (t : BimoduleHom.HomComplex.space P Q) {p : _ → Prop}
    (zero : p 0) (letter : ∀ i f, p (BimoduleHom.HomComplex.inclusion i f))
    (add : ∀ a b, p a→ p b→ p (a+b)) :
    p t :=
  GradedSum.induction (p := p) (A := GradedMap P Q) t zero letter add

def component (x y) : GradedMap P Q i →ₗ[ℂ] HomogeneousMap (P.C x y) (Q.C x y) i where
 toFun θ := θ.val x y
 map_add' _ _ := rfl
 map_smul' _ _ := rfl

def evalLinear (P Q : Bimodule A B) (a b) :
    BimoduleHom.HomComplex.space P Q →ₗ[ℂ] DGCat.HomComplex.space (P.C a b) (Q.C a b) :=
 GradedSum.desc fun i => (DGCat.HomComplex.inclusion i).comp (component a b)

@[simp] lemma evalLinear_inclusion (θ : GradedMap P Q i) (a b) :
    evalLinear P Q a b (BimoduleHom.HomComplex.inclusion i θ) = DGCat.HomComplex.inclusion _
      (θ.val a b) :=
  GradedSum.desc_inclusion ..

def componentMap (P Q : Bimodule A B) (a b) :
    Hom (BimoduleHom.HomComplex.space P Q) (DGCat.HomComplex.space (P.C a b) (Q.C a b)) where
 map := evalLinear P Q a b
 preservesDegree := by intro i z h; obtain ⟨z,rfl⟩:=exists_graded_map h; rw [evalLinear_inclusion]; exact DGCat.HomComplex.inclusion_degree _
 comm z := by
   induction z using BimoduleHom.HomComplex.induction with
   | add => simp only [map_add, *]
   | zero => simp
   | letter i f =>
     change evalLinear P Q a b ((BimoduleHom.HomComplex.space P Q).d _) =
       (DGCat.HomComplex.space (P.C a b) (Q.C a b)).d _
     rw [BimoduleHom.HomComplex.d_inclusion, evalLinear_inclusion, evalLinear_inclusion, DGCat.HomComplex.d_inclusion]; rfl

@[simp] lemma componentMap_inclusion {i} (θ : GradedMap P Q i) (a b) :
    componentMap _ _ a b (BimoduleHom.HomComplex.inclusion i θ) = DGCat.HomComplex.inclusion _
      (θ.val a b) :=
  evalLinear_inclusion ..

lemma eval_ext {θ ρ : BimoduleHom.HomComplex.space P Q} (h : ∀ a b, componentMap _ _ a b θ =
      componentMap _ _ a b ρ) :
    θ = ρ := by
 apply sub_eq_zero.mp
 refine (BimoduleHom.HomComplex.space P Q).cx.induction_proj (·=0) rfl
   (fun _ _ a b => (a ▸ b ▸ add_zero _)) _ (fun i => ?_)
 rw [map_sub, sub_eq_zero]
 obtain ⟨t, e⟩ :=
   exists_graded_map ((BimoduleHom.HomComplex.space P Q).cx.mem_component.mpr
       ((BimoduleHom.HomComplex.space P Q).cx.proj_idempotent i θ))
 obtain ⟨r, f⟩ :=
   exists_graded_map ((BimoduleHom.HomComplex.space P Q).cx.mem_component.mpr
       ((BimoduleHom.HomComplex.space P Q).cx.proj_idempotent i ρ))
 rw [←e, ←f]
 apply congrArg
 apply GradedMap.ext
 intro a b y
 have m :
     componentMap P Q a b (BimoduleHom.HomComplex.inclusion i t) = componentMap P Q a b
       (BimoduleHom.HomComplex.inclusion i r) := by
   rw [e, f, hom_proj, hom_proj, h]
 rw [componentMap_inclusion, componentMap_inclusion] at m; simpa only [ev_inclusion] using congrArg (fun x : DGCat.HomComplex.space (P.C a b) (Q.C a b) => (HomComplex.ev ..).e x y) m

open LinearMap

def gradedComp (i j : Degree) : GradedMap Q R i →ₗ[ℂ] GradedMap P Q j →ₗ[ℂ] GradedMap P R (i+j) :=
 LinearMap.mk₂ ℂ (fun (φ : GradedMap Q R i) (θ : GradedMap P Q j) =>
   ⟨fun a b => DGCat.HomComplex.gradedComp _ _ _ _ _ (φ.val a b) (θ.val a b), by
     constructor
     · intro a b c x y
       change ((φ.val a c).val ((θ.val a c).val ((P.rightAct a b c).e x y))) = _
       rw [θ.right_natural, φ.right_natural]; rfl
     intro a b c x y t v
     change ((φ.val a c).val ((θ.val a c).val ((P.leftAct a b c).e x y))) = _
     rw [θ.left_natural _ _ _ _ _ v, map_smul, φ.left_natural _ _ _ _ _ v, smul_smul, add_koszulSign, mul_comm (koszulSign j t)];rfl ⟩)
   (fun φ ψ θ => Subtype.ext <| funext fun a=> funext fun b=>
     DFunLike.congr_fun (map_add (DGCat.HomComplex.gradedComp (P.C a b) (Q.C a b) (R.C a b) i j) (φ.val a b) (ψ.val a b)) (θ.val a b))
   (fun r φ θ => Subtype.ext <| funext fun a=> funext fun b=>
     DFunLike.congr_fun (map_smul (DGCat.HomComplex.gradedComp (P.C a b) (Q.C a b) (R.C a b) i j) r (φ.val a b)) (θ.val a b))
   (fun φ θ ψ => Subtype.ext <| funext fun a=> funext fun b=>
     map_add (DGCat.HomComplex.gradedComp (P.C a b) (Q.C a b) (R.C a b) i j (φ.val a b)) (θ.val a b) (ψ.val a b))
   (fun r φ θ => Subtype.ext <| funext fun a=> funext fun b=>
     map_smul (DGCat.HomComplex.gradedComp (P.C a b) (Q.C a b) (R.C a b) i j (φ.val a b)) r (θ.val a b))

def compGradedRight (j) :
    BimoduleHom.HomComplex.space Q R →ₗ[ℂ] GradedMap P Q j →ₗ[ℂ] BimoduleHom.HomComplex.space P R :=
 GradedSum.desc fun i => (((BimoduleHom.HomComplex.gradedComp i j).flip).compr₂
     (BimoduleHom.HomComplex.inclusion _)).flip

def compose :
    BimoduleHom.HomComplex.space Q R →ₗ[ℂ] BimoduleHom.HomComplex.space P Q →ₗ[ℂ]
      BimoduleHom.HomComplex.space P R :=
 LinearMap.flip (GradedSum.desc fun j => (BimoduleHom.HomComplex.compGradedRight j).flip)

private def desc {Z : Type} [AddCommGroup Z] [Module ℂ Z]
    (f : ∀ i, GradedMap P Q i →ₗ[ℂ] Z) : BimoduleHom.HomComplex.space P Q →ₗ[ℂ] Z :=
      GradedSum.desc f

@[simp] private lemma desc_inclusion {Z : Type} [AddCommGroup Z] [Module ℂ Z]
    (f : ∀ i, GradedMap P Q i →ₗ[ℂ] Z) (θ : GradedMap P Q i) :
      desc f (BimoduleHom.HomComplex.inclusion i θ) = f i θ := GradedSum.desc_inclusion ..

private lemma compGradedRight_inclusion (φ : GradedMap Q R i) :
    BimoduleHom.HomComplex.compGradedRight j (P := P) (BimoduleHom.HomComplex.inclusion i φ) =
      (BimoduleHom.HomComplex.inclusion _).comp (BimoduleHom.HomComplex.gradedComp i j φ) := by
  change desc (fun i => (((BimoduleHom.HomComplex.gradedComp i j).flip).compr₂
        (BimoduleHom.HomComplex.inclusion _)).flip) (BimoduleHom.HomComplex.inclusion i φ) = _
  rw [desc_inclusion]; rfl

@[simp] lemma compose_inclusion (φ : GradedMap Q R i) (θ : GradedMap P Q j) :
    compose (BimoduleHom.HomComplex.inclusion i φ) (BimoduleHom.HomComplex.inclusion j θ) =
      BimoduleHom.HomComplex.inclusion _ (BimoduleHom.HomComplex.gradedComp i j φ θ) := by
  change LinearMap.flip (desc (P := P) (Q := Q) fun j => (BimoduleHom.HomComplex.compGradedRight
        (R := R) j).flip) (BimoduleHom.HomComplex.inclusion i φ)
    (BimoduleHom.HomComplex.inclusion j θ) = _
  rw [LinearMap.flip_apply]
  rw [desc_inclusion]
  erw [LinearMap.flip_apply, compGradedRight_inclusion]; rfl

@[simp] lemma eval_compose {θ : BimoduleHom.HomComplex.space P Q}
    {φ : BimoduleHom.HomComplex.space Q R} (x y) :
 componentMap P R x y (compose φ θ) = (DGCat.HomComplex.comp _ _ _).e (componentMap Q R x y φ)
   (componentMap P Q x y θ) := by
 induction θ using BimoduleHom.HomComplex.induction with
 | zero => simp
 | add => simp [*]
 | letter j θ =>
   induction φ using BimoduleHom.HomComplex.induction with
   | zero => simp
   | add => simp [*]
   | letter => rw [compose_inclusion,componentMap_inclusion,componentMap_inclusion,componentMap_inclusion];exact (HomComplex.compLinear_inclusion ..).symm

def comp (P Q R : Bimodule A B) :
    Pairing (BimoduleHom.HomComplex.space Q R) (BimoduleHom.HomComplex.space P Q)
      (BimoduleHom.HomComplex.space P R) where
 e := compose
 deg _ _ _ _ h u := by
   obtain ⟨x, rfl⟩ := exists_graded_map h; obtain ⟨y, rfl⟩ := exists_graded_map u
   rw [compose_inclusion];apply BimoduleHom.HomComplex.inclusion_degree
 diff i x h y := by
   apply eval_ext
   intro a b
   rw [CochainMap.map_add, CochainMap.map_smul, CochainMap.commute_d]
   simp only [eval_compose]
   erw [(DGCat.HomComplex.comp (P.C a b) (Q.C a b) (R.C a b)).diff
       ((componentMap Q R a b).preservesDegree h) ((componentMap P Q a b) y)]
   erw [CochainMap.commute_d, CochainMap.commute_d]; rfl

/-- A map of bimodules defines a degree-zero cocycle. -/
def gradedOfMap (f : Bimodule.Map P Q) : GradedMap P Q 0 :=
 ⟨fun a b => ⟨(f.f a b).map, fun i x h => by rw [zero_add];exact (f.f a b).preservesDegree h⟩, by
     constructor
     · exact f.right_natural
     intro a b c x y j h
     change f.f a c _ = _
     rw [f.left_natural, koszulSign_comm]
     simp [koszulSign]⟩

def ofMap (f : Bimodule.Map P Q) : BimoduleHom.HomComplex.space P Q :=
  BimoduleHom.HomComplex.inclusion 0 (gradedOfMap f)

lemma ofMap_degree (f : Bimodule.Map P Q) : ofMap f ∈ (BimoduleHom.HomComplex.space P Q).G 0 :=
  BimoduleHom.HomComplex.inclusion_degree _

@[simp] lemma eval_ofMap (f : Bimodule.Map P Q) (a b) :
    componentMap _ _ a b (ofMap f) = HomComplex.ofChainMap (f.f a b) :=
  componentMap_inclusion ..

lemma ofMap_closed (f : Bimodule.Map P Q) : (BimoduleHom.HomComplex.space P Q).d (ofMap f) = 0 := by
  apply eval_ext;intro a b
  erw [CochainMap.commute_d, eval_ofMap f a b, CochainMap.map_zero]
  exact HomComplex.ofChainMap_closed ..

def idMap (P : Bimodule A B) : Bimodule.Map P P :=
  ⟨fun a b => (P.C a b).id, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩

lemma idMap_comp (f : BimoduleHom.HomComplex.space P Q) : compose (ofMap (idMap Q)) f = f :=
  eval_ext (fun a b => by
  rw [eval_compose, eval_ofMap]; apply HomComplex.comp_unit)

lemma comp_idMap (f : BimoduleHom.HomComplex.space P Q) : compose f (ofMap (idMap P)) = f :=
  eval_ext (fun a b => by
  rw [eval_compose, eval_ofMap]; apply HomComplex.unit_comp)

/-- Pullback and pushforward on Hochschild coefficients. -/
def precomp (f : Bimodule.Map P Q) (R : Bimodule A B) :
    Hom (BimoduleHom.HomComplex.space Q R) (BimoduleHom.HomComplex.space P R) :=
  HomComplex.fixRightCycle (BimoduleHom.HomComplex.comp ..) (ofMap_degree f) (ofMap_closed f)

def postcomp (P : Bimodule A B) (f : Bimodule.Map Q R) :
    Hom (BimoduleHom.HomComplex.space P Q) (BimoduleHom.HomComplex.space P R) :=
  HomComplex.fixLeftCycle (BimoduleHom.HomComplex.comp ..) (ofMap_degree f) (ofMap_closed f)

lemma eval_precomp (f : Bimodule.Map P Q) (θ : BimoduleHom.HomComplex.space Q R) (a b) :
    componentMap P R a b (precomp f R θ) = (DGCat.HomComplex.comp ..).e (componentMap Q R a b θ)
      (HomComplex.ofChainMap (f.f a b)) := by
  change componentMap P R a b (compose θ (ofMap f)) = _; rw [eval_compose, eval_ofMap]

lemma eval_postcomp (f : Bimodule.Map Q R) (θ : BimoduleHom.HomComplex.space P Q) (a b) :
    componentMap P R a b (postcomp P f θ) = (DGCat.HomComplex.comp ..).e
      (HomComplex.ofChainMap (f.f a b)) (componentMap P Q a b θ) := by
  change componentMap _ _ a b (compose _ θ) = _; rw [eval_compose, eval_ofMap]

lemma ext_of_eval {θ φ : BimoduleHom.HomComplex.space P Q} (h : ∀ a b x,
      (HomComplex.ev ..).e (componentMap _ _ a b θ) x = (HomComplex.ev ..).e
      (componentMap _ _ a b φ) x) :
    θ = φ :=
  eval_ext (fun a b => HomComplex.ev_ext' (h a b))

attribute [simp] idMap_comp comp_idMap

end

end OAI.CategoryTheory.DGCat.BimoduleHom.HomComplex
