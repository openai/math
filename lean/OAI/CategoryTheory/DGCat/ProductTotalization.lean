import OAI.CategoryTheory.DGCat.Basic

/-!
The product totalization combines a horizontal differential with signed vertical differentials.
-/

namespace OAI.CategoryTheory.DGCat

open DirectSum OAI.Algebra.BigradedComplex BigradedDG
open scoped Classical BigOperators DirectSum

noncomputable section

namespace GradedSum
variable (A : Degree → Type) [∀ i, AddCommGroup (A i)][∀ i, Module ℂ (A i)]

abbrev Sum := DirectSum Degree A

variable {A} {i j : Degree}

def inclusion (i : Degree) : A i →ₗ[ℂ] Sum A := DirectSum.lof ℂ Degree _ i

def component (i : Degree) : Sum A →ₗ[ℂ] A i := DirectSum.component ℂ Degree _ i

variable {B : Type} [AddCommGroup B] [Module ℂ B]

def desc (f : ∀ i, A i →ₗ[ℂ] B) : Sum A →ₗ[ℂ] B := DirectSum.toModule ℂ _ _ f

@[simp] lemma component_self (x : A i) : component i (inclusion i x) = x :=
  DirectSum.component.lof_self ..

lemma component_ne (x : A i) (h : i ≠ j) : component j (inclusion i x) = 0 := by
  rw [component, inclusion, DirectSum.component.of, dite_eq_right h]

@[simp] lemma desc_inclusion (f : ∀ i, A i →ₗ[ℂ] B) (x : A i) : desc f (inclusion _ x) = f _ x :=
  DirectSum.toModule_lof (φ := f) ..

lemma injective_inclusion (i) : Function.Injective (inclusion (A := A) i) :=
  (fun _ _ h => (component_self _).symm.trans ((congrArg ((component i) : Sum A → _) h).trans
        (component_self _)))

@[elab_as_elim] lemma induction (u : Sum A) {p : Sum A → Prop} (zero : p 0)
    (letter : ∀ i x, p (inclusion i x)) (add : ∀ a b, p a → p b → p (a+b)) : p u := by
  exact DirectSum.induction_on u zero letter add

variable (A)

def grading : Grading.Generators ℂ (Sum A) where
  proj i := (inclusion i).comp (component i)
  IsGenerator i x := ∃ u, x = inclusion i u
  spans p z a s t := induction t z (fun _ _ => s _ _ ⟨_, rfl⟩) a
  proj_eq_self := by rintro i _ ⟨z,rfl⟩;rw [LinearMap.comp_apply,component_self]
  proj_eq_zero := by
    rintro i j _ ⟨z, rfl⟩ h
    rw [LinearMap.comp_apply, component_ne z h.symm, map_zero]

lemma proj_apply (x : Sum A) (i) : (grading A).grading.proj i x = inclusion i (component i x) := rfl

lemma degree_eq_range : (grading A).grading.component i = LinearMap.range (inclusion i) := by
  ext x; rw [(grading A).grading.mem_component]
  constructor
  · intro h; exact ⟨_, h⟩
  · rintro ⟨x, rfl⟩; simp [proj_apply]

lemma inclusion_degree (x : A i) : inclusion i x ∈ (grading A).grading.component i :=
  (grading A).mem_component ⟨_, rfl⟩

variable (D : ∀ i, A i →ₗ[ℂ] A (i+step)) (dd : ∀ i x, D (i+step) (D i x) = 0)

def delta : Sum A →ₗ[ℂ] Sum A := desc fun i => (inclusion _).comp (D i)

@[simp] lemma delta_inclusion (x : A i) : delta A D (inclusion i x) = inclusion _ (D i x) :=
  desc_inclusion ..

def chain : Cochain := Cochain.bundle ({
  toGrading := (grading A).grading
  d := delta A D
  d_sq x := by
    induction x using induction with
    | zero => simp
    | letter => simp [dd]
    | add => simp [*]
  d_mem := by
    intro i x h
    rw [degree_eq_range] at h
    obtain ⟨x, rfl⟩ := h
    rw [delta_inclusion]; apply inclusion_degree
} : Complex ℂ (Sum A))

end GradedSum

end

end OAI.CategoryTheory.DGCat

namespace OAI.CategoryTheory.DGCat

open OAI.Algebra.BigradedComplex BigradedDG
noncomputable section
open scoped BigOperators

structure ProductTotalization where
  level : ℕ → Cochain
  horizontal : ∀ n, Hom (level n) (level n.succ)
  horizontal_sq : ∀ n x, horizontal n.succ (horizontal n x) = 0

namespace ProductTotalization
variable (C : ProductTotalization)

def internalDegree (i : Degree) (n : ℕ) : Degree := (i.1 - n, i.2)

@[simp] lemma internalDegree_zero i : internalDegree i 0 = i := by simp [internalDegree]

@[simp] lemma internalDegree_succ (i n) : internalDegree i n.succ = internalDegree i n - step := by
 simp only [internalDegree, step, Prod.mk_sub_mk, Nat.cast_add_one, sub_zero]; abel_nf

@[simp] lemma internalDegree_add_step (i n) :
    internalDegree (i+step) n = internalDegree i n + step := by
 ext <;> simp [internalDegree, step]; omega

@[simp] lemma internalDegree_sub_step (i n) :
    internalDegree (i-step) n = internalDegree i n - step := by
 ext <;> simp [internalDegree, step]; omega

abbrev Ambient := ∀ n, (C.level n).V

def degreePart (i : Degree) : Submodule ℂ C.Ambient where
  carrier := {x | ∀ n, x n ∈ (C.level n).G (internalDegree i n)}
  zero_mem' n := ((C.level n).G _).zero_mem
  add_mem' := fun {_x _y} h u n => ((C.level n).G _).add_mem (h n) (u n)
  smul_mem' := fun r {_x} h n => ((C.level n).G _).smul_mem r (h n)

abbrev HomogeneousPart (i : Degree) : Type := (degreePart C i)

def horizontalTerm (n : ℕ) (x : C.Ambient) : (C.level n).V := match n with
 | 0 => 0
 | m+1 => C.horizontal m (x m)

def totalDiff : Ambient C →ₗ[ℂ] Ambient C where
  toFun x n := horizontalTerm C n x + (-1 : ℂ)^n • (C.level n).d (x n)
  map_add' x y := by ext n; cases n with
   | zero => simp [horizontalTerm]
   | succ => simp [horizontalTerm]; abel
  map_smul' r x := by ext n; cases n with
   | zero => simp [horizontalTerm]
   | succ => simp [horizontalTerm,smul_comm r]

@[simp] lemma totalDiff_zero (x : Ambient C) : C.totalDiff x 0 = (C.level 0).d (x 0) := by
  simp [totalDiff, horizontalTerm]

lemma totalDiff_succ (x : Ambient C) (n) :
    C.totalDiff x n.succ = C.horizontal n (x n) + (-1 : ℂ)^n.succ • (C.level n.succ).d (x n.succ) :=
      rfl

lemma totalDiff_sq (x) : C.totalDiff (C.totalDiff x) = 0 := by
 ext n
 cases n with
 | zero => simp
 | succ n =>
   rw [C.totalDiff_succ]
   cases n with
   | zero =>
     rw [C.totalDiff_zero, C.totalDiff_succ]
     simp [← CochainMap.commute_d]
   | succ n=>
     rw [C.totalDiff_succ, C.totalDiff_succ]
     simp [pow_succ, C.horizontal_sq, CochainMap.commute_d]

lemma totalDiff_degree {x i} (h : x ∈ C.degreePart i) : C.totalDiff x ∈ C.degreePart (i+step) := by
 intro n
 cases n with
 | zero => simp only [totalDiff_zero,internalDegree_zero];exact ((internalDegree_zero i) ▸ (C.level 0).cx.d_mem (h 0))
 | succ n =>
   rw [totalDiff_succ]
   apply ((C.level _).G _).add_mem
   · have t := (C.horizontal n).preservesDegree (h n)
     rwa [internalDegree_succ, internalDegree_add_step, add_sub_cancel_right]
   · apply ((C.level _).G _).smul_mem
     rw [internalDegree_add_step]
     exact (C.level _).cx.d_mem (h _)

def toChain : Cochain :=
  GradedSum.chain C.HomogeneousPart (fun i => C.totalDiff.restrict
      (fun _ h => C.totalDiff_degree h)) (fun i x => by
    apply Subtype.ext; exact C.totalDiff_sq _)

abbrev inclusion {i} : C.HomogeneousPart i →ₗ[ℂ] C.toChain := GradedSum.inclusion i

lemma inclusion_degree {i} (x : C.HomogeneousPart i) : C.inclusion x ∈ C.toChain.G i :=
  GradedSum.inclusion_degree ..

lemma exists_homogeneous_rep {i} {x : C.toChain} (h : x ∈ C.toChain.G i) :
    ∃ y : C.HomogeneousPart i, C.inclusion y = x := by
 change x ∈ (GradedSum.grading C.HomogeneousPart).grading.component i at h
 rw [GradedSum.degree_eq_range] at h; exact h

lemma injective_inclusion {i} : Function.Injective (inclusion C (i := i)) :=
  GradedSum.injective_inclusion i

def gradedDiff (i) : C.HomogeneousPart i →ₗ[ℂ] C.HomogeneousPart (i+step) :=
  C.totalDiff.restrict (@fun _ h => C.totalDiff_degree (i := i) h)

@[simp] lemma d_inclusion {i} (x : C.HomogeneousPart i) :
    C.toChain.d (C.inclusion x) = C.inclusion (C.gradedDiff i x) := GradedSum.delta_inclusion ..

lemma closed_inclusion_iff {i} {x : C.HomogeneousPart i} :
    C.toChain.d (C.inclusion x) = 0 ↔ C.totalDiff x = 0 := by
 rw [d_inclusion, ←map_zero (inclusion C (i := i+step)), (injective_inclusion C).eq_iff]
 exact Subtype.ext_iff

private lemma cycle_eq_succ {i} (x : C.HomogeneousPart i) (h : C.totalDiff x = 0) (n : ℕ) :
 C.horizontal n (x.val n) + (-1 : ℂ)^n.succ • (C.level _).d (x.val n.succ) = 0 :=
 (C.totalDiff_succ _ n).symm.trans (congrFun h _)

lemma base_closed {i} (x : C.HomogeneousPart i) (h : C.totalDiff x = 0) :
 (C.level 0).d (x.val 0) = 0 := by
 rw [← C.totalDiff_zero]; exact congrFun h _

private def PrimitiveCondition (i : Degree) (x : C.HomogeneousPart i) (n) (y : (C.level n).V) :
    Prop :=
 y ∈ (C.level n).G (internalDegree (i-step) n) ∧
 (C.level _).d (x.val n.succ - C.horizontal n y) = 0

lemma sign_ne_zero (n) : (-1 : ℂ)^n ≠ 0 := pow_ne_zero _ (by norm_num)

lemma sign_sq (n : ℕ) : (-1 : ℂ)^n * (-1)^n = 1 := by rw [←mul_pow]; simp

private lemma primitiveCondition_succ {n i} {x : C.HomogeneousPart i} {z : (C.level n).V}
    {y : (C.level n.succ).V}
    (t : (C.horizontal n z) + (-1 : ℂ)^n.succ • (C.level n.succ).d y = x.val n.succ)
    (h : C.totalDiff x = 0) (g : y ∈ (C.level _).G (internalDegree (i-step) n.succ)) :
      PrimitiveCondition C i x n.succ y := by
 refine ⟨g, ?_⟩
 have w := C.cycle_eq_succ x h n.succ
 rw [←t, CochainMap.map_add, CochainMap.map_smul, C.horizontal_sq, zero_add] at w
 have e := CochainMap.commute_d (C.horizontal n.succ) y
 rw [map_sub, ← CochainMap.commute_d, sub_eq_zero]
 apply smul_right_injective (C.level n.succ.succ).V (sign_ne_zero n.succ)
 rw (occs := .pos [2]) [pow_succ] at w
 rw [mul_neg, mul_one, neg_smul, ←sub_eq_add_neg, sub_eq_zero] at w
 exact w.symm

private lemma exists_next_primitive {n i x z} (p : C.PrimitiveCondition i x n z)
    (v : C.totalDiff x = 0)
    (K : (C.level n.succ).cx.cycles (internalDegree i n.succ) ≤ (C.level n.succ).cx.boundaries
        (internalDegree i n.succ)) :
    ∃ y : (C.level n.succ).V, C.PrimitiveCondition i x n.succ y ∧ C.horizontal n z +
      (-1 : ℂ)^n.succ • (C.level _).d y = x.val n.succ := by
  have w :
      x.val n.succ - C.horizontal n z ∈ (C.level n.succ).cx.boundaries (internalDegree i n.succ) :=
    K ⟨( (C.level _).G _).sub_mem (x.property _) (by
    rw [internalDegree_succ, ←internalDegree_sub_step]; exact (C.horizontal n).preservesDegree p.1), p.2⟩
  obtain ⟨y, hy, dy⟩ := w
  let u := (-1 : ℂ)^n.succ • y
  have u0 : u ∈ (C.level _).G (internalDegree (i-step) n.succ) :=
    ((C.level _).G _).smul_mem _ (by rwa [internalDegree_sub_step])
  have a : C.horizontal n z + (-1:ℂ)^n.succ • (C.level _).d u = x.val n.succ := by unfold u; rw [map_smul, smul_smul,ProductTotalization.sign_sq,one_smul];change (C.level _).d y = _ at dy; rw [dy, add_sub_cancel]
  exact ⟨u, primitiveCondition_succ C a v u0, a⟩

lemma exact_of_base {i : Degree} {x : C.HomogeneousPart i} (v : C.totalDiff x = 0)
    (hy0 : x.val 0 ∈ (C.level 0).cx.boundaries i)
    (K : ∀ n : ℕ, (C.level n.succ).cx.cycles (internalDegree i n.succ) ≤
        (C.level n.succ).cx.boundaries (internalDegree i n.succ)) :
    C.inclusion x ∈ C.toChain.cx.boundaries i := by
  obtain ⟨y, hy, dy⟩ := hy0
  let Y (n) := {z // C.PrimitiveCondition i x n z}
  have u : C.PrimitiveCondition i x 0 y := by
    refine ⟨?_, ?_⟩
    · simpa using hy
    have z := C.cycle_eq_succ x v 0
    rw [show x.val 0 = _ from dy.symm, CochainMap.commute_d] at z

    rw [map_sub]
    apply sub_eq_zero.mpr
    symm
    simpa [← sub_eq_add_neg, sub_eq_zero] using (show (C.level 1).cx.d ((C.horizontal 0) y) +
        -(C.level 1).d (x.val 1) = 0 from by simpa using z)
  let f {n : ℕ} (z : Y n) : Y n.succ := ⟨_, (C.exists_next_primitive z.2 v (K n)).choose_spec.1⟩
  let w : ∀ n, Y n := Nat.rec ⟨y, u⟩ (fun _ t => f t)
  let z : C.HomogeneousPart (i-step) := ⟨fun n => (w n).val, fun n => (w n).2.1⟩
  have zh : C.totalDiff z = x := by
    ext n
    cases n with
    | zero => rw[C.totalDiff_zero]; exact dy
    | succ n => exact (C.totalDiff_succ ..).trans (C.exists_next_primitive (w n).2 v (K n)).choose_spec.2
  refine ⟨C.inclusion z, C.inclusion_degree _, ?_⟩
  change C.toChain.d _ = _
  rw [d_inclusion]

  generalize hx : C.gradedDiff _ z = x' at *
  have r : x'.val = x.val := hx ▸ zh
  have recover {j : Degree} (x' : C.HomogeneousPart j) (e : j = i) (h : x'.val = x.val) :
      C.inclusion x' = C.inclusion x := by
    subst j
    exact (congrArg _ (Subtype.ext h))
  exact recover x' (by rw [sub_add_cancel]) r

end ProductTotalization

end

end OAI.CategoryTheory.DGCat
