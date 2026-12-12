import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
Linear combinations of basis vectors are represented by finitely supported complex coefficients.
Linear extension respects support and composition.
-/

namespace OAI.Algebra.Graded.KoszulDuality

noncomputable section

variable {X Y Z : Type} {V W : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

abbrev Coefficients (X : Type) := X →₀ ℂ

def basisVec (x : X) : Coefficients X := Finsupp.single x 1

scoped notation:max "⌜" x "⌝" => basisVec x

private opaque chosenExtension : {r : Coefficients X → (X → V) → V //
      ∀ a f, r a f = Finsupp.linearCombination ℂ f a} :=
  ⟨fun a f => Finsupp.linearCombination ℂ f a, fun _ _ => rfl⟩

def extend : Coefficients X → (X → V) → V := chosenExtension.val

theorem extend_eq (a : Coefficients X) (f : X → V) :
    extend a f = Finsupp.linearCombination ℂ f a := chosenExtension.property a f

scoped notation:67 "⨍ₘ " x " ← " t ", " r:67 => extend t (fun x => r)

theorem basisVec_apply [DecidableEq X] (x y : X) : ⌜x⌝ y = if x = y then 1 else 0 :=
  Finsupp.single_apply

@[scoped simp] theorem basisVec_self (x : X) : ⌜x⌝ x = 1 := by
  classical
  rw [basisVec_apply, ite_eq_left rfl]

@[scoped simp] theorem basisVec_ne {x y : X} (h : x ≠ y) : ⌜x⌝ y = 0 := by
  classical
  rw [basisVec_apply, ite_eq_right h]

@[elab_as_elim]
theorem coefficients_ind {motive : Coefficients X → Prop} (a : Coefficients X)
    (zero : motive 0)
    (add : ∀ a b, motive a → motive b → motive (a+b))
    (smul : ∀ (c : ℂ) a, motive a → motive (c • a))
    (ket : ∀ x, motive ⌜x⌝) : motive a := by
  refine Finsupp.induction_linear a zero add ?_
  intro x c
  convert smul c _ (ket x) using 1
  simp [basisVec, Finsupp.smul_single]

variable (a b : Coefficients X) (c : ℂ) (f g : X → V)

@[scoped simp] theorem extend_basisVec (x : X) : extend ⌜x⌝ f = f x := by
  rw [extend_eq, basisVec, Finsupp.linearCombination_single, one_smul]

@[scoped simp] theorem extend_zero : extend 0 f = 0 := by simp [extend_eq]

@[scoped simp] theorem extend_add : extend (a+b) f = extend a f + extend b f := by simp [extend_eq]

@[scoped simp] theorem extend_neg : extend (-a) f = - extend a f := by simp [extend_eq]

@[scoped simp] theorem extend_sub : extend (a-b) f = extend a f - extend b f := by simp [extend_eq]

@[scoped simp] theorem extend_smul : extend (c • a) f = c • extend a f := by simp [extend_eq]

@[scoped simp] theorem extend_id : extend a basisVec = a := by
  induction a using coefficients_ind <;> simp [*]

@[scoped simp] theorem extend_extend (p : X → Coefficients Y) (q : Y → V) :
    extend (extend a p) q = ⨍ₘ x ← a, extend (p x) q := by
  induction a using coefficients_ind <;> simp [*]

@[scoped simp] theorem extend_const_zero : extend a (fun _ => (0 : V)) = 0 := by
  induction a using coefficients_ind <;> simp [*]

@[scoped simp] theorem extend_fadd :
    (⨍ₘ x ← a, (f x + g x)) = extend a f + extend a g := by
  induction a using coefficients_ind <;> simp [*, add_add_add_comm, smul_add]

@[scoped simp] theorem extend_fneg :
    (⨍ₘ x ← a, -(f x)) = - extend a f := by
  induction a using coefficients_ind <;> simp [*, add_comm]

@[scoped simp] theorem extend_fsub :
    (⨍ₘ x ← a, (f x - g x)) = extend a f - extend a g := by simp [sub_eq_add_neg]

@[scoped simp] theorem extend_fsmul :
    (⨍ₘ x ← a, c • f x) = c • extend a f := by
  induction a using coefficients_ind <;> simp [*, smul_add, smul_comm c]

theorem swap (p : Coefficients Y) (q : X → Y → V) :
    (⨍ₘ x ← a, ⨍ₘ y ← p, q x y) = ⨍ₘ y ← p, ⨍ₘ x ← a, q x y := by
  -- Both sides bilinear.
  induction a using coefficients_ind <;> simp [*]

theorem extend_post (g : V →ₗ[ℂ] W) :
    g (extend a f) = ⨍ₘ x ← a, g (f x) := by
  induction a using coefficients_ind <;> simp [*]

theorem extend_apply (p : X → Coefficients Y) (y : Y) :
    extend a p y = ⨍ₘ x ← a, p x y := by
  induction a using coefficients_ind <;> simp [*]

theorem extend_singleton (x : X) [DecidableEq X] :
    (⨍ₘ y ← a, if y = x then f y else 0) = a x • f x := by
  induction a using coefficients_ind
  case ket y => by_cases h : y = x <;> simp [h]
  all_goals simp [*, add_smul, mul_smul]

theorem extend_congr {a : Coefficients X} {f g : X → V} (h : ∀ x, a x ≠ 0 → f x = g x) :
    extend a f = extend a g := by
  rw [extend_eq, extend_eq]
  exact Finset.sum_congr (s₁ := a.support) (s₂ := a.support) rfl
    (f := fun x => a x • f x) (g := fun x => a x • g x) fun x hx =>
      congrArg _ (h x (Finsupp.mem_support_iff.mp hx))

def SupportedOn (a : Coefficients X) (p : X → Prop) := ∀ x, a x ≠ 0 → p x

namespace SupportedOn

variable {a b} {p : X → Prop}

theorem zero : SupportedOn (0 : Coefficients X) p := by simp [SupportedOn]

theorem mono (ha : SupportedOn a p) {q : X → Prop} (h : ∀ x, p x → q x) : SupportedOn a q :=
  fun x hx => h x (ha x hx)

theorem basisVec {x : X} (hx : p x) : SupportedOn ⌜x⌝ p := by
  intro y hy
  have : x = y := by by_contra h; exact hy (basisVec_ne h)
  exact this ▸ hx

theorem add (ha : SupportedOn a p) (hb : SupportedOn b p) : SupportedOn (a+b) p := by
  intro x hx
  by_cases h : a x = 0
  · exact hb _ (by simpa [h] using hx)
  exact ha x h

theorem smul (ha : SupportedOn a p) : SupportedOn (c • a) p := by
  intro x hx
  exact ha x (fun h => hx (by simp [h]))

theorem neg (ha : SupportedOn a p) : SupportedOn (-a) p :=
  fun x hx => ha x (by simpa using hx)

theorem sub (ha : SupportedOn a p) (hb : SupportedOn b p) : SupportedOn (a-b) p := by
  rw [sub_eq_add_neg]; exact ha.add hb.neg

theorem extend {t : Coefficients Y} {u : Y → Coefficients X}
    (h : ∀ y, t y ≠ 0 → SupportedOn (u y) p) : SupportedOn (KoszulDuality.extend t u) p := by
  intro x hx
  by_contra hn
  apply hx
  rw [extend_apply, ← extend_const_zero (V := ℂ) t]
  exact extend_congr fun y hy => not_not.mp (mt (h y hy x) hn)

theorem empty (ha : SupportedOn a (fun _ => False)) : a = 0 :=
  Finsupp.ext fun x => not_not.mp (ha x)

end SupportedOn

def slice (p : X → Prop) : Submodule ℂ (Coefficients X) where
  carrier := {a | SupportedOn a p}
  zero_mem' := SupportedOn.zero
  add_mem' := SupportedOn.add
  smul_mem' := fun c => SupportedOn.smul c

theorem post {a b : Coefficients X} (h : a = b) :
    ∀ {U : Type} [AddCommGroup U] [Module ℂ U] (f : X → U), extend a f = extend b f :=
  by subst h; intros; rfl

open Lean Meta Elab Term

scoped syntax:max "post% " term:max : term

elab_rules : term
| `(post% $pf:term) => do
  let e ← instantiateMVars (← elabTerm pf none)
  let mut thms : SimpTheorems := {}
  for lem in #[``extend_basisVec, ``extend_zero, ``extend_add, ``extend_neg, ``extend_sub,
               ``extend_smul, ``extend_id, ``extend_extend, ``extend_const_zero, ``extend_fadd,
               ``extend_fneg, ``extend_fsub, ``extend_fsmul] do
    thms ← thms.addConst lem
  let ctx ← Simp.mkContext (simpTheorems := #[thms])
  forallTelescope (← inferType e) fun xs _ => do
    let e ← mkAppM ``post #[mkAppN e xs]

    let e ← simpType (fun t => Prod.fst <$> simp t ctx) e
    mkLambdaFVars xs e

end

end OAI.Algebra.Graded.KoszulDuality
