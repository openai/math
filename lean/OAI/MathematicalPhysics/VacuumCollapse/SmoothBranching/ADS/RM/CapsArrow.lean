module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsErgoAlgebra
public import Mathlib.Order.Filter.Germ.Basic

/-!
# Germs of ready matrices

A convenience type for longer algebraic manipulations on families of
infinite matrices. On chosen test domains, represented here by `Venue`,
one gets associative composition by requiring `Ready` and quotienting
by eventual equality. The resulting morphisms, `Arrow`, also have
addition and dagger.

For the basic algebraic operations it is defeq to do the operation
on arrows or to do the pointwise operation and form the associated
arrow. Equality of arrows is characterized by `Arrow.of_eq_of`.

This does not attempt to be a general quotient formalism; the index
sets of matrices here are even assumed constant.

cf. `Caps.Ergo.Algebra`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

@[expose] public section
noncomputable section

open Micro Ultra Filter

/-- A test domain and its index set. -/
structure Venue where
  ι : Type
  dom : Hy (Arr ι) → Prop
  test : TestDom dom

variable {I J K L : Venue}

namespace Arrow

/-- Germs satisfying the readiness condition. -/
def group (I J : Venue) : Submodule ℂ (Germ uf (MatOp I.ι J.ι)) where
  carrier := { T | ∃ x : Hy (MatOp I.ι J.ι), Ready I.dom J.dom x ∧ T = ↑(@x) }
  zero_mem' := ⟨0, .zero I.test J.test, rfl⟩
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨_, hx.add hy, rfl⟩
  smul_mem' := by
    rintro c _ ⟨x, hx, rfl⟩
    exact ⟨_, hx.smul c, rfl⟩

end Arrow

/-- Germs of ready matrices. -/
def Arrow (I J : Venue) : Type := Arrow.group I J

namespace Arrow

instance : AddCommGroup (Arrow I J) := inferInstanceAs (AddCommGroup (group I J))

/-- Constructor. -/
def of (I J : Venue) (x : Hy (MatOp I.ι J.ι)) (hx : Ready I.dom J.dom x) : Arrow I J :=
  ⟨↑(@x), _, hx, rfl⟩

theorem of_eq_of {x y : Hy (MatOp I.ι J.ι)} (hx : Ready I.dom J.dom x)
    (hy : Ready I.dom J.dom y) :
    of I J x hx = of I J y hy ↔ Ev (x = y) :=
  Subtype.ext_iff.trans Germ.coe_eq

@[elab_as_elim] theorem inductionOn {P : Arrow I J → Prop} (T : Arrow I J)
    (f : ∀ x hx, P (of I J x hx)) : P T := by
  obtain ⟨_, x, hx, rfl⟩ := T
  exact f _ hx

instance : One (Arrow I I) := ⟨of I I 1 (.one I.test)⟩

def mul (T : Arrow J K) (S : Arrow I J) : Arrow I K :=
  ⟨Germ.map₂ MatOp.mul T.1 S.1, by
    induction T using inductionOn with | _ _ h =>
    induction S using inductionOn with | _ _ g =>
    exact ⟨_, h.mul g, rfl⟩⟩

def dag (T : Arrow I J) : Arrow J I :=
  ⟨Germ.map MatOp.dag T.1, by
    induction T using inductionOn with | _ _ h =>
    exact ⟨_, h.dag, rfl⟩⟩

scoped infixl:70 " ⊚ₐ " => mul
scoped postfix:max "†ₐ" => dag

theorem mul_assoc (U : Arrow K L) (T : Arrow J K) (S : Arrow I J) :
    U ⊚ₐ T ⊚ₐ S = U ⊚ₐ (T ⊚ₐ S) := by
  induction U using inductionOn with | _ _ hu =>
  induction T using inductionOn with | _ _ ht =>
  induction S using inductionOn with | _ _ hs =>
  exact (of_eq_of ((hu.mul ht).mul hs) (hu.mul (ht.mul hs))).2 (hu.mul_assoc ht hs)

section
variable (T T' : Arrow J K) (S S' : Arrow I J)

-- For pointwise identities: induct on representatives, then
-- equality follows from the pointwise lemma.

private theorem lift_eq {x y : Hy (MatOp I.ι J.ι)} {S T : Arrow I J}
    (hx : S.1 = ↑(@x)) (hy : T.1 = ↑(@y)) (h : ∀ [UIdx], x = y) : S = T :=
  Subtype.ext (by rw [hx, hy, show @x = @y from funext @h])

@[simp] theorem mul_one : S ⊚ₐ 1 = S := by
  induction S using inductionOn
  exact lift_eq rfl rfl (MatOp.mul_one _)

@[simp] theorem one_mul : 1 ⊚ₐ S = S := by
  induction S using inductionOn
  exact lift_eq rfl rfl (MatOp.one_mul _)

@[simp] theorem mul_zero : T ⊚ₐ (0 : Arrow I J) = 0 := by
  induction T using inductionOn
  exact lift_eq rfl rfl (MatOp.mul_zero _)

@[simp] theorem zero_mul : (0 : Arrow J K) ⊚ₐ S = 0 := by
  induction S using inductionOn
  exact lift_eq rfl rfl (MatOp.zero_mul _)

theorem mul_add : T ⊚ₐ (S + S') = T ⊚ₐ S + T ⊚ₐ S' := by
  induction T using inductionOn
  induction S using inductionOn
  induction S' using inductionOn
  exact lift_eq rfl rfl (MatOp.mul_add _ _ _)

theorem add_mul : (T + T') ⊚ₐ S = T ⊚ₐ S + T' ⊚ₐ S := by
  induction T using inductionOn
  induction T' using inductionOn
  induction S using inductionOn
  exact lift_eq rfl rfl (MatOp.add_mul _ _ _)

theorem mul_neg : T ⊚ₐ -S = -(T ⊚ₐ S) := by
  induction T using inductionOn
  induction S using inductionOn
  exact lift_eq rfl rfl (MatOp.mul_neg _ _)

theorem neg_mul : -T ⊚ₐ S = -(T ⊚ₐ S) := by
  induction T using inductionOn
  induction S using inductionOn
  exact lift_eq rfl rfl (MatOp.neg_mul _ _)

theorem mul_sub : T ⊚ₐ (S - S') = T ⊚ₐ S - T ⊚ₐ S' := by
  induction T using inductionOn
  induction S using inductionOn
  induction S' using inductionOn
  exact lift_eq rfl rfl (MatOp.mul_sub _ _ _)

theorem sub_mul : (T - T') ⊚ₐ S = T ⊚ₐ S - T' ⊚ₐ S := by
  induction T using inductionOn
  induction T' using inductionOn
  induction S using inductionOn
  exact lift_eq rfl rfl (MatOp.sub_mul _ _ _)

@[simp] theorem dag_one : (1 : Arrow I I)†ₐ = 1 := by
  exact lift_eq rfl rfl (MatOp.dag_one)

@[simp] theorem dag_zero : (0 : Arrow I J)†ₐ = 0 := by
  exact lift_eq rfl rfl (MatOp.dag_zero)

@[simp] theorem dag_dag : S†ₐ†ₐ = S := by
  induction S using inductionOn
  exact lift_eq rfl rfl (MatOp.dag_dag _)

theorem dag_add : (S + S')†ₐ = S†ₐ + S'†ₐ := by
  induction S using inductionOn
  induction S' using inductionOn
  exact lift_eq rfl rfl (MatOp.dag_add _ _)

theorem dag_sub : (S - S')†ₐ = S†ₐ - S'†ₐ := by
  induction S using inductionOn
  induction S' using inductionOn
  exact lift_eq rfl rfl (MatOp.dag_sub _ _)

theorem dag_neg : (-S)†ₐ = -S†ₐ := by
  induction S using inductionOn
  exact lift_eq rfl rfl (MatOp.dag_neg _)

theorem dag_mul : (T ⊚ₐ S)†ₐ = S†ₐ ⊚ₐ T†ₐ := by
  induction T using inductionOn
  induction S using inductionOn
  exact lift_eq rfl rfl (MatOp.dag_mul _ _)

end

instance : Ring (Arrow I I) where
  mul := mul
  mul_assoc := mul_assoc
  mul_zero := mul_zero
  zero_mul := zero_mul
  left_distrib := mul_add
  right_distrib := add_mul
  one_mul := one_mul
  mul_one := mul_one

instance : StarRing (Arrow I I) where
  star := dag
  star_involutive := dag_dag
  star_add := dag_add
  star_mul := dag_mul

instance : Module ℂ (Arrow I J) := inferInstanceAs (Module ℂ (group I J))

theorem smul_mul (c : ℂ) (T : Arrow J K) (S : Arrow I J) :
    c • T ⊚ₐ S = c • (T ⊚ₐ S) := by
  induction T using inductionOn
  induction S using inductionOn
  exact lift_eq rfl rfl (MatOp.smul_mul _ _ _)

theorem mul_smul (T : Arrow J K) (c : ℂ) (S : Arrow I J) :
    T ⊚ₐ c • S = c • (T ⊚ₐ S) := by
  induction T using inductionOn
  induction S using inductionOn
  exact lift_eq rfl rfl (MatOp.mul_smul _ _ _)

theorem dag_smul (c : ℂ) (T : Arrow I J) :
    (c • T)†ₐ = star c • T†ₐ := by
  induction T using inductionOn
  exact lift_eq rfl rfl (MatOp.dag_smul _ _)

instance : Algebra ℂ (Arrow I I) := Algebra.ofModule smul_mul (fun _ _ _ => mul_smul ..)
instance : StarModule ℂ (Arrow I I) := ⟨dag_smul⟩

theorem mul_def (T S : Arrow I I) : T * S = T ⊚ₐ S := rfl
theorem star_def (T : Arrow I I) : star T = T†ₐ := rfl

/-! ## Representatives

Move between the two levels e.g. using `Rep.eq_iff`.
-/

/-- A matrix family represents an arrow. -/
def Rep (T : Arrow I J) (x : Hy (MatOp I.ι J.ι)) : Prop :=
  ∃ h, T = of I J x h

theorem exists_rep (T : Arrow I J) : ∃ x : Hy (MatOp I.ι J.ι), T.Rep x := by
  induction T using inductionOn
  exact ⟨_, _, rfl⟩

namespace Rep
variable {x y : Hy (MatOp I.ι J.ι)} {T S : Arrow I J}

theorem ready (h : T.Rep x) : Ready I.dom J.dom x := h.fst

theorem eq_of (h : T.Rep x) : T = of I J x h.ready := h.snd

theorem of_rep (h : Ready I.dom J.dom x) : (of I J x h).Rep x := ⟨h, rfl⟩

theorem eq_iff (h : T.Rep x) (g : S.Rep y) : T = S ↔ Ev (x = y) :=
  h.eq_of ▸ g.eq_of ▸ of_eq_of h.ready g.ready

theorem unique (h : T.Rep x) (g : T.Rep y) : Ev (x = y) :=
  (h.eq_iff g).mp rfl

theorem congr (h : T.Rep x) (he : Ev (x = y)) : T.Rep y :=
  ⟨h.ready.congr he, h.eq_of.trans ((of_eq_of ..).mpr he)⟩

theorem zero : (0 : Arrow I J).Rep 0 := ⟨.zero I.test J.test, rfl⟩
theorem one : (1 : Arrow I I).Rep 1 := ⟨.one I.test, rfl⟩

theorem add (h : T.Rep x) (g : S.Rep y) : (T + S).Rep (x + y) := by
  rw [h.eq_of, g.eq_of]; exact ⟨h.ready.add g.ready, rfl⟩

theorem neg (h : T.Rep x) : (-T).Rep (-x) := by
  rw [h.eq_of]; exact ⟨h.ready.neg, rfl⟩

theorem sub (h : T.Rep x) (g : S.Rep y) : (T - S).Rep (x - y) := by
  rw [h.eq_of, g.eq_of]; exact ⟨h.ready.sub g.ready, rfl⟩

theorem smul (h : T.Rep x) (c : ℂ) : (c • T).Rep (c • x) := by
  rw [h.eq_of]; exact ⟨h.ready.smul _, rfl⟩

theorem dag (h : T.Rep x) : (T†ₐ).Rep (x†) := by
  rw [h.eq_of]; exact ⟨h.ready.dag, rfl⟩

theorem mul {U : Arrow J K} {z : Hy (MatOp J.ι K.ι)} (h : U.Rep z) (g : T.Rep x) :
    (U ⊚ₐ T).Rep (z ⊚ x) := by
  rw [h.eq_of, g.eq_of]; exact ⟨h.ready.mul g.ready, rfl⟩

theorem sum {α : Type*} {s : Finset α} {f : α → Arrow I J}
    {X : [UIdx] → α → MatOp I.ι J.ι} (h : ∀ i ∈ s, (f i).Rep (X i)) :
    (∑ i ∈ s, f i).Rep (∑ i ∈ s, X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

variable {U V : Arrow I I} {a b : Hy (MatOp I.ι I.ι)}

theorem star (h : U.Rep a) : (star U).Rep (a†) := h.dag

theorem mul' (h : U.Rep a) (g : V.Rep b) : (U * V).Rep (a ⊚ b) := h.mul g

theorem pow (h : U.Rep a) (n : ℕ) : (U ^ n).Rep (a ^ n) := by
  induction n with
  | zero => simp only [pow_zero, MatOp.pow_zero]; exact one
  | succ n ih => simp only [pow_succ', MatOp.pow_succ]; exact h.mul' ih

end Rep
end Arrow

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
