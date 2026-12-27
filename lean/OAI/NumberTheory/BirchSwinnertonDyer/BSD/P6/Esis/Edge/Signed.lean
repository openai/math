module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Core

/-!
# Signed permutation group
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge

open Equiv Matrix

/-- Signed permutations (the hyperoctahedral group). Matrix action on the left:
row i reads entry `perm i` and multiplies by `sgn i`. -/
@[ext] structure Signed (t : ℕ) where
  perm : Equiv.Perm (Fin t)
  sgn : Fin t → ℤˣ

namespace Signed

variable {t : ℕ}

instance : Fintype (Signed t) := Fintype.ofInjective
  (fun g => (g.perm, g.sgn))
  (fun _ _ h => Signed.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2)

instance : One (Signed t) where
  one := ⟨1, fun _ => 1⟩

instance : Mul (Signed t) where
  mul g h := ⟨h.perm * g.perm, fun i => g.sgn i * h.sgn (g.perm i)⟩

instance : Inv (Signed t) where
  inv g := ⟨g.perm⁻¹, fun i => (g.sgn (g.perm⁻¹ i))⁻¹⟩

variable (g h : Signed t) (i : Fin t)

@[simp] lemma perm_one : perm (1 : Signed t) = 1 := rfl
@[simp] lemma perm_mul : perm (g * h) = perm h * perm g := rfl
@[simp] lemma perm_inv : perm g⁻¹ = (perm g)⁻¹ := rfl
@[simp] lemma sgn_one : sgn 1 i = 1 := rfl
@[simp] lemma sgn_mul : sgn (g * h) i = g.sgn i * h.sgn (g.perm i) := rfl
@[simp] lemma sgn_inv : sgn g⁻¹ i = (g.sgn (g.perm⁻¹ i))⁻¹ := rfl

instance : Group (Signed t) where
  one_mul g := by ext <;> simp
  mul_one g := by ext <;> simp
  mul_assoc g h k := by ext <;> simp [mul_assoc]
  inv_mul_cancel g := by ext <;> simp

/-- The determinant sign. -/
def sign : Signed t →* ℤˣ where
  toFun g := g.perm.sign * ∏ i, g.sgn i
  map_one' := by simp
  map_mul' u v := by
    simp only [perm_mul, map_mul, sgn_mul, Finset.prod_mul_distrib,
      Equiv.prod_comp]
    ac_rfl

lemma sign_apply : sign g = g.perm.sign * ∏ i, g.sgn i := rfl

def flip : Signed t := ⟨1, fun j => if j = i then -1 else 1⟩

@[simp] lemma perm_flip : (flip i).perm = 1 := rfl
@[simp] lemma sgn_flip (j) : (flip i).sgn j = if j = i then -1 else 1 := rfl
@[simp] lemma sign_flip : sign (flip i) = -1 := by simp [sign_apply]

def swap (i j : Fin t) : Signed t := ⟨Equiv.swap i j, fun _ => 1⟩

@[simp] lemma perm_swap (j) : (swap i j).perm = Equiv.swap i j := rfl
@[simp] lemma sgn_swap (j k) : (swap i j).sgn k = 1 := rfl
lemma sign_swap {i j : Fin t} (hne : i ≠ j) : sign (swap i j) = -1 := by simp [sign_apply, hne]

section

variable {A : Type*} [AddCommGroup A]

/-- Action on a tuple in an abelian group. -/
def on : (Fin t → A) →+ (Fin t → A) where
  toFun x j := (g.sgn j : ℤ) • x (g.perm j)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

lemma on_apply (x : Fin t → A) : g.on x i = (g.sgn i : ℤ) • x (g.perm i) := rfl

@[simp] lemma on_one (x : Fin t → A) : on 1 x = x := by ext; simp [on_apply]

lemma on_mul (x : Fin t → A) : on (g*h) x = on g (on h x) := by
  ext; simp [on_apply, mul_smul]

end

/-- Action on fibers, in real coordinates. -/
def turn : Fiber t →L[ℝ] Fiber t := LinearMap.toContinuousLinearMap {
  toFun x := (g.on x.1, g.on x.2)
  map_add' _ _ := by simp
  map_smul' _ _ := by ext <;> simp [on_apply, mul_left_comm]
}

lemma turn_apply (x : Fiber t) : g.turn x = (g.on x.1, g.on x.2) := rfl

@[simp] lemma turn_fst (x) : (g.turn x).1 i = (g.sgn i : ℤ) • x.1 (g.perm i) := rfl
@[simp] lemma turn_snd (x) : (g.turn x).2 i = (g.sgn i : ℤ) • x.2 (g.perm i) := rfl
lemma row_turn (x) : row (g.turn x) i = (g.sgn i : ℤ) • row x (g.perm i) := by
  ext j; fin_cases j <;> rfl

@[simp] lemma turn_one (x : Fiber t) : turn 1 x = x := by simp [turn_apply]

lemma turn_mul (x) : turn (g*h) x = turn g (turn h x) := by simp [turn_apply, on_mul]

/-- Action on chart plane. -/
def page : Plane t →L[ℝ] Plane t :=
  (ContinuousLinearMap.id ℝ ℂ).prodMap g.turn

lemma page_apply (x) : g.page x = (x.1,g.turn x.2) := rfl

@[simp] lemma page_fst (x) : (g.page x).1 = x.1 := rfl
@[simp] lemma page_snd (x) : (g.page x).2 = g.turn x.2 := rfl

@[simp] lemma page_one (x : Plane t) : page 1 x = x := by simp [page_apply]

lemma page_mul (x) : page (g*h) x = page g (page h x) := by simp [page_apply, turn_mul]

end Signed

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge
