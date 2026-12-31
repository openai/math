module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Defs
public import Mathlib.Algebra.Group.Hom.End
public import Mathlib.Algebra.Module.Defs

/-!
# Integral monoid ring for substitutions

For additive groups with point action, use modules over `E.R`.
We implement `ℤ[E.M]` by a quotient in order to maintain
*definitional* compatibility between module and point actions,
including on scalar extension.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Point

variable (E : Point)

namespace RingAux

inductive Term
  | g (m : E.M)
  | z
  | neg (x : Term)
  | add (x y : Term)
  | mul (x y : Term)

variable {E}

abbrev run {Y : Type} [Ring Y] (f : E.M →* Y) : Term E → Y :=
  Term.rec f 0 (fun _ => Neg.neg) (fun _ _ => (· + ·)) (fun _ _ => (· * ·))

def eqv (x y : Term E) : Prop :=
  ∀ (Y : Type) [Ring Y] (f : E.M →* Y), run f x = run f y

end RingAux

open RingAux

/-- Integral monoid ring. -/
structure R where
  entry : Quot (eqv (E := E))

namespace R

variable {E}

abbrev mkTerm (x : Term E) : E.R := ⟨Quot.mk _ x⟩

abbrev gen (m : E.M) : E.R := mkTerm (.g m)

variable {Y : Type} [Ring Y] (f : E.M →* Y)

abbrev eval (x : E.R) : Y :=
  Quot.lift (run f) (fun _ _ h => h Y f) x.entry

theorem ext {x y : E.R} (h : ∀ (Y : Type) [Ring Y] (f : E.M →* Y),
    eval f x = eval f y) : x = y := by
  obtain ⟨⟨x⟩⟩ := x
  obtain ⟨⟨y⟩⟩ := y
  exact congrArg mk (Quot.sound h)

instance : Zero E.R := ⟨mkTerm .z⟩
instance : One E.R := ⟨gen 1⟩
instance : Neg E.R :=
  ⟨fun x => ⟨Quot.map Term.neg (fun _ _ h _ _ g => congrArg Neg.neg (h _ g)) x.entry⟩⟩
instance : Add E.R :=
  ⟨fun x y => ⟨Quot.map₂ Term.add
    (fun a _ _ h _ _ g => congrArg (run g a + ·) (h _ g))
    (fun _ _ b h _ _ g => congrArg (· + run g b) (h _ g)) x.entry y.entry⟩⟩
instance : Mul E.R :=
  ⟨fun x y => ⟨Quot.map₂ Term.mul
    (fun a _ _ h _ _ g => congrArg (run g a * ·) (h _ g))
    (fun _ _ b h _ _ g => congrArg (· * run g b) (h _ g)) x.entry y.entry⟩⟩

theorem eval_gen (m : E.M) : eval f (gen m) = f m := rfl
theorem eval_one : eval f 1 = 1 := f.map_one
theorem eval_zero : eval f 0 = 0 := rfl
theorem eval_neg (x : E.R) : eval f (-x) = -eval f x := by
  obtain ⟨⟨_⟩⟩ := x
  rfl
theorem eval_add (x y : E.R) : eval f (x + y) = eval f x + eval f y := by
  obtain ⟨⟨_⟩⟩ := x
  obtain ⟨⟨_⟩⟩ := y
  rfl
theorem eval_mul (x y : E.R) : eval f (x * y) = eval f x * eval f y := by
  obtain ⟨⟨_⟩⟩ := x
  obtain ⟨⟨_⟩⟩ := y
  rfl

instance : Ring E.R where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc _ _ _ := ext fun _ _ _ => by simp only [eval_add, add_assoc]
  add_comm _ _ := ext fun _ _ _ => by simp only [eval_add]; apply add_comm
  add_zero _ := ext fun _ _ _ => by simp only [eval_add, eval_zero, add_zero]
  zero_add _ := ext fun _ _ _ => by simp only [eval_add, eval_zero, zero_add]
  neg_add_cancel _ := ext fun _ _ _ => by simp only [eval_add, eval_neg, eval_zero, neg_add_cancel]
  mul_assoc _ _ _ := ext fun _ _ _ => by simp only [eval_mul, mul_assoc]
  one_mul _ := ext fun _ _ _ => by simp only [eval_mul, eval_one, one_mul]
  mul_one _ := ext fun _ _ _ => by simp only [eval_mul, eval_one, mul_one]
  zero_mul _ := ext fun _ _ _ => by simp only [eval_mul, eval_zero, zero_mul]
  mul_zero _ := ext fun _ _ _ => by simp only [eval_mul, eval_zero, mul_zero]
  left_distrib _ _ _ := ext fun _ _ _ => by simp only [eval_mul, eval_add, mul_add]
  right_distrib _ _ _ := ext fun _ _ _ => by simp only [eval_mul, eval_add, add_mul]

theorem gen_mul (m n : E.M) : gen (m * n) = gen m * gen n :=
  ext fun _ _ _ => by simp only [eval_mul, eval_gen, map_mul]

end R

/-- Substitution as a scalar. -/
abbrev of : E.M →* E.R := ⟨⟨R.gen, rfl⟩, R.gen_mul⟩

/-- Scalar additive induction. -/
@[elab_as_elim]
theorem R.induction {E : Point} {P : E.R → Prop}
    (gen : ∀ m, P (E.of m))
    (zero : P 0)
    (neg : ∀ x, P x → P (-x))
    (add : ∀ x y, P x → P y → P (x + y))
    (x) : P x := by
  let Q (y : E.R) := ∀ m, P (E.of m * y)
  have h (t : Term E) (y : E.R) (hy : Q y) : Q (R.mkTerm t * y) := by
    induction t generalizing y with
    | g n =>
      intro m
      change P (E.of m * (E.of n * y))
      rw [← mul_assoc, ← map_mul]
      exact hy _
    | z =>
      intro m
      change P (E.of m * (0 * y))
      rw [zero_mul, mul_zero]
      exact zero
    | neg t ih =>
      intro m
      change P (E.of m * (-R.mkTerm t * y))
      rw [neg_mul, mul_neg]
      exact neg _ (ih _ hy m)
    | add t s ih jh =>
      intro m
      change P (E.of m * ((R.mkTerm t + R.mkTerm s) * y))
      rw [add_mul, mul_add]
      exact add _ _ (ih _ hy m) (jh _ hy m)
    | mul t s ih jh =>
      change Q (R.mkTerm t * R.mkTerm s * y)
      rw [mul_assoc]
      exact ih _ (jh _ hy)
  obtain ⟨⟨t⟩⟩ := x
  have := h t 1 (fun m => by rw [mul_one]; exact gen m) 1
  rw [map_one, one_mul, mul_one] at this
  exact this

/-- Restrict module actions along `E.of`. -/
instance (priority := low) instAction {X : Type} [AddCommMonoid X] [Module E.R X] :
    DistribMulAction E.M X where
  smul m := (E.of m • ·)
  one_smul x := one_smul E.R x
  mul_smul m n x := by
    change E.of (m * n) • x = E.of m • E.of n • x
    rw [map_mul, mul_smul]
  smul_zero m := smul_zero (E.of m)
  smul_add m := smul_add (E.of m)

theorem of_smul {X : Type} [AddCommMonoid X] [Module E.R X] (m : E.M) (x : X) :
    E.of m • x = m • x := rfl

section

variable (X : Type) [AddCommGroup X] [DistribMulAction E.M X]

abbrev action : E.M →* AddMonoid.End X :=
  ⟨⟨fun m => ⟨⟨(m • ·), smul_zero m⟩, smul_add m⟩,
    (DistribMulAction.toAddMonoidEnd E.M X).map_one⟩,
    (DistribMulAction.toAddMonoidEnd E.M X).map_mul⟩

abbrev endMap (r : E.R) : AddMonoid.End X :=
  R.eval (E.action X) r

/-- Put a module structure on an abelian group with point action. The
induced action via `instAction` coincides definitionally. -/
abbrev module : Module E.R X where
  smul r := AddMonoidHom.toZeroHom (E.endMap X r) |>.toFun
  one_smul x := by
    change E.endMap X 1 x = x
    rw [endMap, R.eval_one]
    rfl
  mul_smul r s x := by
    change E.endMap X (r * s) x = E.endMap X r (E.endMap X s x)
    rw [endMap, R.eval_mul]
    rfl
  smul_zero r := (E.endMap X r).map_zero
  smul_add r := (E.endMap X r).map_add
  add_smul r s x := by
    change E.endMap X (r + s) x = E.endMap X r x + E.endMap X s x
    rw [endMap, R.eval_add]
    rfl
  zero_smul _ := rfl

example : letI := E.module X; ∀ (m : E.M) (x : X), E.of m • x = m • x := by
  with_reducible_and_instances intro m x; rfl

end

end OAI.NumberTheory.Langlands.BlochKato.TP.Point
