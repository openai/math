module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wrd
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! # Acting on words by matrices

`WW.act D x` places `D` at each occurrence. It is not required to be
invertible and we only need a semiring; `actUnit` takes invertible
inputs. Only the multiplicativity needs commutativity.

All shapes of words here are definitionally carried through syntactic
changes such as dual or `map`. For rewriting under shape products,
if `rw` or `simp` fails on a discrimination-tree issue, one can try
`simp -index only`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WW
open scoped Kronecker

variable {L M I J : Type} {R S : Type*}

section

variable [Semiring R]

def act (D : (a : Letter) → L → Matrix a.ι a.ι R) (x : WW L) : Matrix x.ι x.ι R :=
  ind (motive := fun x => Matrix x.ι x.ι R) (fun _ => 1) D
    (fun _ _ A B => A ⊗ₖ B) x

variable (D : (a : Letter) → L → Matrix a.ι a.ι R) (x y : WW L)

@[simp] lemma act_base (s : Shape) : (base s).act D = 1 := rfl
@[simp] lemma act_atom (a : Letter) (l : L) : (atom a l).act D = D a l := rfl
@[simp] lemma act_mul : (x * y).act D = x.act D ⊗ₖ y.act D := rfl
@[simp] lemma act_one : (1 : WW L).act D = 1 := rfl

lemma act_congr {D E : (a : Letter) → L → Matrix a.ι a.ι R} {x : WW L}
    (h : x.All (fun a l => D a l = E a l)) :
    x.act D = x.act E := by
  induction x with
  | base => rfl
  | atom =>
    rw [all_atom] at h
    exact h
  | mul x y hx hy =>
    rw [all_mul] at h
    rw [act_mul, act_mul, hx h.1, hy h.2]

@[simp]
lemma act_map (x : WW M) (f : M → L) :
    (x.map f).act D = x.act (fun a m => D a (f m)) := by
  induction x <;> simp_all

@[simp]
lemma act_dual : x.dual.act D = x.act (fun a => D a.dual) := by
  induction x <;> simp_all

section

variable (D : (a : Letter) → I × ℝ → Matrix a.ι a.ι R)

@[simp]
lemma act_ins (a : Letter) (i : I) (c : ℝ) :
    (Wrd.ins a i c).act D = D a (i,c) := rfl

@[simp]
lemma act_reaxis (x : Wrd J) (f : J → I) :
    (x.reaxis f).act D = x.act (fun a t => D a (f t.1, t.2)) :=
  act_map ..

@[simp]
lemma act_focus (i : I) (c : ℝ) :
    (x.focus i c).act D = x.act (fun a _ => D a (i,c)) :=
  act_map ..

end

@[simp]
lemma act_bare (D : (a : Letter) → Unit → Matrix a.ι a.ι R) :
    x.bare.act D = x.act (fun a _ => D a ()) :=
  act_map ..

lemma transpose_act :
    (x.act D).transpose = x.act (fun a l => (D a l).transpose) := by
  induction x with
  | base => rw [act_base, act_base, Matrix.transpose_one]
  | atom => rfl
  | mul x y hx hy =>
    rw [act_mul, act_mul, ← hx, ← hy]
    rfl

lemma map_act [Semiring S] (φ : R →+* S) :
    (x.act D).map φ = x.act (fun a l => (D a l).map φ) := by
  induction x with
  | base =>
    rw [act_base, act_base]
    exact Matrix.map_one _ (map_zero _) (_root_.map_one _)
  | atom => rfl
  | mul x y hx hy =>
    rw [act_mul, act_mul, ← hx, ← hy]
    ext
    exact _root_.map_mul φ _ _

@[simp]
lemma act_ones :
    x.act (fun _ _ => (1 : Matrix _ _ R)) = 1 := by
  induction x with
  | base | atom => rfl
  | mul x y hx hy =>
    rw [act_mul, hx, hy]
    exact Matrix.one_kronecker_one

end

section

variable [CommSemiring R]
variable (D E : (a : Letter) → L → Matrix a.ι a.ι R) (x : WW L)

lemma act_muls :
    x.act (fun a l => D a l * E a l) = x.act D * x.act E := by
  induction x with
  | base => simp
  | atom => rfl
  | mul x y hx hy =>
    rw [act_mul, act_mul, act_mul, hx, hy]
    exact Matrix.mul_kronecker_mul ..

@[simps]
def actHom (R : Type*) [CommSemiring R] (x : WW L) :
    ((a : Letter) → L → Matrix a.ι a.ι R) →* Matrix x.ι x.ι R where
  toFun D := x.act D
  map_one' := act_ones x
  map_mul' D E := act_muls D E x

variable (D : (a : Letter) → L → (Matrix a.ι a.ι R)ˣ)

def actUnit (D : (a : Letter) → L → (Matrix a.ι a.ι R)ˣ) (x : WW L) :
    (Matrix x.ι x.ι R)ˣ where
  val := x.act (fun a l => D a l)
  inv := x.act (fun a l => ((D a l)⁻¹).val)
  val_inv := by rw [← act_muls]; simp
  inv_val := by rw [← act_muls]; simp

@[simp]
lemma val_actUnit :
    (x.actUnit D).val = x.act (fun a l => D a l) := rfl

@[simp]
lemma inv_actUnit :
    ((x.actUnit D)⁻¹).val = x.act (fun a l => ((D a l)⁻¹).val) := rfl

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WW
