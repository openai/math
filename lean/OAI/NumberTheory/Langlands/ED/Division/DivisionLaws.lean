module

public import OAI.NumberTheory.Langlands.ED.Division
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Coherence laws for division-line arrows

`Division.Laws` is an interface stating just the algebraic laws and Künneth
formula needed in working with arrows. We express coherence via
a multiplicative symbol in `Sec d` (sections tagged with their width);
for an arrow `f : L_W → L_V` we use its underlying section in width `V-W`.
This makes it convenient to manipulate arrows without explicitly transporting
them along identities between widths.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Division

open scoped TensorProduct Classical

variable [Division]
variable {d e : Type} [Fintype d] [Fintype e]

/-- A section tagged with its width. -/
structure Sec (d : Type) [Fintype d] where
  width : Width d
  arr : Arrow 0 width

/-- Transport. -/
def castArrow {W W' V V' : Width d} (h : W = W') (h' : V = V') :
    Arrow W V → Arrow W' V' :=
  by subst_vars; exact fun f => f

/-- The section underlying an arrow. -/
def symbol {W V : Width d} (f : Arrow W V) : Sec d :=
  ⟨V + -W, castArrow (add_neg_cancel W) rfl (tensor f (id (-W)))⟩

instance : One (Sec d) := ⟨⟨0, id 0⟩⟩

instance : Mul (Sec d) :=
  ⟨fun a b => ⟨a.width + b.width, castArrow (zero_add _) rfl (tensor a.arr b.arr)⟩⟩

/-- Substitution on symbols. -/
def changeVars (T : Matrix d e GaussRat) (x : Sec d) : Sec e :=
  symbol (pull T x.arr)

/-- Coherence, linearity and Künneth for arrows. -/
class Laws : Prop where
  symbol_injective {d : Type} [Fintype d] {W V : Width d} :
    Function.Injective (symbol (W := W) (V := V))
  sec_one_mul {d : Type} [Fintype d] (x : Sec d) : 1 * x = x
  sec_comm {d : Type} [Fintype d] (x y : Sec d) : x * y = y * x
  sec_assoc {d : Type} [Fintype d] (x y z : Sec d) : (x * y) * z = x * (y * z)
  symbol_id {d : Type} [Fintype d] (W : Width d) :
    symbol (id W) = 1
  symbol_comp {d : Type} [Fintype d] {W V U : Width d} (f : Arrow W V) (g : Arrow V U) :
    symbol (comp f g) = symbol f * symbol g
  symbol_tensor {d : Type} [Fintype d] {W V U X : Width d} (f : Arrow W V) (g : Arrow U X) :
    symbol (tensor f g) = symbol f * symbol g
  symbol_pull {d e : Type} [Fintype d] [Fintype e] (T : Matrix d e GaussRat)
      {W V : Width d} (f : Arrow W V) :
    symbol (pull T f) = changeVars T (symbol f)
  symbol_box {d e : Type} [Fintype d] [Fintype e] [DecidableEq d] [DecidableEq e]
      {W V : Width d} {U X : Width e} (f : Arrow W V) (g : Arrow U X) :
    symbol (box f g) =
      changeVars (Matrix.fromCols 1 0) (symbol f) * changeVars (Matrix.fromCols 0 1) (symbol g)

  symbol_s {d : Type} [Fintype d] [DecidableEq d] (W : Width d) (i : d) :
    symbol (s W i) =
      changeVars (Matrix.of fun _ => Pi.single i 1) (symbol (s (d := Unit) 0 ()))
  symbol_t {d : Type} [Fintype d] [DecidableEq d] (W : Width d) (i : d) :
    symbol (t W i) =
      changeVars (Matrix.of fun _ => Pi.single i 1) (symbol (t (d := Unit) 0 ()))
  changeVars_one {d e : Type} [Fintype d] [Fintype e] (T : Matrix d e GaussRat) :
    changeVars T 1 = 1
  changeVars_mul {d e : Type} [Fintype d] [Fintype e] (T : Matrix d e GaussRat) (x y : Sec d) :
    changeVars T (x * y) = changeVars T x * changeVars T y
  changeVars_id {d : Type} [Fintype d] [DecidableEq d] (x : Sec d) : changeVars 1 x = x
  changeVars_changeVars {d e e' : Type} [Fintype d] [Fintype e] [Fintype e']
      (T : Matrix d e GaussRat) (U : Matrix e e' GaussRat) (x : Sec d) :
    changeVars U (changeVars T x) = changeVars (T * U) x
  add_comp {d : Type} [Fintype d] {W V U : Width d} (f f' : Arrow W V) (g : Arrow V U) :
    comp (f + f') g = comp f g + comp f' g
  comp_add {d : Type} [Fintype d] {W V U : Width d} (f : Arrow W V) (g g' : Arrow V U) :
    comp f (g + g') = comp f g + comp f g'
  smul_comp {d : Type} [Fintype d] {W V U : Width d} (a : K0) (f : Arrow W V) (g : Arrow V U) :
    comp (a • f) g = a • comp f g
  comp_smul {d : Type} [Fintype d] {W V U : Width d} (a : K0) (f : Arrow W V) (g : Arrow V U) :
    comp f (a • g) = a • comp f g
  pull_add {d e : Type} [Fintype d] [Fintype e] (T : Matrix d e GaussRat)
      {W V : Width d} (f g : Arrow W V) : pull T (f + g) = pull T f + pull T g
  pull_smul {d e : Type} [Fintype d] [Fintype e] (T : Matrix d e GaussRat)
      {W V : Width d} (a : K0) (f : Arrow W V) : pull T (a • f) = a • pull T f
  scalar_bijective {d : Type} [Fintype d] (W : Width d) :
    Function.Bijective (fun a : K0 => a • id W)
  kunneth {d e : Type} [Fintype d] [Fintype e] (W V : Width d) (U X : Width e) :
    ∃ f : (Arrow W V ⊗[K0] Arrow U X) ≃ₗ[K0] Arrow (W.sum U) (V.sum X),
      ∀ g h, f (g ⊗ₜ[K0] h) = box g h

end OAI.NumberTheory.Langlands.ED.Division
