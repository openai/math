module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Smith

/-!
# Free syntax of yearly tests
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart

open CategoryTheory.Langlands
open LatticeModifications PIT Supply
open scoped Ac

inductive Asset where
  | unit
  | aux (r : ℝ)
  | coin (A : Tokens)
  | mul (a b : Asset)

set_option autoImplicit true in
set_option backward.isDefEq.respectTransparency.types false in
inductive Form (P : Set Tokens) : Grade → Asset → Asset → Type
  | coin (A) : A ∈ P → Form P (deg A) (.coin A) (.coin A)
  | id (a) : Form P 0 a a
  | zero : Form P g a b
  | add : Form P g a b → Form P g a b → Form P g a b
  | smul : ℚ → Form P g a b → Form P g a b
  | seq : Form P g a b → Form P h b c → (g + h = k) → Form P k a c
  | wl (c) : Form P g a b → Form P g (.mul c a) (.mul c b)
  | wr : Form P g a b → (c : Asset) → Form P g (.mul a c) (.mul b c)

variable {P : Set Tokens} {a b : Asset} {g : Grade}
variable {B : Bench} {R : Graded B.N Grade} (x : Smith R)

def Smith.obj (x : Smith R) : Asset → B.N
  | .unit => tUnit _
  | .aux r => x.aux r
  | .coin A => (x.coin A).carrier
  | .mul a b => x.obj a ⊗ₒ x.obj b

def Smith.eval (x : Smith R) {a b : Asset} {g : Grade} (f : Form P g a b) : Car R B.A g (x.obj a) (x.obj b) :=
  match f with
  | .coin A _ => Car.mk (B.F.map ((x.coin A).val ≫ₐ (tBraid ..).hom))
  | .id _ => Car.pure _ _ (aid _)
  | .zero => 0
  | .add f g => x.eval f + x.eval g
  | .smul q f => q • x.eval f
  | .seq f g e => (x.eval f).thenTo (x.eval g) e
  | .wl _ f => (x.eval f).whiskL _
  | .wr f _ => (x.eval f).whiskR _

structure Diagram where
  idx : Fidx
  g : idx → Grade
  a : idx → Asset

@[instance_reducible]
def Diagram.obj (d : Diagram) (x : Smith R) : Pkt B.N Grade :=
  ⟨d.idx, fun i => ⟨d.g i, x.obj (d.a i)⟩⟩

abbrev Sketch (P : Set Tokens) (d e : Diagram) :=
  ∀ i j, Form P (e.g j - d.g i) (d.a i) (e.a j)

def Smith.paint {d e : Diagram} (f : Sketch P d e) :
    Mat R B.A (d.obj x) (e.obj x) :=
  fun i j => x.eval (f i j)

/-- Bridge to drawings when the packet types agree only up to equality. -/
inductive Smith.Paints (x : Smith R) {d e : Diagram} (f : Sketch P d e) :
    {p q : Pkt B.N Grade} → Mat R B.A p q → Prop
  | mk : x.Paints f (x.paint f)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
