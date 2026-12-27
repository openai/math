module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.StatementsSACSections
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Pencil

/-!
# Expressions and sensors
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC

open CategoryTheory Limits MonoidalCategory

attribute [local instance 2000] Preorder.smallCategory
attribute [local instance] joinSet meetSet

variable {C : Type 1} [SmallCategory C] [Abelian C] [MonoidalCategory C] [Length C]
variable (W : Pole ⥤ C)

/-- A system of bounded jet flags, restricting from every larger pole. -/
structure Jets where
  level (A : Pole) (s : Slot) (x : s.P.Point) (t : ℝ) : Subobject (W.obj A)
  antitone (A s x) : Antitone (level A s x)
  left (A s x t) : level A s x t = ⨅ r, ⨅ (_ : r < t), level A s x r
  full (A s x) : level A s x 0 = ⊤
  bound (A s x t) : (s.a : ℝ) < t → level A s x t = ⊥
  restricts {A B} (h : A ≤ B) (s x t) :
    (Subobject.pullback (inc W h)).obj (level B s x t) = level A s x t

/-- Flag expressions, in variables from M. -/
inductive Expr (M : Type*) where
  | atom (m : M)
  | const (c : ℝ)
  | shift (e : Expr M) (c : ℝ)
  | scale (e : Expr M) (c : ℝ) (pos : 0 < c)
  | inf (e f : Expr M)
  | add (e f : Expr M)

namespace Expr

variable {M : Type*} {X : C} (v : M → ℝ → Subobject X)

/-- Weak levels; in `add`, the flag sum formula (dual form). -/
def weak : Expr M → ℝ → Subobject X
  | .atom m, t => v m t
  | .const c, t => if t ≤ c then ⊤ else ⊥
  | .shift e c, t => weak e (t-c)
  | .scale e c _, t => weak e (t/c)
  | .inf e f, t => weak e t ⊓ weak f t
  | .add e f, t =>
    ⨅ r, ⨅ s, ⨅ (_ : r+s < t), weak e r ⊔ weak f s

def strict (e : Expr M) (t : ℝ) :=
  ⨆ s, ⨆ (_ : t < s), weak v e s

def UsesOnly (p : M → Prop) : Expr M → Prop
  | .atom m => p m
  | .const _ => True
  | .shift e _ | .scale e _ _ => UsesOnly p e
  | .inf e f | .add e f => UsesOnly p e ∧ UsesOnly p f

end Expr

/-! ## Sensors on tensor rectangles -/

variable {W} (J : Jets W)

abbrev TestLabel := Cell ⊕ ((s : Slot) × s.P.Point)

def probe (A : Pole) : TestLabel → ℝ → Subobject (W.obj A)
  | .inl c, t => lower W A (Drop.nonneg ⟨c,t⁺,posPart_nonneg t⟩)
  | .inr ⟨s,x⟩, t => J.level A s x t

section
variable {I : Type} [Finite I] (A : I → Pole)

def box (u : ∀ i, Subobject (W.obj (A i))) : Subobject (rectangle W A) :=
  imageSubobject (tensorMap fun i => (u i).arrow)

open Classical in
def cylinder (m : I × TestLabel) (t : ℝ) : Subobject (rectangle W A) :=
  box A (Function.update (fun _ => ⊤) m.1 (probe J (A m.1) m.2 t))

/-- Gap closure of the expression levels. -/
def Sensor (u : Subobject (rectangle W A)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ e : Expr (I × TestLabel), ∃ t,
    gap u (e.weak (cylinder J A) t) < ε ∨ gap u (e.strict (cylinder J A) t) < ε

end


namespace Protocol

def entropy {α : Type*} [Fintype α] (p : α → ℝ) : ℝ :=
  ∑ a, p a * (-Real.log (p a))

variable {Ω O : Type*} {Y : O → Type*} [Fintype Ω] [LinearOrder O]

open Classical in
def event (p : Ω → ℝ) (P : Ω → Prop) : ℝ :=
  ∑ x, if P x then p x else 0

def surprise (p : Ω → ℝ) (y : Ω → ∀ o, Y o) (o : O) (x : Ω) : ℝ :=
  Real.log (event p fun z => ∀ j < o, y z j = y x j) -
  Real.log (event p fun z => ∀ j ≤ o, y z j = y x j)

/-- Entropy of output `o` conditioned on the preceding outputs. -/
def charge (p : Ω → ℝ) (y : Ω → ∀ o, Y o) (o : O) : ℝ :=
  ∑ x, p x * surprise p y o x

end Protocol

open Classical in
/-- General entropy inequality. Use input alphabets restricted to the
support of each independent input variable. -/
def EntropyIneq {S : Type*} (w : Finset S → ℝ) : Prop :=
  ∀ ⦃I O : Type⦄ [Fintype I] [Fintype O] [LinearOrder O]
    (A : I → Finset S) (B : O → Finset S)
    (X : I → Type) (Y : O → Type) [∀ i, Fintype (X i)]
    (p : ∀ i, X i → ℝ) (y : (∀ i, X i) → ∀ o, Y o),
    (∀ i x, 0 < p i x) → (∀ i, ∑ x, p i x = 1) →
    Function.Injective y →
    (∀ o s, s ∈ B o → ∀ x z, (∀ i, s ∈ A i → x i = z i) →
      (∀ j < o, y x j = y z j) → y x o = y z o) →
      ∑ i, w (A i) * Protocol.entropy (p i) ≤
        ∑ o, w (B o) * Protocol.charge (fun x => ∏ i, p i (x i)) y o

def EntropyLaw : Prop :=
  ∀ (I : Type) [Finite I] [Nonempty I] (A : I → Pole)
    (S : Type) [Finite S] (u : S → Subobject (rectangle W A)),
    (∀ i, Sensor J A (u i)) →
      EntropyIneq (fun s => size (s.inf u))

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC
