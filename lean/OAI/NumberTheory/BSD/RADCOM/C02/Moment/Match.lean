module
public import OAI.NumberTheory.BSD.RADCOM.C02.Moment.Desk
public import OAI.NumberTheory.HeckeWeil.G.Web
public import OAI.NumberTheory.HeckeWeil.AR.CallLaw

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Moment

open OAI.NumberTheory.HeckeWeil.G OAI.NumberTheory.HeckeWeil.AR Filter MeasureTheory
open scoped ENNReal Topology

namespace Desk

variable {X Y : Plate} (D : Desk X Y)

/-- Call at initial valuation -/
def rawCall (x a : X) (t : ℝ) : ℝ :=
  D.v (x ⊔ X.lift a (-t)) - D.v x

/-- Half squared distance at initial valuation -/
def rawHalf (x a : X) : ℝ :=
  ∫ t in Set.Ioi 0, D.rawCall x a t + D.rawCall a x t

variable {Z : Type 1} [WBT Z]

/-- The realization `pt` matches prices:
error bound with residual for comparison points, exact on aligned pairs,
and sharp finite-`J` exponential moment comparison. -/
structure Match (pt : X → Z) : Prop where
  mgf {x y a} (p : D.Align x y) (ha : D.Gen a) {J} (hJ : 0 < J) :
    Integrable (fun t => Real.exp (t / J)) (displ (pt x) (pt a)) ∧
    (∫ t, Real.exp (t / J) ∂(displ (pt x) (pt a))) ≤ D.R a y J
  lower {x y a} (p : D.Align x y) (ha : D.Gen a) {b}
      (hb : b < dist (pt x) (pt a) ^ 2 / 2) :
    ∀ᶠ J in atTop, b < D.err a y J
  upper {x y a} (p : D.Align x y) (ha : D.Gen a) {b}
      (hb : dist (pt x) (pt a) ^ 2 / 2 < b) :
    ∀ᶠ J in atTop, D.err a y J < b + D.err a Y.o J
  exact {x y a b} (p : D.Align x y) (p' : D.Align a b) :
    Tendsto (D.err a y) atTop (𝓝 (dist (pt x) (pt a) ^ 2 / 2))

end Desk

variable {F : Frame} {X Y : F → Plate} {W : Web F}

/-- Tensor squared (acts on two, possibly different, tokens in a common register). -/
abbrev Double (X : F → Plate) := ∀ ⦃A : F⦄, X A → X A → X (A ▣ A)

/-- Iterate averaging on opposite diagonals and normalizing by dimension. -/
def cube (D : ∀ A, Desk (X A) (Y A)) (t : Double X) :
    ℕ → ∀ ⦃A : F⦄, X A → X A → ℝ
  | 0, A, x, a => (D A).rawHalf x a
  | n+1, _A, x, a =>
    (cube D t n (t x x) (t a a) + cube D t n (t x a) (t a x)) / 4

/-- Reconstruct the final distance from initial valuation. -/
def CubeLimit (D : ∀ A, Desk (X A) (Y A)) (t : Double X)
    (pt : ∀ ⦃A : F⦄, X A → W A) : Prop :=
  ∀ ⦃A : F⦄ ⦃x a : X A⦄, (D A).Gen x → (D A).Gen a →
    Tendsto (fun n => cube D t n x a) atTop (𝓝 (dist (pt x) (pt a) ^ 2 / 2))

/-! ## PP inputs -/

/-- Abstract block split, for the purity argument.
`mix` encodes compatibility of tensoring stacks via distances,
so we do not require naming the split on a product register. -/
structure Split (W : Web F) [Lat W] (A B C : F) where
  p : ℝ
  pos : 0 < p
  lt : p < 1
  stack : W B → W C → W A
  proj : W A → W B
  ker : W A → W C
  proj_cont : Continuous proj
  ker_cont : Continuous ker
  stack_zero : stack 0 0 = 0
  stack_len (x y) : len (stack x y) = p * len x + (1-p) * len y
  stack_shift (x y s) : stack (shift x s) (shift y s) = shift (stack x y) s
  stack_inf (x x' y y') : stack (x ⊓ x') (y ⊓ y') = stack x y ⊓ stack x' y'
  join {a b} {z : W A} (h : InCap a b z) :
    z ⊔ stack (anchor a) (anchor b) = stack (proj z) (anchor b)
  meet {a b} {z : W A} (h : InCap a b z) :
    z ⊓ stack (anchor a) (anchor b) = stack (anchor a) (ker z)
  mix (x x' y y') {E} (u v : W E) :
    dist (u ⊗ᵍ stack x y) (v ⊗ᵍ stack x' y') ^ 2 =
    p * dist (u ⊗ᵍ x) (v ⊗ᵍ x') ^ 2 + (1-p) * dist (u ⊗ᵍ y) (v ⊗ᵍ y') ^ 2

variable (D : ∀ A, Desk (X A) (Y A))

/-- An aligned axis is available. -/
def Axis [Lat W] (pt : ∀ ⦃A : F⦄, X A → W A)
    {A B C} (s : Split W A B C) : Prop :=
  ∀ t : ℝ, ∃ x y, (D A).Align x y ∧ pt x = s.stack (anchor t) 0

/-- Induction principle from density of graded presentations.
Closed property true on realized generators, true on projections of them,
and passing from both point and projection to restriction. -/
def Spanning [Lat W] (pt : ∀ ⦃A : F⦄, X A → W A) : Prop :=
  ∀ P : ∀ A : F, W A → Prop,
    (∀ A, IsClosed {z | P A z}) →
    (∀ ⦃A⦄ ⦃x : X A⦄, (D A).Gen x → P A (pt x)) →
    (∀ ⦃A B C⦄ (s : Split W A B C), Axis D pt s →
      ∀ ⦃x : X A⦄, (D A).Gen x → P B (s.proj (pt x))) →
    (∀ ⦃A B C⦄ (s : Split W A B C) (z : W A),
      P A z → P B (s.proj z) → P C (s.ker z)) →
    ∀ A z, P A z

/-- Initial-geometry distance after adjoining one auxiliary. -/
structure Auxiliary (t : Double X) (d : ∀ ⦃A : F⦄, X A → X A → ℝ) : Prop where
  nonneg {A} {x a : X A} (hx : (D A).Gen x) (ha : (D A).Gen a) : 0 ≤ d x a
  quad {A} {x a : X A} (hx : (D A).Gen x) (ha : (D A).Gen a) :
    d (t x x) (t a a) ^ 2 + d (t x a) (t a x) ^ 2 ≤ 4 * d x a ^ 2
  bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ ⦃A⦄ ⦃x a : X A⦄, (D A).Gen x → (D A).Gen a →
    (D A).rawHalf x a ≤ (d x a + K) ^ 2 / 2

/-- Requirements on a PP geometry. -/
structure Suitable [Lat W] (t : Double X) (pt : ∀ ⦃A : F⦄, X A → W A) : Prop where
  double {A} {x a : X A} (hx : (D A).Gen x) (ha : (D A).Gen a) :
    (D (A ▣ A)).Gen (t x a)
  origin (A) : pt (X A).o = 0
  ten {A} {x a : X A} (hx : (D A).Gen x) (ha : (D A).Gen a) :
    pt (t x a) = pt x ⊗ᵍ pt a
  length {A} {x : X A} (hx : (D A).Gen x) : len (pt x) = (D A).v x
  gap {A} {x a : X A} (hx : (D A).Gen x) (ha : (D A).Gen a) (s : ℝ) :
    call (pt x) (pt a) s ≤ (D A).rawCall x a s
  spanning : Spanning D pt
  approx {A} {x a : X A} (hx : (D A).Gen x) (ha : (D A).Gen a)
      {r : ℝ} (hr : dist (pt x) (pt a) ^ 2 / 2 < r) :
    ∃ d, Auxiliary D t d ∧ d x a ^ 2 / 2 < r

def Squares (t : Double X) (u : Double Y) : Prop :=
  ∀ ⦃A⦄ ⦃x a : X A⦄ ⦃y b : Y A⦄,
    (D A).Gen x → (D A).Gen a → (D A).rev.Gen y → (D A).rev.Gen b →
    ∀ ⦃J⦄, 0 < J →
      (D (A ▣ A)).Q (t x a) (u y b) J = (D A).Q x y J * (D A).Q a b J

/-- Final moment theorem schema. Conclusion written on one side;
may apply to the reversed data to obtain it for the other side. -/
def Goal : Prop :=
  ∀ {F : Frame} {X Y : F → Plate} {W V : Web F}
    [Lat W] [AllTight W] [Lat V] [AllTight V]
    {D : ∀ A, Desk (X A) (Y A)} [∀ A, (D A).Laws]
    {t : Double X} {u : Double Y}
    {pt : ∀ ⦃A : F⦄, X A → W A} {py : ∀ ⦃A : F⦄, Y A → V A},
    Suitable D t pt → Suitable (fun A => (D A).rev) u py → Squares D t u →
      TrivialCenter W ∧ (∀ A, (D A).Match (@pt A)) ∧ CubeLimit D t pt

end OAI.NumberTheory.BSD.RADCOM.Moment
