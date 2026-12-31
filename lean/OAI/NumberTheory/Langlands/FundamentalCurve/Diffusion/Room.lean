module

public import OAI.LieTheory.Langlands.SmoothDefs
public import OAI.NumberTheory.Langlands.TimeGroup.Scale
public import OAI.NumberTheory.Langlands.Profile.Basic

/-!
# Inputs to vanishing of diffusion

`Room` abstracts just the algebraic inputs from a pair of tapes. Work in primal orientation.
`WaveBounds` collects the relevant estimates from the wave formula for energy.
-/

@[expose] public section

noncomputable section

open Set Function MeasureTheory Filter Topology
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion

open LieTheory.Langlands

open TimeGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsMatrixLie G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- Axis along which energy is measured (slice fixing the other axis). The coordinates
are x and y=r*x; in relative rectangles the jet is over the x-coordinate. -/
inductive Axis where
  | x
  | y
deriving DecidableEq

def Axis.pair (i : Axis) {α : Type*} (active passive : α) : α × α :=
  match i with
  | .x => (active, passive)
  | .y => (passive, active)

/-- Finite difference along a compact-group direction. Both rules induce
the same left invariant difference r ↦ r * v. -/
def Axis.move (i : Axis) (v passive active : TimeGroup G) : TimeGroup G :=
  match i with
  | .x => v⁻¹ * active
  | .y => active * passive⁻¹ * v * passive

/-- Smooth and broad. -/
structure Fits (w : ℝ) (a : Profile G) : Prop where
  smooth : Smooth a
  mass_lt : a.mass < w

/-- Sequence of spectral direction fields (possibly empty). -/
structure Frame (G : Type*) [Group G] [TopologicalSpace G] where
  n : ℕ
  v : Fin n → LieAlg G

namespace Frame

variable (F : Frame G)

def path (j : Fin F.n) (s : ℝ) : TimeGroup G :=
  (1, LieAlg.exp (s • F.v j))

def left (j : Fin F.n) (f : TimeGroup G → ℝ) (z : TimeGroup G) : ℝ :=
  deriv (fun s => f (z * F.path j s)) 0

def right (j : Fin F.n) (f : TimeGroup G → ℝ) (z : TimeGroup G) : ℝ :=
  deriv (fun s => f (F.path j s * z)) 0

def dir (f : TimeGroup G → ℝ) (z : TimeGroup G) : ℝ :=
  (scale z / 2) * ∑ j, (F.left j f z)^2

def step (i : Axis) (s : ℝ) (passive : TimeGroup G) (f : TimeGroup G → ℝ) (z : TimeGroup G) : ℝ :=
  (scale z / 2) * ∑ j, ((f (i.move (F.path j s) passive z) - f z)/s)^2

end Frame

/-- Wave estimate inputs. E is spectral energy of the signal. -/
structure WaveBounds (F : Frame G) (E : Profile G → ℝ≥0∞) : Prop where
  smooth {a} : Smooth a.toFun → E a ≠ ∞
  add (a b) : E (a+b) ≤ 2 * (E a + E b)
  smul (c : NNReal) (a) : E (c • a) = (c : ℝ≥0∞)^2 * E a
  small (a : Profile G) :
    ∃ (U : Set (TimeGroup G)), IsOpen U ∧ tsupport a ⊆ U ∧
      ∃ (f : ℕ → Profile G) (C : ℝ), Tendsto (fun n => E (f n)) atTop (𝓝 0) ∧

        ∀ n, Smooth (f n) ∧ (f n).mass ≤ C ∧ (f n).moment ≤ C ∧ a ≤ f n ∧
          EqOn (f n) (f 0) U
  upper (c : Profile G) :
    ∃ err : ℝ → ℝ, Tendsto (fun B => err B / B^2) atTop (𝓝 0) ∧
      ∀ B, 1 ≤ B → ∀ a : Profile G, Smooth a → a ≤ c → (∀ z, ‖leftD a z‖ ≤ B) →
        (E a).toReal ≤ (∫ z, F.dir a z ∂kappa G) + err B
  lower (c : Profile G) : ∃ C : ℝ, ∀ (i : Axis) (s : ℝ), 0 < s → ∀ (passive) (a : Profile G),
    Continuous a → a ≤ c →
      ENNReal.ofReal ((∫ z, F.step i s passive a z ∂kappa G) - C) ≤ E a

/-- Cost on one packet (only use on smooth profiles). -/
def charge (E : Profile G → ℝ≥0∞) (w : ℝ) (a : Profile G) : ℝ :=
  (w - a.mass)*a.moment + (E a).toReal

/-- A room for triangle cutting.

Modeled as:
* `Cut` rational cuts in T_y ⊗ T_x.
* `price` negative degree less n times codimension.
* `rect i a b X` means X contains rectangle K(a) on i times K(b) on passive axis.
* `jet g f` primal x-jet at g of y-coefficient K(f).
* `reg` Lipschitz regularizations of packet cost.
* `pot` slicing potential.
-/
structure Room (E : Profile G → ℝ≥0∞) (w : ℝ) where
  Cut : Type
  [lattice : Lattice Cut]

  price : ℕ → Cut → ℝ
  rect : Axis → Profile G → Profile G → Cut → Prop
  jet : Profile G → Profile G → Cut
  reg : ℕ → Profile G → ℝ
  pot : Axis → ℕ → Cut → Profile G → ℝ
  submod (n X Y) :
    price n (X ⊓ Y) + price n (X ⊔ Y) ≤ price n X + price n Y
  flip {a b X} :
    rect .x a b X ↔ rect .y b a X
  mono {i a b X a' b' Y} :
    rect i a b X → a ≤ a' → b ≤ b' → X ≤ Y → rect i a' b' Y
  inf {i a b X Y} :
    rect i a b X → rect i a b Y → rect i a b (X ⊓ Y)
  paste {i a a' b X} :
    rect i a b X → rect i a' b X → (a ⊔ a').mass < w → rect i (a ⊓ a') b X
  compare {g f} : Fits w g → Fits w f →
    ∀ {a b : Profile G}, Continuous a → Continuous b → a.mass < w → b.mass < w →
      ∀ {δ : ℝ}, 0 < δ →
      (∀ x r, a x < g x → 0 < f r →
        g x - a x + scale r * f r + δ ≤ scale r * b (r * x)) →
      rect .x a b (jet g f)
  cross {g g' f f'} : Fits w g → Fits w g' → Fits w f → Fits w f' →
    g' ≤ g → f ≤ f' →
    jet g f ⊔ jet g' f' = jet g' f
  jet_price {g f} : Fits w g → Fits w f →
    ∀ n, price n (jet g f) = f.mass*(charge E w g - n*g.mass) + g.moment*charge E w f

  reg_cont (n) : Continuous (reg n)
  reg_mono {m n} : m ≤ n → ∀ a, reg m a ≤ reg n a
  reg_nonneg (n a) : 0 ≤ reg n a
  reg_dense {a : Profile G} : a.mass < w →
    ∀ r : ℝ, ENNReal.ofReal r < E a → ∃ n, r < reg n a
  pot_zero (i n X) : pot i n X 0 = price n X
  pot_bound {b} : Fits w b → ∀ {i X}, rect i 0 b X →
    ∀ n, -(w^2 * b.moment) ≤ pot i n X b
  pot_step {u z} : Fits w u → Fits w z → u ≤ z →
    ∀ {i a b X}, rect i a b X → a.mass < w → (b ⊔ z).mass < w →
    (∀ y, u y < z y → b y ≤ u y) →
    ∀ n,
      (z.mass - u.mass)*(reg n a - n*a.mass) - w*(E z).toReal ≤
        pot i n X u - pot i n X z

attribute [instance] Room.lattice

/-- Abstract triangle lemma goal. -/
def Vanishes (F : Frame G) (E : Profile G → ℝ≥0∞) : Prop :=
  WaveBounds F E → (∀ w : ℝ, 0 < w → Nonempty (Room E w)) → ∀ j, F.v j = 0

end OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion
