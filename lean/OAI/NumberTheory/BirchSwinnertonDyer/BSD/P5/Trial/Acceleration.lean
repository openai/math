module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial.Kit


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial

open _root_.CategoryTheory CategoryTheory Real BSD.Bound BSD.SharedCat
open scoped ENNReal

def ratio (k : ℕ) : ℝ := 2 ^ (k + 1)

/-- Cutoff `a` and ratio. -/
structure Step where
  a : ℝ
  k : ℕ

def Step.next (s : Step) : ℝ := s.a / ratio s.k

/-- Parameters, independent of size and cutoff. -/
structure Motor where
  /-- Inner shift coefficient (per 32). -/
  D : ℕ → ℝ
  /-- Outer shift coefficient. -/
  H : ℕ → ℝ
  /-- Weights clearing inner steps (cumulatively). -/
  m : ℕ → ℕ
  /-- Weights clearing outer steps. -/
  d : ℕ → ℕ
  /-- Minimum size to invoke cost bounds. -/
  threshold : ℕ → ℝ
  /-- Bridge constant bounding required x-short end in cutoff units
  (relative to width-zero). -/
  β : ℝ
  /-- Constant in bridge width and multiplicity bounds. -/
  c : ℝ
  one_le_D (k) : 1 ≤ D k
  one_le_H (k) : 1 ≤ H k
  m_pos (k) : 0 < m k
  d_pos (k) : 0 < d k
  one_le_β : 1 ≤ β
  one_le_c : 1 ≤ c
  grows_D : ExpLin Nat.cast D
  grows_H : ExpLin Nat.cast H
  grows_m : ExpLin Nat.cast (fun k => log (m k))
  grows_d : ExpLin Nat.cast (fun k => log (d k))
  grows_threshold : ExpLin Nat.cast threshold

namespace Motor

def shift (P : Motor) (s : Step) := 32 * P.D s.k * s.a

def h (P : Motor) (s : Step) := P.H s.k * s.a

def G (P : Motor) := 128 * P.D 0

def weight (P : Motor) (list : ℕ → Step) (n : ℕ) :=
  ∏ i ∈ Finset.range n, P.m (list i).k

structure Fits (P : Motor) (v : ℝ) (s : Step) : Prop where
  pos : 0 < s.a
  upper : s.a ≤ exp v
  lower : s.a⁻¹ ≤ exp v
  threshold : P.threshold s.k ≤ v

end Motor

variable {C : Type*} [Category* C] [Preadditive C]

/-- Single call; x outer step and y inner list.
On x, bands start at `p` and end at `t` (short) or `z` (requested long). -/
structure Demand (K : Kit C) where
  x : K.Axis
  y : K.Axis
  step : Step
  b : K.Bg
  p : ℝ
  t : ℝ
  z : ℝ
  δ : ℝ
  list : ℕ → Step
  n : ℕ
  v : ℝ

/-- Accelerator data. -/
structure Accelerator (K : Kit C) extends Motor where
  /-- Inner jump operator on any band. -/
  M (x : K.Axis) (step : Step) (p t : ℝ) : K.L x p t ⟶ K.L x p t

variable {K : Kit C}

namespace Demand
variable (P : Motor) (e : Demand K)

/-- Inputs modest relative to size `v` (bounds at `v/4`), leaving room
at output (`v/2`) and further operations including pulse (`v`). -/
structure Ready : Prop where
  pair : K.Pair e.x e.y
  width : K.mass e.b - e.p = e.step.a
  β_le : K.mass e.b + P.β * e.step.a ≤ e.t
  shift_le : K.mass e.b + e.step.a ≤ e.t - P.h e.step
  le : e.t ≤ e.z
  δ_pos : 0 < e.δ
  δ_lt : e.δ < 1 / 2

  size : 1 ≤ e.v / 4
  step : P.Fits (e.v / 4) e.step
  bg : K.size e.b ≤ exp (e.v / 4)
  left : |e.p| ≤ exp (e.v / 4)
  right : |e.z| ≤ exp (e.v / 4)
  delta : e.δ⁻¹ ≤ exp (e.v / 4)
  list (i) (hi : i < e.n) : P.Fits (e.v / 4) (e.list i)
  count : e.n ≤ e.v / 4

  total : ∑ i ∈ Finset.range e.n, P.shift (e.list i) ≤ P.G * e.step.a
  sparse : ∀ s ⊆ Finset.range e.n, s.Nonempty →
    ∃ i ∈ s, ∑ j ∈ s, P.shift (e.list j) ≤ 4 * P.shift (e.list i)

end Demand

namespace Accelerator
variable (P : Accelerator K)

/-- Inner goal on y. -/
def many (x : K.Axis) (list : ℕ → Step) (p t : ℝ) (n : ℕ) : K.L x p t ⟶ K.L x p t :=
  match n with
  | 0 => 𝟙 _
  | i + 1 => many x list p t i ≫ P.M x (list i) p t

structure Bridge (e : Demand K) where
  /-- End x long. -/
  t' : ℝ
  /-- y background. -/
  bg : K.Bg
  /-- Start y. -/
  q : ℝ
  /-- End y short. -/
  u : ℝ
  /-- End y long. -/
  u' : ℝ
  count : ℕ

  S : K.L e.x e.p e.t ⟶ K.L e.x (e.p - P.h e.step) (e.t - P.h e.step)
  S' : K.L e.x e.p t' ⟶ K.L e.x (e.p - P.h e.step) e.z
  A : Fin count → (K.L e.x e.p e.t ⟶ K.L e.y q u)
  A' : Fin count → (K.L e.x e.p t' ⟶ K.L e.y q u')
  B : Fin count → (K.L e.y q u' ⟶ K.L e.x (e.p - P.h e.step) e.z)

variable [Price C]

/-- Properties of the bridge. -/
structure Bridge.Sound {P : Accelerator K} (R : Radius .lin) {e : Demand K} (f : P.Bridge e) :
    Prop where
  x_long : e.z ≤ f.t'
  width_lo : 2 * e.step.a ≤ K.mass f.bg - f.q
  width_hi : K.mass f.bg - f.q ≤ P.c * e.step.a
  y_short : K.mass f.bg + P.G * e.step.a + e.step.a ≤ f.u
  y_long : f.u ≤ f.u'
  fits : K.Fits (e.v / 2) f.bg e.step.a f.q f.u'
  bound : f.count ≤ (512 : ℝ)^e.n * P.c * (e.step.a + e.step.a⁻¹)

  shorten_S : K.crop e.x e.p f.t' e.p e.t ≫ f.S =
    f.S' ≫ K.crop e.x (e.p - P.h e.step) e.z (e.p - P.h e.step) (e.t - P.h e.step)
  shorten_A (i) : K.crop e.x e.p f.t' e.p e.t ≫ f.A i =
    f.A' i ≫ K.crop e.y f.q f.u' f.q f.u

  lowers : K.Sends f.S' (K.V e.x e.b ((1 - e.δ) * e.step.a) e.p f.t')
    (K.V e.x e.b e.step.next (e.p - P.h e.step) e.z)
  there (i) : K.Sends (f.A' i) (K.V e.x e.b e.step.a e.p f.t')
    (K.V e.y f.bg e.step.a f.q f.u')
  back (i) : K.Sends (f.B i)
    (K.V e.y (K.bump f.bg (P.G * e.step.a)) e.step.a f.q f.u')
    (K.V e.x e.b e.step.a (e.p - P.h e.step) e.z)

  cancel : P.weight e.list e.n • f.S' +
      ∑ i, f.A' i ≫ P.many e.y e.list f.q f.u' e.n ≫ f.B i =
    (P.weight e.list e.n * P.d e.step.k) • K.crop e.x e.p f.t' (e.p - P.h e.step) e.z

  supp_S : K.Supp e.x e.y f.S
  supp_A (i) : K.Supp e.x e.y (f.A i)
  supp_B (i) : K.Supp e.x e.y (f.B i)
  price_S : R.For e.v f.S
  price_A (i) : R.For e.v (f.A i)
  price_B (i) : R.For e.v (f.B i)

/-- Jump and transport input to trials. -/
structure Laws : Prop where
  shorten (x) {s : Step} (ha : 0 < s.a) {p t u} (h : p ≤ t) (h' : t ≤ u) :
    K.crop x p u p t ≫ P.M x s p t = P.M x s p u ≫ K.crop x p u p t
  tail (x) {s : Step} (ha : 0 < s.a) {p q t} (h : p ≤ q) (h' : q ≤ t) :
    K.crop x q t p t ≫ P.M x s p t = P.M x s q t ≫ K.crop x q t p t
  lowers (x) {s : Step} (ha : 0 < s.a) {b p t} (hp : p ≤ K.mass b) (ht : p ≤ t) :
    K.Sends (P.M x s p t) (K.V x b s.a p t) (K.V x (K.bump b (P.shift s)) s.next p t)
  supp {x y} (h : K.Pair x y) {s : Step} (ha : 0 < s.a) {p t} (hp : p ≤ t) :
    K.Supp x y (P.M x s p t)
  cheap : ∃ R : Radius .lin, ∀ {v}, 1 ≤ v → ∀ x {s}, P.Fits v s →
    ∀ {p t}, p ≤ t → |p| ≤ exp v → |t| ≤ exp v → R.For v (P.M x s p t)

  bridges : ∃ R : Radius .lin, ∀ e : Demand K,
    e.Ready P.toMotor → ∃ f : P.Bridge e, f.Sound R

end Accelerator
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial
