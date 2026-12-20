module

public import OAI.NumberTheory.BSD.C02.Studio.Paint
public import OAI.NumberTheory.BSD.C02.PriceSpace.Defs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02

open HeckeWeil.AR MeasureTheory

universe u
variable {I : Type u} {K S : Type} [Field K]
variable {a : Atmos I K} {C : Catalog S} {P : Panel a C}
variable [CharZero K] [a.Air]

namespace Paint

/-- Interpretation of generators, algebraic part. -/
structure Readout (p : Paint P) (W : WOps a C) where
  rep {R A} : P.T R A → W R A
  rep_mono {R A} {x y : P.T R A} (hx : p.Gen x) (hy : p.Gen y) :
    x ≤ y → rep x ≤ rep y
  rep_o (R A) : rep (P.o R A) = 0
  rep_act {R A B} (g : Change a A B) {x : P.T R A} (hx : p.Gen x) :
    rep (P.act g x) = W.act g (rep x)
  rep_shift {R A} {x : P.T R A} (hx : p.Gen x) (t : ℝ) :
    rep (P.shift x t) = shift (rep x) t
  rep_sum {R A B} (h : Row.Match a.U A B)
    {x : P.T R A} {y : P.T R B} (hx : p.Gen x) (hy : p.Gen y) :
    rep (P.sum x y) = W.sum h (rep x) (rep y)
  rep_via {R T A} (i : Rack.Iso R T) {x : P.T R A} (hx : p.Gen x) :
    rep (P.via i x) = W.via i (rep x)
  rep_ten {R T A B} {x : P.T R A} {y : P.T T B} (hx : p.Gen x) (hy : p.Gen y) :
    rep (P.ten x y) = W.ten (rep x) (rep y)

variable (p : Paint P)

/-- Raw (V₀) call. -/
def call₀ {R : Rack C} {A : Row I} (x y : P.T R A) (t : ℝ) : ℝ :=
  p.v (x ⊔ P.shift y (-t)) - p.v x

/-- Raw (V₀) squared distance. -/
def cost₀ {R : Rack C} {A : Row I} (x y : P.T R A) : ℝ :=
  2 * ((∫ t in Set.Ioi 0, p.call₀ x y t) + ∫ t in Set.Ioi 0, p.call₀ y x t)

/-- Realization of the V₀ metric with no tensor-product requirement. -/
structure Capture (R : Rack C) (A : Row I) where
  X : Type (max 1 u)
  [bt : BT X]
  rate_one : rate X = 1
  f : P.T R A → X
  f_o : f (P.o R A) = 0
  len_f {x} (hx : p.Gen x) : len (f x) = p.v x
  call_f {x y} (hx : p.Gen x) (hy : p.Gen y) (t) : call (f x) (f y) t = p.call₀ x y t
  dist_sq_f {x y} (hx : p.Gen x) (hy : p.Gen y) : dist (f x) (f y) ^ 2 = p.cost₀ x y

attribute [instance] Capture.bt

/-- Two-copy amplification proxy (units of squared distance). -/
structure Proxy where
  δ {R A} : P.T R A → P.T R A → ℝ
  nonneg {R A} (x y : P.T R A) : 0 ≤ δ x y
  upper (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, ∀ {R A} {x y : P.T R A}, p.Gen x → p.Gen y →
      p.cost₀ x y ≤ (1 + ε) * δ x y + c
  double {R A} {x y : P.T R A} (hx : p.Gen x) (hy : p.Gen y) :
    δ (P.ten x x) (P.ten y y) + δ (P.ten x y) (P.ten y x) ≤ 4 * δ x y

end Paint

namespace Panel

/-- Two presentations with equation blocks kept apart and outputs merged. -/
def overlap (P : Panel a C) {R : Rack C} {E D O : Row I}
    (x : P.T R (E+O)) (y : P.T R (D+O)) : P.T R (E+D+O) :=
  P.post ((Mat.inl a E D).block 1) x ⊔ P.post ((Mat.inr a E D).block 1) y

end Panel

namespace Paint

variable (p : Paint P)

def total {R : Rack C} {A : Row I} (x : P.T R A) : ℝ := Row.wt a.U A * p.v x

/-- V₀ call on a presentation and its row translate. -/
def actionCall₀ {R : Rack C} {E O : Row I} (x : P.T R (E+O)) (g : Change a O O) (t : ℝ) :
    ℝ :=
  let x' := P.shift x (-t)
  let y := P.act ((Change.refl a E).sum g) x'
  (p.total (P.overlap x y) - p.total x - p.total (P.post (Mat.fst a E O) x')) / Row.wt a.U O

/-- Probe: adjoin a generator and take a call against a row translate. -/
structure Probe (A : Row I) where
  T : Rack C
  B : Row I
  y : P.T T B
  hy : p.Gen y
  g : Change a (A*B) (A*B)
  t : ℝ

/-- Canonical reshaping after tensoring a presentation with a generator,
with spectator enlarged output. -/
abbrev spectIso (E D A B : Row I) : Row.Iso ((E+D*A)*B) (E*B+D*(A*B)) :=
  (Row.sumProd _ _ _).trans ((Row.Iso.refl _).sum (Row.prodAssoc _ _ _))

def profile₀ {R : Rack C} {E D A : Row I} (x : P.T R (E+D*A)) (q : p.Probe A) : ℝ :=
  p.actionCall₀ (P.act (.perm a (spectIso E D A q.B)) (P.ten x q.y))
    ((Change.refl a D).prod q.g) q.t

def profiles₀ (A : Row I) : Set (p.Probe A → ℝ) :=
  {f | ∃ (R : Rack C) (E D : Row I) (x : P.T R (E+D*A)),
    Row.Match a.U E (D*A) ∧ p.Good x ∧ f = p.profile₀ x}

variable {p}

def Readout.profile {W : WOps a C} [WCore W] (D : p.Readout W)
    {R : Rack C} {A : Row I} (x : W R A) (q : p.Probe A) : ℝ :=
  let z := W.ten x (D.rep q.y)
  call z (W.act q.g z) q.t

variable (p)

/-- Recovery in a WCore. -/
structure Recovery (W : WOps a C) [WCore W] extends p.Readout W where
  len_rep {R A} {x : P.T R A} (hx : p.Gen x) : len (rep x) = p.v x
  call_le {R A} {x y : P.T R A} (hx : p.Gen x) (hy : p.Gen y) (t) :
    call (rep x) (rep y) t ≤ p.call₀ x y t
  dist_sq_le {R A} {x y : P.T R A} (hx : p.Gen x) (hy : p.Gen y) :
    dist (rep x) (rep y) ^ 2 ≤ p.cost₀ x y
  capture (R A) : Nonempty (p.Capture R A)
  call₀_sq_le {R A} {x y : P.T R A} (hx : p.Gen x) (hy : p.Gen y) :
    p.call₀ x y 0 ^ 2 ≤ p.cost₀ x y
  d1₀_sq_le {R A} {x y : P.T R A} (hx : p.Gen x) (hy : p.Gen y) :
    (p.call₀ x y 0 + p.call₀ y x 0) ^ 2 ≤ p.cost₀ x y
  induct {R} (L : ∀ {A}, W R A → Prop)
    (closed : ∀ {A}, IsClosed {x : W R A | L x})
    (pr : ∀ {A B} (h : Row.Match a.U A B) {x : P.T R (A+B)}, p.Gen x → L (W.pr h (rep x)))
    (res : ∀ {A B} (h : Row.Match a.U A B) {x : W R (A+B)},
      L x → L (W.pr h x) → L (W.res h x)) :
    ∀ {A} (x : W R A), L x
  proxy {R A} {x y : P.T R A} (hx : p.Gen x) (hy : p.Gen y) (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : p.Proxy, Q.δ x y ≤ dist (rep x) (rep y) ^ 2 + ε
  approx {R A} (x : W R A) : toReadout.profile x ∈ closure (p.profiles₀ A)

end Paint

class RecoveryAPI : Prop where
  exists_recovery {I : Type 1} {K S : Type} [Field K] {a : Atmos I K} {C : Catalog S}
    [CharZero K] [a.Air] {P : Panel a C} (p : Paint P) [p.Valid] :
    ∃ (W : WOps a C) (_ : WCore W), Nonempty (p.Recovery W)

end OAI.NumberTheory.BSD.C02
