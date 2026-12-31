module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Laws

/-!
# Local roller abstraction

We work with the slot *image*: push the wide dual slot from a
larger precision by the zero-exponent radix. This avoids a global
construction of slot objects at the pre-price stage. The interface
below isolates the purely local preparation from the global argument.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First
open Mixed Filter

variable {o : OrdFrame} {T : PlaceTower}

/-- Preparation: the local slot images. -/
structure Roller (G : Engine o T) where
  image {n p F} (h : F ≤ T.K n) (v : AbovePrime (T.K n) p)
      (m : o.Axes) (W : o.Width) (f : Profile F.G) (a b : ℝ) :
    Sb (G.win n v.1 (tape F m W) a b)

namespace Roller

variable {G : Engine o T} (R : Roller G)
  (S : ∀ n, (G.ar n).Stationary)
  {n : ℕ} {p : Nat.Primes} {F : GField}
  (h : F ≤ T.K n) (v : AbovePrime (T.K n) p)
  (m l : o.Axes) (W U : o.Width)

/-- The local slot injects / appears with full length. -/
def Fits (f : Profile F.G) : Prop :=
  ∀ ⦃a b : ℝ⦄, a ≤ b →
    rk (R.image h v m W f a b) = (b-a) * (m.r F * f.mass)

local notation "D" => R.image h v

/-- Local obligations. No joint laws between sectors. -/
structure Law : Prop where
  cross {m W f g a b} : f.Step → g.Step → a ≤ b → Sees o (through T h v) f g (b-a) →
    D m W f a b ≤ D m W g a b
  active {m W f} : f.Step → Active p f W.w → R.Fits h v m W f
  strict {m W f} : f.Step → R.Fits h v m W f →
    Win.Strict (G.win n v.1 (tape F m W)) (D m W f) (m.r F * f.mass)
  clock {m W f a b} : f.Step → a ≤ b → ∀ t,
    ((S n).clock v.1 (tape F m W)).move t (D m W f a b) = D m W f (a+t) (b+t)
  away {m U W f a b i} : f.Step → a ≤ b → 0 ≤ i → i p = 0 → W.w + i.degree ≤ U.w →
    (((G.win n v.1).map (rad F m U W i)).seg a b).push (D m U f a b) = D m W f a b
  printValid : PrintValid (through T h v) o
  meet {m W f g a b} : f.Step → g.Step → a ≤ b → R.Fits h v m W (f ⊔ g) →
    rk (D m W f a b ⊓ D m W g a b) =
      m.ρ * printLimit (through T h v) o f g (b-a)
  increment {m W f} (B : Cover p f) {t a b} :
    f.Step → B.charge ≤ t → t ≤ W.w → a ≤ b →
    b-a ≤ (t-B.charge) * Real.exp B.x →
    D m W f a b ≤ G.sp n v.1 (G.index F m W (Finsupp.single p t)) a b
  loss_ge {m U f i} : f.Step → R.Fits h v m U f → 0 ≤ i → i.degree ≤ U.w →
    ∀ᶠ H in atTop, m.r F * f.moment * i p ≤
      rk (D m U f 0 H ⊓ G.sp n v.1 (G.index F m U i) 0 H)
  loss_eq {m U W f i} : f.Step → R.Fits h v m U f → R.Fits h v m W f → Hop U.w W.w i →
    ∀ᶠ H in atTop,
      rk (D m U f 0 H ⊓ G.sp n v.1 (G.index F m U i) 0 H) = m.r F * f.moment * i p
  row {m l U W f g a b} {A : Mat F m l} :
    Bound A (U.w - W.w) → f.Step → g.Step → a ≤ b →
    Steers (through T h v) A f g (b-a) →
    (((G.win n v.1).map (row U W A)).seg a b).push (D m U f a b) ≤ D l W g a b
  mono {m l U W f a b} {A : Mat F m l} :
    Bound A (U.w - W.w) → f.Step → a ≤ b → R.Fits h v m U f → R.Fits h v l W f →
    Plenty (through T h v) A f (b-a) →
    D m U f a b ⊓ (((G.win n v.1).map (First.row U W A)).seg a b).ker = ⊥

/-- A local roller for some set of primes. -/
def Works (E : Set Nat.Primes) : Prop :=
  ∀ ⦃p⦄, p ∈ E → ∀ ⦃n F⦄ (h : F ≤ T.K n) v, R.Law S h (p := p) v

variable {m W}

def Covered (E : Set Nat.Primes) (f : Profile F.G) (x : G.Slab F m W) : Prop :=
  ∀ ⦃p⦄, p ∈ E → ∀ ⦃n⦄ (h : F ≤ T.K n) (v : AbovePrime (T.K n) p)
    ⦃a b : ℝ⦄, a ≤ b → R.image h v m W f a b ≤ G.sp n v.1 x a b

/-- Input from BX shots. -/
def Shot (E : Set Nat.Primes) (C : GField → ℝ) (c : Case o) : Prop :=
  ∃ x : G.Slab c.F c.m c.W,
    rk x = c.m.r c.F * c.b.profile.mass ∧
    G.h x ≤ ↑(c.cost C) ∧ R.Covered E c.b.profile x

/-- Canonical family interpolating a slot across widths. -/
structure Route (f : Profile F.G) (x : ∀ U, G.Slab F m U) : Prop where
  finite (U : o.Width) : G.h (x U) < ⊤
  rank_le (U : o.Width) : rk (x U) ≤ m.r F * f.mass
  zoom {U W : o.Width} : W.w ≤ U.w → (G.gen.map (rad F m U W 0)).push (x U) = x W
  covered (U : o.Width) : R.Covered Set.univ f (x U)

end Roller

/-- Need a single sheet-comaximal place, for the given profiles. -/
def Separates (o : OrdFrame) : Prop :=
  ∀ {F : GField} {f g : Profile F.G}, f.Step → g.Step →
    ∃ p : Nat.Primes, ∀ ι : F →+* Cp p, printLimit ι o f g 1 = F.d * (f ⊓ g).mass

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
