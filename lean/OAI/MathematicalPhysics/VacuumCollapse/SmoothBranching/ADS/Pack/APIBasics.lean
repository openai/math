module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Base

/-!
# Conventions for statements in packet calculus

* Bandwidth conditions are separate from amplitude conditions.
  The latter are typically uniform (`Price` on functions) or L².
* We often need regularity on varying families. `Arc` on function types
  tests each value for holomorphy. Liftability is instead joint with the
  variables of the packet itself: `LiftPacket`.
* `Narrow`: cell width u with known exponent U.
* `RadSmall`: a bandwidth and an amplitude condition together, for the
  statements of asymptotic formulas.
* `CLinOn`, `CAntiOn`: linear and antilinear on an indicated domain.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc
open scoped ComplexConjugate

variable [Zoom]

/-- Joint liftability, testing on a set of parameters. -/
abbrev LiftPacket {X R A B R' S : Type} [Reps X R] [Reps A R'] [Reps B S]
    (f : X → A → B) (s : Set X) : Prop :=
  LiftsOn (Function.uncurry f) (Prod.fst ⁻¹' s)

/-- Closed under approximation to arbitrarily high price. -/
def ClosedPack {A : Type} [Sub A] [Prices A] (P : A → Prop) : Prop :=
  ∀ ⦃x⦄, (∀ a, ∃ y, P y ∧ Price a (x-y)) → P x

/-- Cell width u with lower bound on its valuation, and also giving
the valuation as U. We give the lower bound even when the conclusion
makes the exact valuation unimportant. -/
structure Narrow (a U : ℝ) (u : K) : Prop where
  pos : 0 < u
  exactPrice : ExactPrice U u
  width : a ≤ U

theorem Narrow.mono {a b U : ℝ} {u : K}
    (h : Narrow b U u) (hab : a ≤ b) : Narrow a U u :=
  ⟨h.pos, h.exactPrice, hab.trans h.width⟩

theorem Narrow.price {a U : ℝ} {u : K} (h : Narrow a U u) :
    Price a u := h.exactPrice.price.mono h.width

/-- Time gaps avoid both coincidences. -/
def Across (p : ℝ) (q q' : K) : Prop :=
  Low p (K.sin (q-q'))

theorem Across.mono {p r : ℝ} {q q' : K} (h : Across p q q') (hpr : p ≤ r) :
    Across r q q' := Low.mono h hpr

theorem Across.symm {p : ℝ} {q q' : K} (h : Across p q q') :
    Across p q' q := by
  rw [Across, ← neg_sub, K.sin_neg]
  exact Low.neg h

/-- Soft, helicity constraint and supported on some annulus. -/
def RadNice (x : Rad) : Prop := ∃ p, RadBand p x

/-- Also with pointwise amplitude bound. -/
structure RadSmall (p : ℝ) (x : Rad) : Prop extends RadBand p x where
  price : Price (-p) x

section

variable {p r : ℝ} {x : Rad}

theorem RadBand.mono (h : RadBand p x) (hpr : p ≤ r) : RadBand r x :=
  ⟨h.band.mono hpr hpr, h.helic, fun z hn => (h.annular z hn).mono hpr⟩

theorem RadSmall.mono (h : RadSmall p x) (hpr : p ≤ r) : RadSmall r x :=
  ⟨h.toRadBand.mono hpr, h.price.mono (neg_le_neg hpr)⟩

theorem RadBand.nice (h : RadBand p x) : RadNice x := ⟨_, h⟩

theorem RadNice.ess (h : RadNice x) : ess x :=
  let ⟨_, he⟩ := h
  he.ess

theorem Pos.softZ {a : WallOsc} (ha : Pos a) : SoftZ a := ha.1
theorem Pos.chiral {a : WallOsc} (ha : Pos a) : chiral a := ha.2

end

/-! ## Linearity -/

section

variable {A B : Type} [AddCommGroup A] [AddCommGroup B] [Module KC A] [Module KC B]

/-- KC-linearity (on inputs satisfying P). -/
structure CLinOn (P : A → Prop) (f : A → B) : Prop where
  zero : f 0 = 0
  combo : ∀ {x y}, P x → P y → ∀ c d : KC,
    f (c • x + d • y) = c • f x + d • f y

/-- KC-antilinearity (on inputs satisfying P). -/
structure CAntiOn (P : A → Prop) (f : A → B) : Prop where
  zero : f 0 = 0
  combo : ∀ {x y}, P x → P y → ∀ c d : KC,
    f (c • x + d • y) = conj c • f x + conj d • f y

variable {P : A → Prop} {f : A → B} {x y : A}

namespace CLinOn

theorem add (h : CLinOn P f) (hx : P x) (hy : P y) : f (x+y) = f x + f y := by
  simpa using h.combo hx hy 1 1

theorem smul (h : CLinOn P f) (hx : P x) (c : KC) : f (c • x) = c • f x := by
  simpa using h.combo hx hx c 0

theorem neg (h : CLinOn P f) (hx : P x) : f (-x) = -f x := by
  simpa using h.smul hx (-1)

theorem sub (h : CLinOn P f) (hx : P x) (hy : P y) : f (x-y) = f x - f y := by
  simpa [sub_eq_add_neg] using h.combo hx hy 1 (-1)

theorem smulK [Module K A] [Module K B] [IsScalarTower K KC A] [IsScalarTower K KC B]
    (h : CLinOn P f) (hx : P x) (t : K) : f (t • x) = t • f x := by
  have e := h.smul hx (algebraMap K KC t)
  simpa only [IsScalarTower.algebraMap_smul] using e

end CLinOn

namespace CAntiOn

theorem add (h : CAntiOn P f) (hx : P x) (hy : P y) : f (x+y) = f x + f y := by
  simpa using h.combo hx hy 1 1

theorem smul (h : CAntiOn P f) (hx : P x) (c : KC) : f (c • x) = conj c • f x := by
  simpa using h.combo hx hx c 0

theorem neg (h : CAntiOn P f) (hx : P x) : f (-x) = -f x := by
  simpa using h.smul hx (-1)

theorem sub (h : CAntiOn P f) (hx : P x) (hy : P y) : f (x-y) = f x - f y := by
  simpa [sub_eq_add_neg] using h.combo hx hy 1 (-1)

theorem smulK [Module K A] [Module K B] [IsScalarTower K KC A] [IsScalarTower K KC B]
    (h : CAntiOn P f) (hx : P x) (t : K) : f (t • x) = t • f x := by
  have e := h.smul hx (algebraMap K KC t)
  rw [show conj (algebraMap K KC t) = algebraMap K KC t from KC.conj_ofK t] at e
  simpa only [IsScalarTower.algebraMap_smul] using e

end CAntiOn

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack
