module

public import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.Read
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Window packets on a tape

`Arc` is the common output format for the two kinds of local windows of
Paper II, in compact places and on the diagonal. It describes simultaneous
packets for cuts, with point-dependent duration. As in the manuscript,
these lift tests into the *original* system of predicates; they are not
the windows in a category of local objects themselves.

We keep the primal orientation and use lifted predicates (rather than
taking quotients). A predicate in the window of dates `a ≤ b` on wire
`X` lifts to a predicate on `X ⊗ T(w)` between denominator cuts
`den b X ≤ den a X`. To compute on lifts: use these endpoints as bottom
and top, meet and join as is, and for direct / inverse image along
a wire arrow, tensor the arrow on the right with the tape wire and
add bottom / intersect top after taking direct / inverse image.
In particular, when the grade is 0 to b and the width is tight, this
is the ordinary PP computation with spectator tape factor.

* `Arc.Ready`: packet laws (restriction, ranks, compatibility with spectator)
* `Arc.Shows`: PP simulation at all grades with rank the integral of
  lengths. A family of *point readings*, indexed by point and duration,
  is the target of the simulation. `Arc.Walk` expresses this relationally:
  we have some relation on pairs (lift, family), closed under PP
  operations, witnessing the numerical formula.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open MeasureTheory
open scoped Ac

variable {C : Ac.{0}} [Tensor C]

/-- Data of lifted window packets. -/
structure Arc (S : WireSys C) (T : NNReal → C) (Ω : Type) where
  mult : ℝ
  kernel (w : NNReal) (d : Ω → ℝ) : S.pred (T w)
  wCut (w : NNReal) (d : Ω → ℝ) {X} : S.pred X → S.pred (X ⊗ₒ T w)

namespace Arc

variable {S : WireSys C} {T : NNReal → C} {Ω : Type}
variable (j : Arc S T Ω)

/-- The denominator at a date: a kernel, with spectator X. -/
def den (w : NNReal) (d : Ω → ℝ) (X : C) : S.pred (X ⊗ₒ T w) :=
  S.ten.lcyl X (j.kernel w d)

/-- Window predicate lifted to a grade. -/
def gCut (w : NNReal) (a b : Ω → ℝ) {X : C}
    (x : S.pred X) : S.pred (X ⊗ₒ T w) :=
  j.wCut w b x ⊓ j.den w a X

variable [MeasurableSpace Ω]

/-- Sanity conditions on an end date. -/
structure EndDate (μ : Measure Ω) (w : NNReal) (d : Ω → ℝ) : Prop where
  nonneg : 0 ≤ d
  measurable : Measurable d
  integrable : Integrable d μ
  fits : ∫ x, d x ∂μ ≤ w

/-- `Earlier a b`: a is a date bounded by b. -/
structure Earlier (a b : Ω → ℝ) : Prop where
  nonneg : 0 ≤ a
  measurable : Measurable a
  le : a ≤ b

/-- Lifting laws with one date fixed. -/
structure Packet (μ : Measure Ω) (w : NNReal) (b : Ω → ℝ) : Prop
    extends EndDate μ w b where
  mult_pos : 0 < j.mult
  mass : S.mass (T w) = j.mult * w
  rk_kernel : rk (j.kernel w b) = j.mult * (w - ∫ z, b z ∂μ)
  wCut_top {X} : j.wCut w b (⊤ : S.pred X) = ⊤
  wCut_bot {X} : j.wCut w b (⊥ : S.pred X) = j.den w b X
  wCut_inc {X Y} (f : Mor X Y) {x y} :
    S.map f x ≤ y → S.map (f ▷ₐ T w) (j.wCut w b x) ≤ j.wCut w b y
  rk_wCut {X} (x : S.pred X) :
    rk (j.wCut w b x) = j.mult * (∫ z, b z ∂μ) * rk x + rk (j.den w b X)
  wCut_lcyl (Y) {X} (x : S.pred X) :
    S.map (tAssoc Y X (T w)).hom (j.wCut w b (S.ten.lcyl Y x)) =
      S.ten.lcyl Y (j.wCut w b x)

/-- Packet laws up to a date. -/
structure Ready (μ : Measure Ω) (w : NNReal) (d : Ω → ℝ) : Prop
    extends j.Packet μ w d where
  packet {b} (hb : Earlier b d) : j.Packet μ w b
  restrict {a b} (ha : Earlier a b) (hb : Earlier b d) {X} (x : S.pred X) :
    j.wCut w b x ⊔ j.den w a X = j.wCut w a x

/-- PP simulation with a family of readings. Relation is between a lift and a
family of target predicates. We don't require it to consist of *all*
lifts, or to give functions on the predicates of a single reading. -/
structure Walk (μ : Measure Ω) (w : NNReal) (a b : Ω → ℝ) (p : Ω → WinRead S) where
  rel : ∀ {X}, S.pred (X ⊗ₒ T w) → (∀ z, (p z).pred X) → Prop
  lower {X x y} : rel x y → j.den w b X ≤ x
  upper {X x y} : rel x y → x ≤ j.den w a X
  integrable {X x y} : rel (X := X) x y → Integrable (fun z => rk (y z)) μ
  rank {X x y} : rel (X := X) x y →
    rk x = j.mult * (∫ z, rk (y z) ∂μ) + rk (j.den w b X)
  cut {X} (x : S.pred X) :
    rel (j.gCut w a b x) (fun z => (p z).sp x)
  mark (X) {c} (hac : a ≤ c) (hc : Earlier c b) :
    rel (j.den w c X) (fun z => (p z).mark (c z - a z) X)
  bot (X) : rel (j.den w b X) (fun _ => ⊥)
  top (X) : rel (j.den w a X) (fun _ => ⊤)
  sup {X x y x' y'} : rel (X := X) x y → rel x' y' →
    rel (x ⊔ x') (fun z => y z ⊔ y' z)
  inf {X x y x' y'} : rel (X := X) x y → rel x' y' →
    rel (x ⊓ x') (fun z => y z ⊓ y' z)
  map {X Y} (f : Mor X Y) {x y} : rel x y →
    rel (S.map (f ▷ₐ T w) x ⊔ j.den w b Y) (fun z => (p z).map f (y z))
  pre {X Y} (f : Mor X Y) {x y} : rel x y →
    rel (S.pre (f ▷ₐ T w) x ⊓ j.den w a X) (fun z => (p z).pre f (y z))

structure Shows (μ : Measure Ω) (w : NNReal) (d : Ω → ℝ) (p : Ω → ℝ → WinRead S) :
    Prop extends j.Ready μ w d where
  walk {a b} (ha : Earlier a b) (hb : Earlier b d) :
    Nonempty (j.Walk μ w a b (fun z => p z (b z - a z)))

end Arc
end OAI.NumberTheory.Langlands.FundamentalCurve
