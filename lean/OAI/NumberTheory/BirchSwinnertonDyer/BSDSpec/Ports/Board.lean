module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Scope
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.CategoryTheory.Linear.Basic

/-!
# Banach presentations

All capacity and analytic inputs to the potential will be read on
the **same site** and in the same category Δ as the arithmetic and
Laurent expansion. Here we give explicit specifications of:

* `BanGauge`: the Banach condition for an object of Δ in terms of
  its sections and a gauge (closed ball convention);
* `Board`: a presentation of *all* Banach objects and *all*
  linear maps, their costs and bounded products;
* `Chamber`: real and complex Banach objects, with complexification.

A few canonical data like the costs are supplied as fields with
equations, for definitional convenience.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSDSpec Laurent Filter Opposite
open scoped Topology ENNReal

namespace BSDSpec.Ports

variable {P : Plaza} (L : Alphabet P)

/-- Sections on a test. -/
abbrev Sec (X : P.Δ) (U : L.S.T) :=
  (L.F.obj X).obj.obj (op U)

/-- Restriction. -/
abbrev res {X : P.Δ} {U V : L.S.T} (a : V ⟶ U) (x : Sec L X U) : Sec L X V :=
  (L.F.obj X).obj.map a.op x

/-- Map on sections. -/
abbrev readout {X Y : P.Δ} (f : X ⟶ Y) {U : L.S.T} (x : Sec L X U) : Sec L Y U :=
  (L.F.map f).hom.app (op U) x

/-- Banach object: scalar action and complete ball gauge.
Balls have real (not logarithmic) radius; the extension to
nonpositive radii is the singleton zero. -/
structure BanGauge (k : Type) [RCLike k] (X : P.Δ) where
  scalar : k →+* End X
  ball : ℝ → ∀ {U : L.S.T}, Sec L X U → Prop
  restrict {r U V} (a : V ⟶ U) {x : Sec L X U} :
    ball r x → ball r (res L a x)
  local_ (r) {U} (x : Sec L X U) (s : Sieve U) : s ∈ L.S.J U →
    (∀ V (a : V ⟶ U), s a → ball r (res L a x)) → ball r x

  zero (r U) : ball r (0 : Sec L X U)
  nonpos {r U} (x : Sec L X U) : r ≤ 0 → ball r x → x = 0
  neg {r U} {x : Sec L X U} : ball r x → ball r (-x)

  add {r s U} {x y : Sec L X U} : 0 ≤ r → 0 ≤ s → ball r x → ball s y → ball (r+s) (x+y)
  scale (c : k) {r U} {x : Sec L X U} : ball r x →
    ball (‖c‖ * r) (readout L (scalar c) x)
  closed (r) {U} (x : Sec L X U) : ball r x ↔ ∀ s > r, ball s x

  /-- Every section locally belongs to some ball. -/
  exhaust {U} (x : Sec L X U) :
    ∃ s ∈ L.S.J U, ∀ V (a : V ⟶ U), s a → ∃ r : ℝ, ball r (res L a x)
  complete {U} (x : ℕ → Sec L X U) (r : ℕ → ℝ) : (∀ n, 0 ≤ r n) → Summable r →
    (∀ n, ball (r n) (x (n+1) - x n)) →
    ∃ y, ∀ n : ℕ, ∀ s > (∑' k, r (n+k)), ball s (y - x n)

/-- Capacity cost to put images of the unit ball in the ball
of log radius `t`, via site losses on sections. -/
def mapCost {L : Alphabet P} {k : Type} [RCLike k] {X Y : P.Δ}
    (G : BanGauge L k X) (H : BanGauge L k Y) (f : X ⟶ Y) (t : ℝ) : ℝ≥0∞ :=
  ⨆ U, ⨆ x : Sec L X U, ⨆ (_ : G.ball 1 x),
    L.S.cost (fun a => H.ball (Real.exp t) (res L a (readout L f x)))

/-- Presentation of the full Banach category. See also
`Board.ball` and `Board.scalar`.

Since the functor into sheaves is fully faithful and preserves
limits and colimits, in particular additive, a linearity condition
phrased in Δ is equivalently the condition on sections.
-/
structure Board (k : Type) [RCLike k] where
  C : Type 1
  [cat : LargeCategory C]
  [preadd : Preadditive C]
  [lin : Linear k C]
  [topo (X Y : C) : TopologicalSpace (X ⟶ Y)]
  [t2 (X Y : C) : T2Space (X ⟶ Y)]
  draw : C ⥤ P.Δ
  [additive : draw.Additive]
  [faithful : draw.Faithful]
  gauge (X : C) : BanGauge L k (draw.obj X)
  draw_scalar (X : C) (c : k) : draw.map (c • 𝟙 X) = (gauge X).scalar c
  /-- Every linear arrow in Δ arises. -/
  lift (X Y : C) (f : draw.obj X ⟶ draw.obj Y) :
    (∀ c, (gauge X).scalar c ≫ f = f ≫ (gauge Y).scalar c) →
    ∃ g, draw.map g = f
  /-- Exactly represents all Banach objects. -/
  display :
    Function.Bijective (fun X ↦ (⟨draw.obj X, gauge X⟩ : Σ U : P.Δ, BanGauge L k U))

  cost {X Y : C} (f : X ⟶ Y) (t : ℝ) : ℝ≥0∞
  cost_eq {X Y : C} (f : X ⟶ Y) (t : ℝ) :
    cost f t = mapCost (gauge X) (gauge Y) (draw.map f) t
  /-- Cost topology (characterized on filters). -/
  converges {X Y : C} (l : Filter (X ⟶ Y)) (f : X ⟶ Y) :
    l ≤ 𝓝 f ↔ ∀ t, Tendsto (fun g => cost (g - f) t) l (𝓝 0)
  /-- Real rank. -/
  rank (X : C) : ℝ≥0∞
  rank_eq (X : C) :
    rank X = ⨅ t : ℝ, ⨅ (_ : 0 < t), cost (𝟙 X) (-t) / ENNReal.ofReal t

  /-- Bounded product. -/
  basket {I : Type} (X : I → C) : C
  proj {I : Type} (X : I → C) (i : I) : basket X ⟶ X i
  separates {I : Type} (X : I → C) {U} (x y : Sec L (draw.obj (basket X)) U) :
    (∀ i, readout L (draw.map (proj X i)) x = readout L (draw.map (proj X i)) y) → x = y
  ball_basket {I : Type} (X : I → C) (r : ℝ) {U} (x : Sec L (draw.obj (basket X)) U) :
    (gauge (basket X)).ball r x ↔
      ∀ i, (gauge (X i)).ball r (readout L (draw.map (proj X i)) x)
  pack {I : Type} (X : I → C) (r : ℝ) {U} (x : ∀ i, Sec L (draw.obj (X i)) U) :
    (∀ i, (gauge (X i)).ball r (x i)) →
    ∃ y, ∀ i, readout L (draw.map (proj X i)) y = x i

attribute [instance] Board.cat Board.preadd Board.lin Board.topo Board.t2 Board.additive Board.faithful

section
variable {L} {k : Type} [RCLike k] (B : Board L k) (X : B.C)

abbrev Board.ball (r : ℝ) {U} : Sec L (B.draw.obj X) U → Prop :=
  (B.gauge X).ball r

abbrev Board.scalar (c : k) : B.draw.obj X ⟶ B.draw.obj X :=
  (B.gauge X).scalar c

end

/-- Real and complex Banach categories with complexification.
We display the latter by the usual biproduct formulas, and the
ball by testing real parts of rotations. -/
structure Chamber where
  R : Board L ℝ
  Z : Board L ℂ
  cplx : R.C ⥤ Z.C
  [additive : cplx.Additive]
  linear {X Y : R.C} (f : X ⟶ Y) (s : ℝ) : cplx.map (s • f) = (s : ℂ) • cplx.map f
  ofRe : R.draw ⟶ cplx ⋙ Z.draw
  ofIm : R.draw ⟶ cplx ⋙ Z.draw
  re : cplx ⋙ Z.draw ⟶ R.draw
  im : cplx ⋙ Z.draw ⟶ R.draw
  re_re (X) : ofRe.app X ≫ re.app X = 𝟙 _
  re_im (X) : ofRe.app X ≫ im.app X = 0
  im_re (X) : ofIm.app X ≫ re.app X = 0
  im_im (X) : ofIm.app X ≫ im.app X = 𝟙 _
  total (X) : re.app X ≫ ofRe.app X + im.app X ≫ ofIm.app X = 𝟙 _

  scalar_re (X) (c : ℂ) :
    Z.scalar (cplx.obj X) c ≫ re.app X =
      re.app X ≫ R.scalar X c.re - im.app X ≫ R.scalar X c.im
  scalar_im (X) (c : ℂ) :
    Z.scalar (cplx.obj X) c ≫ im.app X =
      re.app X ≫ R.scalar X c.im + im.app X ≫ R.scalar X c.re
  ball (X r) {U} (x : Sec L (Z.draw.obj (cplx.obj X)) U) :
    Z.ball (cplx.obj X) r x ↔ ∀ c : ℂ, ‖c‖ = 1 →
      R.ball X r (readout L (re.app X) (readout L (Z.scalar (cplx.obj X) c) x))

attribute [instance] Chamber.additive

/-! ### Uniform estimates -/

/-- Log size. -/
def lg (t : ℝ) : ℝ := Real.log (1 + |t|)

/-- Uniform polynomial growth in a parameter. -/
def PolyOver {ι : Type*} (u v : ι → ℝ) : Prop :=
  ∃ n : ℕ, ∀ i, |v i| ≤ (2 + |u i|)^n

/-- Uniform exponential-polynomial growth. -/
def SlowOver {ι : Type*} (u v : ι → ℝ) : Prop :=
  PolyOver u (fun i => lg (v i))

/-- Uniform cost weight bound. At weight `w` plus a polynomial
allowance one obtains exponentially small cost. -/
def Board.Weigh {L} {k : Type} [RCLike k] (B : Board (P := P) L k)
    {ι : Type*} {X Y : ι → B.C} (u w : ι → ℝ) (f : ∀ i, X i ⟶ Y i) : Prop :=
  ∃ n : ℕ, ∀ i, ∀ h : ℝ, 1 ≤ h →
    B.cost (f i) (w i + (2 + (|u i| + h))^n) ≤ ENNReal.ofReal (Real.exp (-h))

end BSDSpec.Ports

end OAI.NumberTheory.BirchSwinnertonDyer
