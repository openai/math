module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Basic

/-!
# The sector calculus
## API

The heavier results are packaged in `Graded.Law` to separate proof dependencies.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded

open OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

variable {K : Type}

/-- Split degrees into two independent factors. -/
def split {X I Y J : Type} : Deg (X ⊕ Y) (I ⊕ J) ≃+ Deg X I × Deg Y J :=
  (AddEquiv.prodCongr Finsupp.sumFinsuppAddEquivProdFinsupp
    Finsupp.sumFinsuppAddEquivProdFinsupp).trans (.prodProdProdComm ..)

/-- Tensor product of graded arrays. -/
def prod {L X I L' Y J : Type} [Mul K] (a : Graded K L X I) (b : Graded K L' Y J) :
    Graded K (L × L') (X ⊕ Y) (I ⊕ J) where
  label := a.label.prod b.label
  row := Sum.elim a.row b.row
  tap := Sum.elim a.tap b.tap
  score := (a.score.coprod b.score).comp split.toAddMonoidHom
  coeff l d := a.coeff l.1 (split d).1 * b.coeff l.2 (split d).2

variable [Field K] {v : AbsoluteValue K ℝ}

/-- API for a fixed price. -/
structure Laws (p : PlanePrice v) : Prop where
  /-- Additivity under tensor products, including the extended-value cases. -/
  prod {L X I L' Y J} [Finite L] [Finite X] [Finite I] [Finite L'] [Finite Y] [Finite J]
    (a : Graded K L X I) (b : Graded K L' Y J) :
    (a.prod b).pressure p = a.pressure p + b.pressure p

  /-- No degree legs: pressure is ordinary price. -/
  finite {L X I} [Finite L] [Finite X] [Finite I] [Subsingleton (Deg X I)]
      (a : Graded K L X I) (h : a.coeff ≠ 0) :
    a.pressure p = ((p.cost a.label.center (fun l => a.coeff l 0)).unbotD 0 : ℝ)

  /-- Change label type and degree presentation. -/
  reindex {L X I L' Y J} [Finite L] [Finite X] [Finite I] [Finite L'] [Finite Y] [Finite J]
      (a : Graded K L X I) (b : Graded K L' Y J)
      (f : L ≃ L') (g : Deg X I ≃+ Deg Y J)
      (hl : a.label.center = b.label.center.comap f)
      (hg : a.degreeView = b.degreeView.comap g)
      (hcoeff : ∀ l d, a.coeff l d = b.coeff (f l) (g d))
      (hscore : ∀ d, a.score d = b.score (g d)) :
    a.pressure p = b.pressure p

  /-- Weaken holdings. -/
  label {L X I} [Finite L] [Finite X] [Finite I]
      (a : Graded K L X I) (B : View Plane L) (h : B.center ≤ a.label.center) :
    ({ a with label := B }).pressure p ≤ a.pressure p

  /-- Discard all but the low-weight face. -/
  face {L X I} [Finite L] [Finite X] [Finite I]
      (a : Graded K L X I)
      (w : Deg X I →+ ℝ) (hw : ∀ l d, a.coeff l d ≠ 0 → 0 ≤ w d) :
    ({ a with coeff := fun l d => if w d = 0 then a.coeff l d else 0 }).pressure p
      ≤ a.pressure p

  /-- Diagonal maps on the degree legs of the source, and reindex target degrees.
  The valuation cost is compared on individual entries of the diagonal. -/
  diagonal {L X I Y J} [Finite L] [Finite X] [Finite I] [Finite Y] [Finite J]
      (a : Graded K L X I) (b : Graded K L Y J)
      (r : Deg Y J ≃+ Deg X I)
      (u : Deg X I → K)
      (hu : a.degreeView.Pure u)
      (hr : b.degreeView = a.degreeView.comap r)
      (hl : b.label.center ≤ a.label.center)
      (hcoeff : ∀ l e, b.coeff l e = a.coeff l (r e) * u (r e))
      {η : ℝ}
      (hscore : ∀ e, u (r e) ≠ 0 →
        b.score e + Real.log (v (u (r e))) ≤ a.score (r e) + η) :
    b.pressure p ≤ a.pressure p + η

  /-- Coefficient kernel comparison. `U` gives a product of local matrices over
  an auxiliary ring of integral coefficients. The label is preserved.
  Only finitely many source degrees contribute for each label and target degree.
  Scores are compared for non-vanishing contributions only. -/
  kernel {L X I Y J} [Finite L] [Finite X] [Finite I] [Finite Y] [Finite J]
      (a : Graded K L X I) (b : Graded K L Y J)
      {R : Type} [CommSemiring R] (φ : R →+* K) (hv : ∀ x, v (φ x) ≤ 1)
      (U : L → Deg X I → Deg Y J → R)
      (hl : b.label.center ≤ a.label.center)
      (hp : (a.label.center.prod (a.degreeView.prod b.degreeView)).Pure
        (fun z => U z.1 z.2.1 z.2.2))
      (hfin : ∀ l e, (Function.support (fun d => a.coeff l d * φ (U l d e))).Finite)
      (hcoeff : ∀ l e, b.coeff l e = ∑ᶠ d, a.coeff l d * φ (U l d e))
      {η : ℝ}
      (hscore : ∀ l d e, a.coeff l d * φ (U l d e) ≠ 0 → b.score e ≤ a.score d + η) :
    b.pressure p ≤ a.pressure p + η

  /-- More general kernel comparison: change labels along a local map (`f`) and
  produce an additional copy. Contributing degrees need only be finite for each
  source label, target degree and copy index. -/
  kernel_copy {L X I L' Y J} [Finite L] [Finite X] [Finite I] [Finite L'] [Finite Y] [Finite J]
      (a : Graded K L X I) (b : Graded K L' Y J)
      {R : Type} [CommSemiring R] (φ : R →+* K) (hv : ∀ x, v (φ x) ≤ 1)
      (f : L → L') (B : View Plane L')
      (hf : B.comap f ≤ a.label.center)
      {Q : Type} (s : Plane) (g : L' → Q)
      (hl : b.label.center ≤ B ⊔ View.copy s g)
      (U : L → Deg X I → Deg Y J → Q → R)
      (hp : (a.label.center.prod (a.degreeView.prod (b.degreeView.prod (View.atom s Q)))).Pure
        (fun z => U z.1 z.2.1 z.2.2.1 z.2.2.2))
      (hfin : ∀ l e j, (Function.support (fun d => a.coeff l d * φ (U l d e j))).Finite)
      (hcoeff : ∀ l' e j, (if g l' = j then b.coeff l' e else 0) =
        ∑ᶠ l : {l // f l = l'}, ∑ᶠ d, a.coeff l d * φ (U l d e j))
      {η : ℝ}
      (hscore : ∀ l d e j, a.coeff l d * φ (U l d e j) ≠ 0 → b.score e ≤ a.score d + η) :
    b.pressure p ≤ a.pressure p + η

  /-- Joint convexity in placements of degree legs and in scores. -/
  convex {L X I} [Finite L] [Finite X] [Finite I]
      (a b c : Graded K L X I)
      (hc₁ : c.coeff = a.coeff)
      (hc₂ : c.coeff = b.coeff)
      (hl₁ : c.label = a.label)
      (hl₂ : c.label = b.label)
      {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1)
      (hr : ∀ x, c.row x = s • a.row x + t • b.row x)
      (ha : ∀ i, c.tap i = s • a.tap i + t • b.tap i)
      (hscore : ∀ d, c.score d ≤ s * a.score d + t * b.score d) :
    c.pressure p ≤ s * a.pressure p + t * b.pressure p

  /-- Translation invariance, all degree legs (use with trivial label set). -/
  translate {L X I} [Finite L] [Finite X] [Finite I] [Subsingleton L]
      (a : Graded K L X I) (c : Plane) :
    ({ a with row := fun x => a.row x + c, tap := fun i => a.tap i + c }).pressure p =
      a.pressure p

  /-- Exact one-row one-tap wire pressure. -/
  wire {L X I} [Finite L] [Finite X] [Finite I] [Subsingleton L] [Nonempty L]
      [Subsingleton X] [Subsingleton I]
      (a : Graded K L X I) (x : X) (i : I)
      (hcoeff : ∀ l d, a.coeff l d = if d.1 x = d.2 i then 1 else 0)
      {b : ℝ} (hb : b < 0)
      (hscore : ∀ d : Deg X I, d.1 x = d.2 i → a.score d = b * d.1 x) :
    a.pressure p =
      (‖a.tap i - a.row x‖ * Real.log (1 / (1 - Real.exp (b / ‖a.tap i - a.row x‖))) : ℝ)

/-- Sector calculus. -/
class Law : Prop where
  press {K : Type} [Field K] {v : AbsoluteValue K ℝ} (p : PlanePrice v) : Laws p

end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
