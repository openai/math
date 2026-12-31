module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Grid
public import OAI.NumberTheory.Langlands.Price.MassDef
public import OAI.NumberTheory.Langlands.TriCat.TriShift
public import OAI.NumberTheory.Langlands.AbelLength
public import OAI.NumberTheory.Langlands.AcBasic
public import OAI.NumberTheory.Langlands.DG.Tri

/-!
# Positive formats

Numerical input for P4 §91 positive grids. We allow redundant
observations: a label can itself be an entire box, or several copies
of a line. We put both boxes at labels, and put many repetitions
in the left box, budgeting for the outgoing rank estimate.

* `Format` discrete data fixed in a uniform application.
* `Screen`, `Screen.Model` observations and their bounds, on the
  finite probe category.
* `Projector`, `Projector.Sound` projection to the finite probe,
  with its two price estimates.

A grid based on this format observes the screen of the projection.
Think of the tests as Koszul resolutions. To propagate from the
left box we need this property of the shape:

* All labels are reached from the left box by the given span rules
  and the rule for computing the last term of a test.

The span rules may just implement forming direct sums and passing to
summands; actually all we use is length bounds.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac
open _root_.CategoryTheory Limits

variable {C D : TriCat.{0}} {E : Ac.{0}}

/-- Sends triangles to exact pairs. -/
def AF.Cohom [Abel E] (F : AF C.ac E) : Prop :=
  ∀ ⦃X Y Z : C⦄ ⦃f : X ⟶ Y⦄ ⦃g : Y ⟶ Z⦄, C.tri f g →
    ExactA (F.map (C.packMor f)) (F.map (C.packMor g))

namespace LatticeModifications.Pair

/-- Discrete test format and budgets. -/
structure Format extends GridShape where
  box : Label
  right : Label
  last : Test → ℕ
  span : List Label → Label → Prop
  depth : ℕ
  K : ℝ

instance : Coe Format GridShape := ⟨Format.toGridShape⟩

inductive Reach (s : Format) : s.Label → Prop where
  | box : Reach s s.box
  | test (t : s.Test) : (∀ k < s.last t, Reach s (s.atTerm t k)) →
      Reach s (s.atTerm t (s.last t))
  | span {l i} : s.span l i → (∀ j ∈ l, Reach s j) → Reach s i

structure Format.Ok (s : Format) : Prop where
  finite : Finite s.Label
  cost : 0 < s.K
  reach : ∀ i, Reach s i

variable {s : Format}

/-- Shifted samples of an observation. Index `j` is cohomological;
a phase `n` atom is seen at `-n`. Keep index zero definitional
by parameterizing a sample along a suspension tower. -/
structure Tower (D : TriCat.{0}) where
  obj : ℤ → D
  step (j : ℤ) : D.susp (obj j) (obj (j+1))

/-- Exact rows of a test. All arrows other than the observed differentials in
row zero are existential; no coherence between choices required. -/
structure Lace [Abel E] (X : ℕ → ℤ → E) (d : ∀ k, Mor (X k 0) (X (k+1) 0)) where
  Z : ℕ → ℤ → E
  f (k j) : Mor (Z k j) (X k j)
  g (k j) : Mor (X k j) (Z (k+1) j)
  h (k j) : Mor (Z (k+1) j) (Z k (j+1))
  fg k j : ExactA (f k j) (g k j)
  gh k j : ExactA (g k j) (h k j)
  hf k j : ExactA (h k j) (f k (j+1))
  edge k : g k 0 ≫ₐ f (k+1) 0 = d k

def Laced [Abel E] (n : ℕ) (X : ℕ → ℤ → E) (d : ∀ k, Mor (X k 0) (X (k+1) 0)) : Prop :=
  ∃ L : Lace X d, (∀ j, IsZeroA (L.Z 0 j)) ∧ (∀ k > n, ∀ j, IsZeroA (L.Z k j))

/-- Labels and tests evaluated. -/
structure Screen (s : Format) (D : TriCat.{0}) (E : Ac.{0}) where
  view : s.Label → AF D.ac E
  edge (t : s.Test) (k : ℕ) : AT (view (s.atTerm t k)) (view (s.atTerm t (k+1)))

/-- Degree observation. -/
def obs (F : AF D.ac E) (X : D) (j : ℤ) : E :=
  F (D.pack (D.shift X j))

/-- Observation has virtual phases at least `a`. -/
def Above (F : AF D.ac E) (a : ℝ) (X : D) : Prop :=
  ∀ j : ℤ, -(j:ℝ) < a → IsZeroA (obs F X j)

/-- Observation has virtual phases at most `a`. -/
def Below (F : AF D.ac E) (a : ℝ) (X : D) : Prop :=
  ∀ j : ℤ, a < -(j:ℝ) → IsZeroA (obs F X j)

/-- Box cuts. -/
def Truncates (F : AF D.ac E) : Prop :=
  ∀ (X : D) (n : ℤ), ∃ H L, D.ext H X L ∧ Above F n H ∧ Below F (n-1 : ℝ) L


section

variable [Abel E] [Measured E]

def total (F : AF D.ac E) (X : D) : ℝ :=
  ∑ᶠ j : ℤ, len E (obs F X j)

/-- Forward bounds, required for every label. -/
structure Forward (Q : Price D) (F : AF D.ac E) (d K : ℝ) : Prop where
  cost (X : D) : len E (F (D.pack X)) ≤ K * Q.mass X
  above {X a} : Q.Ge a X → Above F (a-d) X
  below {X a} : Q.Low a X → Below F (a+d) X

/-- Reflection bounds. Use different `d` for the two directions. -/
structure Backward (Q : Price D) (F : AF D.ac E) (l r K : ℝ) : Prop where
  cost (X : D) : Q.mass X ≤ K * total F X
  above {X a} : Above F a X → Q.Ge (a-l) X
  below {X a} : Below F a X → Q.Low (a+r) X

/-- Screen with bounds and resolutions. -/
structure Screen.Model (R : Screen s D E) (Q : Price D) : Prop where
  cohom (i) : (R.view i).Cohom
  laced (t : s.Test) (X : Tower D) :
    Laced (s.last t) (fun k j => R.view (s.atTerm t k) (D.pack (X.obj j)))
      (fun k => (R.edge t k).app _)
  span {l i} (X : D.ac) : s.span l i →
    len E (R.view i X) ≤ (l.map (fun j => len E (R.view j X))).sum
  forward (i) : Forward Q (R.view i) s.depth s.K

  box : Backward Q (R.view s.box) (1/100) s.depth (1/1000)
  right : Backward Q (R.view s.right) s.depth (1/100) s.K
  box_below {X a} : Q.Low a X → Below (R.view s.box) (a+1/100) X
  box_trunc : Truncates (R.view s.box)
  right_trunc : Truncates (R.view s.right)

end


/-- Grid attached to observations. -/
def Screen.grid (R : Screen s C E) : Grid s C E where
  Pos X := ∀ i, Above (R.view i) 0 (C.unpack X) ∧ Below (R.view i) 0 (C.unpack X)
  eval := R.view
  d := R.edge

/-- Projection to the finite probe, with comparison to the screen there. -/
structure Projector (R : Screen s C E) where
  cat : TriCat.{0}
  price : Price cat
  proj : C ⥤ cat
  exact : TriCat.Exact proj
  screen : Screen s cat E
  compare (i : s.Label) : AI (R.view i) (exact.af.seq (screen.view i))
  edge (t : s.Test) (k : ℕ) (X : C.ac) :
    (R.edge t k).app X ≫ₐ ((compare _).app X).hom =
    ((compare _).app X).hom ≫ₐ (screen.edge t k).app _


structure Projector.Sound [Abel E] [Measured E] {R : Screen s C E}
    (F : Projector R) (P : Price C) : Prop where
  model : F.screen.Model F.price
  above {X a} : P.Ge a X → F.price.Ge (a - 1/100) (F.proj.obj X)
  below {X a} : P.Low a X → F.price.Low (a + 1/100) (F.proj.obj X)
  mass (X) : F.price.mass (F.proj.obj X) ≤ max 4 s.K * P.mass X
  mass' (X) : P.mass X ≤ 4 * F.price.mass (F.proj.obj X)
  observed (i) (X) :
    len E (F.screen.view i (F.cat.pack (F.proj.obj X))) ≤ 4 * s.K * P.mass X

/-- Grid assumptions. -/
structure Screen.Projects [Abel E] [Measured E] (R : Screen s C E) (P : Price C) :
    Prop where
  /-- For localization arguments, we ask the source category to come from the dg setting. -/
  enhanced : ∃ D : DG.DGCat.{0}, ∃ _ : DG.Stable D, D.triCat = C
  ok : s.Ok
  exists_sound : ∃ F : Projector R, F.Sound P

end LatticeModifications.Pair
end OAI.NumberTheory.Langlands
