module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Term
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.NetSlot

/-!
# Nets

A net consists of a finite collection of axes with cell geometry,
and slot rewrites `wr e r a`:
edge `e`, width `r`, leaf `e.i`, leaf strip starting at `a`.
For the primitive phase argument it is essential to work with nets abstractly;
e.g. one can pass to graded nets.
The originals will be obtained from `Weft`s, one net on each finite `Frame`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat BSD.P3.Radial
open scoped Classical

universe v u

variable {C : Type*} [Category* C] [Abelian C] [Length C]

/-- Seam axioms on a finite configuration. Edges are oriented.
This is the form in which we'll use leaf commutation:
rewriting at a leaf respects restriction on a neighboring edge
(not incident at this leaf).

In actual nets the rewrite is a two-axis operator extended to spectator axes.
Abstractly we need only that rewrite is level with respect to each spectator axis.
We ask also that rewrite be filtered, i.e., preserve lower bounds on total degree. -/
structure Net (I : Type) [Fintype I] (X : C) extends Geometry I X where
  wr : Edge I → ℝ → ℝ → LM I (End X)
  range (e r a) :
    cut (slab (ax e.i) a (a + r)) * wr e r a = wr e r a
  fix (e r a) :
    wr e r a * cut (slab (ax e.i) a (a + r)) = cut (slab (ax e.i) a (a + r))
  shrink {r s : ℝ} (h : r ≤ s) (e a b) :
    wr e r a * wr e s b = wr e r a
  rev (e r a b) : wr e r a * wr e.rev r b = wr e r a
  leaf {e f : Edge I} (h : f.Away e.i) (r s a b) :
    wr f s b * wr e r a * wr f s b = wr f s b * wr e r a
  triangle {e f g : Edge I} {r s t : ℝ} (h : Spans e f g) (le : r + s ≤ t) (a b c) :
    wr f s b * wr e r a * wr g t c = wr f s b * wr e r a
  spec {e : Edge I} {k : I} (h : e.Away k) (r a) :
    toGeometry.Level (wr e r a) (ax k)
  filtered (e r a) : toGeometry.Raises (wr e r a) total 0

variable {I J : Type} [Fintype I] {X : C}

namespace Net

variable (N : Net I X)

/-- Rewrites commute with total-degree cuts. -/
def Graded : Prop := ∀ e r a, N.Level (N.wr e r a) total

/-- Two series agree upon restriction (edge `e`, width `r`). -/
def Same (e : Edge I) (r : ℝ) (x y : Series I X) : Prop :=
  (N.wr e r 0).act x = (N.wr e r 0).act y

def Preserves (M : LM I (End X)) : Prop :=
  ∀ ⦃e r x y⦄, N.Same e r x y → N.Same e r (M.act x) (M.act y)

/-- Triangular factorization property, including for widths other than
those covered by the axiom. -/
def Transport (e f g : Edge I) (r s t : ℝ) : Prop :=
  ∀ a b c, N.wr f s b * N.wr e r a * N.wr g t c = N.wr f s b * N.wr e r a

def Transitive (r : ℝ) : Prop :=
  ∀ ⦃e f g⦄, Spans e f g → N.Transport e f g r r r

lemma transport {e f g : Edge I} {r s t} (h : Spans e f g) (le : r + s ≤ t) :
    N.Transport e f g r s t :=
  N.triangle h le

@[simp] lemma common (e r a b) : N.wr e r a * N.wr e r b = N.wr e r a :=
  N.shrink le_rfl ..

attribute [simp] range fix rev

def eval : Term I →+* LM I (End X) := Term.eval N.cut N.wr

@[simp] lemma eval_cut (s) : N.eval (.cut s) = N.cut s := Term.eval_cut ..
@[simp] lemma eval_wr (e r a) : N.eval (.wr e r a) = N.wr e r a := Term.eval_wr ..

/-- Net built with given data. Useful for staging proofs that the net axioms hold. -/
def Law (D : Geometry I X) (w : Edge I → ℝ → ℝ → LM I (End X)) : Prop :=
  ∃ n : Net I X, n.toGeometry = D ∧ n.wr = w

def ofLaw (D : Geometry I X) (w : Edge I → ℝ → ℝ → LM I (End X)) (h : Law D w) :
    Net I X := by
  refine ⟨D, w, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals obtain ⟨n, rfl, rfl⟩ := h
  · exact n.range
  · exact n.fix
  · exact n.shrink
  · exact n.rev
  · exact n.leaf
  · exact n.triangle
  · exact n.spec
  · exact n.filtered

end Net

namespace Term

variable {K : Type}

/-- Evaluate on a subconfiguration of a larger net. -/
def onAxes (a : I ↪ J) : Term I →+* Term J :=
  Term.eval (fun s => cut (s.pull (restrict a))) (fun e => wr (e.map a))

omit [Fintype I] in
@[simp] lemma onAxes_cut (a : I ↪ J) (s) :
    onAxes a (.cut s) = cut (s.pull (restrict a)) :=
  eval_cut ..

omit [Fintype I] in
@[simp] lemma onAxes_wr (a : I ↪ J) (e r b) :
    onAxes a (.wr e r b) = wr (e.map a) r b :=
  eval_wr ..

omit [Fintype I] in
@[simp] lemma onAxes_refl (t : Term I) : onAxes (.refl _) t = t := by
  induction t with
  | cut => rw [onAxes_cut]; rfl
  | _ => simp_all

omit [Fintype I] in
@[simp] lemma onAxes_onAxes (a : I ↪ J) (b : J ↪ K) (t : Term I) :
    onAxes b (onAxes a t) = onAxes (a.trans b) t := by
  induction t with
  | cut => rw [onAxes_cut, onAxes_cut, onAxes_cut]; rfl
  | _ => simp_all

end Term

/-- Equality true on all nets (even when evaluating on subconfigurations). -/
def Consequence (t s : Term I) : Prop :=
  ∀ {C : Type u} [Category.{v} C] [Abelian C] [Length C] {X : C} {J : Type} [Fintype J]
    (N : Net J X) (a : I ↪ J),
    N.eval (Term.onAxes a t) = N.eval (Term.onAxes a s)

lemma Consequence.eval {C : Type u} [Category.{v} C] [Abelian C] [Length C] {X : C}
    {t s : Term I} (h : Consequence.{v,u} t s) (N : Net I X) : N.eval t = N.eval s := by
  simpa only [Term.onAxes_refl] using h N (.refl _)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
