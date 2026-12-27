module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Radial.Zone
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FM.Basic
public import Mathlib.Order.Filter.Defs


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Radial

universe v u
open CategoryTheory SharedCat SharedCat.FM
open scoped ENNReal

variable {C : Type u} [Category.{v} C] [Abelian C] {ι : Type}

/-- Boolean support projections with no hyperplane mass. -/
structure Cuts (ι : Type) (L : C) where
  P : Zone ι → (L ⟶ L)
  top : P ⊤ = 𝟙 L
  compl (s) : P sᶜ = 𝟙 L - P s
  comp (s t) : P s ≫ P t = P (s ⊓ t)
  neg (f : Form ι) (a : ℝ) (hf : f ≠ 0) : P (high (-f) (-a)) = P (high f a)ᶜ

variable {L : C}

namespace Cuts

/-- Support filter of an element: `∀ᶠ x in S.supp u, ...`. -/
def supp (S : Cuts ι L) (u : El L) : Filter (ι → ℝ) where
  sets := {t | ∃ s : Zone ι, ap (S.P s) u = u ∧ ↑s ⊆ t}
  univ_sets := ⟨⊤, by rw [S.top, ap_id], Set.subset_univ _⟩
  sets_of_superset := by
    rintro _ _ ⟨s, h, h'⟩ h''
    exact ⟨s, h, h'.trans h''⟩
  inter_sets := by
    rintro _ _ ⟨s, h, h'⟩ ⟨t, k, k'⟩
    exact ⟨s ⊓ t, by rw [← S.comp, ap_comp, h, k], fun _ hx => ⟨h' hx.1, k' hx.2⟩⟩

def Bdd (S : Cuts ι L) (u : El L) : Prop :=
  ∃ s : Zone ι, s.Bdd ∧ ∀ᶠ x in S.supp u, x ∈ s

/-- Weakening of volume normalization: finite on bounded zones,
and continuity for shrinking slabs. -/
structure Regular [LengthInf C] (S : Cuts ι L) : Prop where
  lt_top (s : Zone ι) (hs : s.Bdd) : erk (S.P s) < ⊤
  cont (s : Zone ι) (hs : s.Bdd) (f : Form ι) (a : ℝ) (c : ℝ≥0∞) (hc : 0 < c) :
    ∃ b < a, erk (S.P (s ⊓ slab f b a)) < c

end Cuts

/-- A radial system on `L`, triangular for the total. -/
structure Steps (ι : Type) [Fintype ι] (L : C) extends Cuts ι L where
  W : Edge ι → Band → (L ⟶ L)

  proj (e I) : W e I ≫ P (I.cut (ax e.i)) = W e I
  incl (e : Edge ι) (I : Band) : P (I.cut (ax e.i)) ≫ W e I = P (I.cut (ax e.i))
  /-- Agreement of classes, also at smaller thickness or with reversed orientation. -/
  shrink (e f : Edge ι) (I J : Band) (h : f = e ∨ f = e.rev)
    (hw : J.width ≤ I.width) : W e I ≫ W f J = W f J
  /-- A rewrite preserves the kernel of every edge omitting its leaf. -/
  leaf (e f : Edge ι) (I J : Band) (h : f.Away e.i) :
    W f J ≫ W e I ≫ W f J = W e I ≫ W f J
  /-- K(ij) ⊆ K(ik) + K(jk) at the indicated widths, formulated using the
  composite rewrite removing leaves i,j. -/
  triangle (e f g : Edge ι) (I J K : Band)
      (hi : f.i = e.i) (hj : g.i = e.j) (hk : f.j = g.j)
      (hw : J.width + K.width ≤ I.width) :
    W e I ≫ W f J ≫ W g K = W f J ≫ W g K
  spec (e : Edge ι) (I : Band) (k) (h : e.Away k) (a) :
    W e I ≫ P (high (ax k) a) = P (high (ax k) a) ≫ W e I
  tri (e I a) :
    P (high total a) ≫ W e I ≫ P (high total a) = P (high total a) ≫ W e I

namespace Steps

variable [Fintype ι]

def Graded (R : Steps ι L) : Prop :=
  ∀ (e : Edge ι) (I : Band) (a : ℝ),
    R.W e I ≫ R.P (high total a) = R.P (high total a) ≫ R.W e I

/-- `T` is another filtered system obtained by scaling the coordinates of `e`. -/
structure Rescaled (R T : Steps ι L) (e : Edge ι) {r : ℝ} (hr : 0 < r) : Prop where
  zones (s : Zone ι) : T.P s = R.P (s.pull (e.scale r))
  edge (I : Band) : T.W e (I.scale hr) = R.W e I
  apart (f) (I : Band) (h : e.Apart f) : T.W f I = R.W f I

/-- Availability of pair rescalings, by arbitrarily large integers invertible on L. -/
def CanScale [LengthInf C] (R : Steps ι L) : Prop :=
  ∀ (e : Edge ι) (b : ℝ), ∃ (p : ℕ) (_ : b < (p : ℝ)) (hp : 0 < (p : ℝ))
    (_ : IsIso (p • 𝟙 L)) (T : Steps ι L), T.Regular ∧ R.Rescaled T e hp

/-- An injectivity variant of two-interval interpolation: on a bounded piece below a
total threshold, if either endpoint exponent lies in its prescribed interval (the
combined width strictly less than the thickness), and rewrite is zero below the
threshold, then the element is zero. -/
def Injects (R : Steps ι L) : Prop :=
  ∀ (e : Edge ι) (I J K : Band) (_ : J.width + K.width < I.width) (b : ℝ) (u : El L),
    R.Bdd u →
    (∀ᶠ x in R.supp u, total x < b) →
    (∀ᶠ x in R.supp u, x e.i ∈ J ∨ x e.j ∈ K) →
    (∀ᶠ x in R.supp (ap (R.W e I) u), b ≤ total x) →
    u = 0

end Steps

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Radial
