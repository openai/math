module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Motion.Exhibit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fix
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Motion.Power

/-!
# Varying a spectator

A finite set of axes in the region. Widths vary by giving a page (an
ordinary unary placement on each axis). We also need to run the associated
exhibit with a focus on spare axes.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Tide

open SharedCat Motion Canvas Rect

structure Warp (B : Basin) (A : B.toContext.AxisRegion) (I : Type) where
  k : I ↪ ℝ
  live : ∀ i, k i ∈ A.axes

structure Gala (B : Basin) (Ω : Set ℝ) (d I : Type) extends Hall B.toContext Ω d where
  pass : I ↪ d

variable {B : Basin} {A : B.toContext.AxisRegion} {Ω : Set ℝ} {d I : Type}

abbrev nominal (B : Basin) (I : Type) : Stage.Pages I :=
  fun _ => ⟨B.R.ref, show 0 < B.R.ref.width from (Backdrop.width_ref B.toContext).symm ▸ B.R.b_pos⟩

namespace Gala

variable (g : Gala B Ω d I)

abbrev spec := g.pass.trans g.k

abbrev stage : Stage B.toContext d I where
  toPanel := g.panel
  pass := g.pass

abbrev e : Exhibit B Ω d (Stage.Pages I) where
  toHall := g.toHall
  A := g.stage.A
  r := g.stage.scale
  pos j i := by
    by_cases hi : i ∈ g.stage.A
    · rw [(g.stage.scale j).active i hi]
      exact mul_pos (g.stage.scale j).pos B.R.b_pos
    obtain ⟨k, rfl⟩ := not_not.mp hi
    change 0 < (g.stage.base j _).width
    rw [g.stage.passive]
    exact (j k).2

variable [Finite d]

lemma placed (j : Stage.Pages I) (i) : (g.e.D j).base (g.spec i) = (j i).1 :=
  (g.e.placed j _).trans (g.stage.passive ..)

lemma off (j : Stage.Pages I) {x} (hx : x ∉ Set.range g.spec) : (g.e.D j).base x = B.R.ref := by
  by_cases h : x ∈ g.e.axesAll
  · obtain ⟨i, rfl⟩ := h
    rw [g.e.placed]
    exact g.stage.active _ (by rintro ⟨k,rfl⟩; exact hx ⟨k,rfl⟩)
  exact g.e.off _ h

lemma live_spec (j) : (g.e.D j).live ⊆ Set.range g.spec :=
  fun _ h => not_imp_comm.mp (g.off j) h

lemma nom_eq : g.e.D (nominal B I) = .nominal _ := by
  refine g.e.nominal _ fun i => ?_
  by_cases h : i ∈ g.stage.A
  · exact g.stage.active _ h
  obtain ⟨k, rfl⟩ := not_not.mp h
  exact g.stage.passive ..

end Gala

namespace Warp

variable (x : Warp B A I)

lemma incl : Set.range x.k ⊆ A.axes :=
  Set.range_subset_iff.mpr x.live

abbrev little : Gala B (Set.range x.k) I I where
  k := x.k
  live i := Set.mem_range_self i
  axes := x.incl.trans A.incl
  pass := .refl _

abbrev nom (_ : Warp B A I) := nominal B I

lemma nom_wt (i : I) : Pos.wt (x.nom i) = b₀ :=
  (Backdrop.width_ref B.toContext).trans B.width

section
variable [Finite I]

abbrev D (j) := x.little.e.D j

lemma std (j) : (x.D j).Standard := x.little.e.std _

lemma placed (j) (i) : (x.D j).base (x.k i) = (j i).1 :=
  x.little.placed ..

lemma off (j) {y} (hy : y ∉ Set.range x.k) : (x.D j).base y = B.R.ref :=
  x.little.off _ hy

lemma fitsSub (j) {u} (h : u ⊆ A.axes) : Fits (x.D j) A u :=
  ⟨(x.little.live_spec j).trans x.incl, h⟩

lemma fits (j) : Fits (x.D j) A A.axes := x.fitsSub j (.refl _)

lemma nom_eq : x.D x.nom = .nominal _ :=
  x.little.nom_eq

end

attribute [local instance] HasBinaryBiproducts.of_hasBinaryProducts

/-- Working over the spare vertices, spectators split out as an
external product with the spectator projective. -/
structure External [Fintype I] {p : Site} {M : Type} (w : Swatch p M) where
  C : Finset ℝ
  large : Fintype.card I + 4 ≤ C.card
  incl : (C : Set ℝ) ⊆ A.axes
  disjoint : Disjoint (C : Set ℝ) (Set.range x.k)
  R : Subring B.R.AQ
  S : Subring B.R.AQ
  X : Canvas.Panel p.cfg M (C : Set ℝ) R
  lamp : Stage.Pages I → MatP S
  binder : Binder lamp
  unit : lamp x.nom ≅ MatP.unit _
  tensor : MatP S ⥤ MatP R ⥤ MatP A.ring
  [add : tensor.Additive]
  [add_obj : ∀ s, (tensor.obj s).Additive]
  iso (j) : X.ink.post (tensor.obj (lamp j)) ≅
    ((w.palette B).panel (x.std j) (x.fitsSub j incl)).ink

attribute [instance] External.add External.add_obj

lemma spare [Finite I] (n : ℕ) : ∃ c : Finset ℝ, n ≤ c.card ∧ (c : Set ℝ) ⊆ A.axes \ Set.range x.k := by
  obtain ⟨c, hc, h⟩ := (A.inf.sdiff (Set.finite_range x.k)).exists_subset_card_eq n
  exact ⟨c, h.ge, hc⟩

abbrev Duo (I : Type) (c : Finset ℝ) := Lex (I ⊕ c)

variable {c : Finset ℝ} (h : (c : Set ℝ) ⊆ A.axes \ Set.range x.k)

def pair : Duo I c → ℝ :=
  Sum.elim x.k Subtype.val ∘ ofLex

include h in
lemma pair_inj : Function.Injective (x.pair (c := c)) := by
  intro i j e
  change Sum.elim _ _ (ofLex i) = Sum.elim _ _ (ofLex j) at e
  apply ofLex.injective
  revert e
  cases ofLex i <;> cases ofLex j
  · exact fun e => congrArg Sum.inl (x.k.injective e)
  · exact fun e => ((h (Subtype.property _)).2 ⟨_, e⟩).elim
  · exact fun e => ((h (Subtype.property _)).2 ⟨_, e.symm⟩).elim
  · exact fun e => congrArg Sum.inr (Subtype.ext e)

abbrev big : Gala B A.axes (Duo I c) I where
  axes := A.incl
  k := ⟨_, x.pair_inj h⟩
  live i := by
    change Sum.elim _ _ (ofLex i) ∈ _
    cases ofLex i with
    | inl j => exact x.live j
    | inr j => exact (h j.2).1
  pass := ⟨fun i => toLex (.inl i), fun _ _ e => Sum.inl.inj (toLex.injective e)⟩

lemma focus : (x.big h).e.focus = (c : Set ℝ) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨i, hi, rfl⟩
    obtain ⟨i, rfl⟩ := toLex.surjective i
    cases i with
    | inl j => exact (hi ⟨j, rfl⟩).elim
    | inr j => exact j.2
  · intro y hy
    refine ⟨toLex (.inr ⟨y, hy⟩), ?_, rfl⟩
    rintro ⟨j, e⟩
    cases toLex.injective e

lemma agrees [Fintype I] (j) : (x.big h).e.D j = x.D j := by
  apply Exhibit.backdrops ((x.big h).e.std j) (x.std j)
  intro y
  by_cases hy : y ∈ Set.range x.k
  · obtain ⟨i,rfl⟩ := hy
    rw [x.placed]
    exact (x.big h).placed j i
  rw [x.off j hy]
  exact (x.big h).off _ hy

end Warp
end BSD.P4.Tide

end OAI.NumberTheory.BirchSwinnertonDyer
