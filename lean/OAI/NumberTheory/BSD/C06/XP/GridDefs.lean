module

public import OAI.NumberTheory.BSD.C06.XP.BoxDefs
public import OAI.NumberTheory.BSD.C06.XP.Parts
public import OAI.NumberTheory.BSD.AG.Marks.Defs
public import Mathlib.Algebra.Group.Pointwise.Set.BigOperators

/-!
# Grid data for split widths

Two related grid constructions involving data with naturality for pure actions.

* `OnGrid`, `OnGrid₂`: external product structure, restricted to inputs
  on a grid.
* `SplitNatural`, `SplitNatural₂`: a natural transformation restricted
  to split widths on a grid, with only pure-action naturality.
* Upgrading to full data in later files.
-/

-- See BSD.AG.Marks.Hom: for performance when synthesizing `Module Kalg`.
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

@[expose] public section

noncomputable section
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage

namespace OAI.NumberTheory.BSD.LexMod
open AG
open RankCircuits.EC (Geo)

variable {C : Stage} {E : Geo}

section

variable {ι : Type} [Fintype ι] {s : ι → Scope} {t : Scope}
variable (D : ι → Set Width)
variable (F : ∀ i, LexMod (widthChart E (s i)) C)
  (G G' : LexMod (widthChart E t) C)

variable [C.Tensor] in
/-- External product data at probes: isomorphisms and naturality for action
by pure sections. Intended for a partition and probes valid on each part;
these conditions are not required in the definition. -/
structure OnGrid where
  iso (U : ι → Width) (hU : ∀ i, U i ∈ D i) :
    G.eval (∑ i, U i) ≅ₒ Obj.tensor fun i => (F i).eval (U i)
  naturality (U : ι → Width) (hU : ∀ i, U i ∈ D i)
      (V : ι → Width) (hV : ∀ i, V i ∈ D i)
      (a : ι → MarkVal) (ha : ∀ i, a i ∈ marks E (V i - U i)) :
    (iso V hV).hom.comp (G.act _ _ (∏ i, a i)) =
      (Obj.Hom.tensor fun i => (F i).act (U i) (V i) (a i)).comp (iso U hU).hom

variable {F G G'}
variable (f : ∀ (U : ι → Width) (_ : ∀ i, U i ∈ D i),
  G.eval (∑ i, U i) ⟶ₒ G'.eval (∑ i, U i))

/-- Naturality for action by pure sections. Neither grids nor partition
are needed to state this condition. -/
def SplitNatural : Prop :=
  ∀ (U : ι → Width) (hU : ∀ i, U i ∈ D i)
    (V : ι → Width) (hV : ∀ i, V i ∈ D i)
    (a : ι → MarkVal) (_ : ∀ i, a i ∈ marks E (V i - U i)),
    (f V hV).comp (G.act _ _ (∏ i, a i)) = (G'.act _ _ (∏ i, a i)).comp (f U hU)

/-- Extension of a split-natural family on grids, for nonempty arity.
Junk if no extension exists. -/
def extendSplit : G.Hom G' :=
  letI : Nonempty (G.Hom G') := ⟨0⟩
  Classical.epsilon fun g => ∀ U hU, g.eval (∑ i, U i) = f U hU

theorem extendSplit_spec
    (h : ∃ g : G.Hom G', ∀ U hU, g.eval (∑ i, U i) = f U hU) :
    ∀ U hU, (extendSplit D f).eval (∑ i, U i) = f U hU :=
  Classical.epsilon_spec h

variable {D}

@[ext] theorem OnGrid.ext [C.Tensor] {x y : OnGrid D F G}
    (h : ∀ U hU, x.iso U hU = y.iso U hU) : x = y := by
  cases x; cases y
  have e := funext fun U => funext (h U)
  cases e
  rfl

end

/-! ## Binary -/

section

variable {s₁ : Scope} {s₂ : Scope} {t : Scope}
variable (D₁ : Set Width) (D₂ : Set Width)
variable (F₁ : LexMod (widthChart E s₁) C) (F₂ : LexMod (widthChart E s₂) C)
  (G G' : LexMod (widthChart E t) C)

variable [C.Tensor] in
/-- External product data at probes: isomorphisms and naturality for action
by pure sections. Intended for a partition and probes valid on each part;
these conditions are not required in the definition. -/
structure OnGrid₂ where
  iso (U₁ : Width) (U₂ : Width) (hU₁ : U₁ ∈ D₁) (hU₂ : U₂ ∈ D₂) :
    G.eval (U₁ + U₂) ≅ₒ F₁.eval U₁ ⊗ₒ F₂.eval U₂
  naturality (U₁ : Width) (U₂ : Width) (hU₁ : U₁ ∈ D₁) (hU₂ : U₂ ∈ D₂)
      (V₁ : Width) (V₂ : Width) (hV₁ : V₁ ∈ D₁) (hV₂ : V₂ ∈ D₂)
      (a₁ : MarkVal) (a₂ : MarkVal) (ha₁ : a₁ ∈ marks E (V₁ - U₁)) (ha₂ : a₂ ∈ marks E (V₂ - U₂)) :
    (iso V₁ V₂ hV₁ hV₂).hom.comp (G.act _ _ (a₁ * a₂)) =
      (F₁.act U₁ V₁ a₁ ⊗ₕ F₂.act U₂ V₂ a₂).comp (iso U₁ U₂ hU₁ hU₂).hom

variable {F₁ F₂ G G'}
variable (f : ∀ (U₁ : Width) (U₂ : Width) (_ : U₁ ∈ D₁) (_ : U₂ ∈ D₂),
  G.eval (U₁ + U₂) ⟶ₒ G'.eval (U₁ + U₂))

/-- Naturality for action by pure sections. Neither grids nor partition
are needed to state this condition. -/
def SplitNatural₂ : Prop :=
  ∀ (U₁ : Width) (U₂ : Width) (hU₁ : U₁ ∈ D₁) (hU₂ : U₂ ∈ D₂)
    (V₁ : Width) (V₂ : Width) (hV₁ : V₁ ∈ D₁) (hV₂ : V₂ ∈ D₂)
    (a₁ : MarkVal) (a₂ : MarkVal) (_ : a₁ ∈ marks E (V₁ - U₁)) (_ : a₂ ∈ marks E (V₂ - U₂)),
    (f V₁ V₂ hV₁ hV₂).comp (G.act _ _ (a₁ * a₂)) = (G'.act _ _ (a₁ * a₂)).comp (f U₁ U₂ hU₁ hU₂)

/-- Extension of a split-natural family on grids, for nonempty arity.
Junk if no extension exists. -/
def extendSplit₂ : G.Hom G' :=
  letI : Nonempty (G.Hom G') := ⟨0⟩
  Classical.epsilon fun g => ∀ U₁ U₂ hU₁ hU₂, g.eval (U₁ + U₂) = f U₁ U₂ hU₁ hU₂

theorem extendSplit₂_spec
    (h : ∃ g : G.Hom G', ∀ U₁ U₂ hU₁ hU₂, g.eval (U₁ + U₂) = f U₁ U₂ hU₁ hU₂) :
    ∀ U₁ U₂ hU₁ hU₂, (extendSplit₂ D₁ D₂ f).eval (U₁ + U₂) = f U₁ U₂ hU₁ hU₂ :=
  Classical.epsilon_spec h

variable {D₁ D₂}

@[ext] theorem OnGrid₂.ext [C.Tensor] {x y : OnGrid₂ D₁ D₂ F₁ F₂ G}
    (h : ∀ U₁ U₂ hU₁ hU₂, x.iso U₁ U₂ hU₁ hU₂ = y.iso U₁ U₂ hU₁ hU₂) : x = y := by
  cases x; cases y
  have e := funext fun U₁ => funext fun U₂ => funext fun hU₁ => funext (h U₁ U₂ hU₁)
  cases e
  rfl

end

end OAI.NumberTheory.BSD.LexMod

/-! ## Pointwise sum of grids -/

open scoped Pointwise ComplexOrder

namespace OAI.NumberTheory.BSD

namespace FParts

variable {ι : Type*} [Fintype ι] {s : ι → Scope} {t : Scope} {D : ι → Set Width}

theorem sumGrid (h : FParts s t) (hD : ∀ i, IsGrid (s i) (D i)) :
    IsGrid t (∑ i, D i) where
  nonempty := by
    choose W hW using fun i => (hD i).nonempty
    exact ⟨_, (Set.mem_fintype_sum ..).mpr ⟨W, hW, rfl⟩⟩
  valid _ hx := by
    obtain ⟨W, hW, rfl⟩ := (Set.mem_fintype_sum ..).mp hx
    exact h.sumGoodWidthIn fun i => (hD i).valid (hW i)
  step _ a hx ha := by
    classical
    obtain ⟨W, hW, rfl⟩ := (Set.mem_fintype_sum ..).mp hx
    obtain ⟨i, hi⟩ := (h.mem a).mp ha
    refine (Set.mem_fintype_sum ..).mpr
      ⟨fun j => W j + (if j = i then 2 • a.sq else 0), ?_, ?_⟩
    · intro j
      dsimp only
      split
      · subst j
        exact (hD i).step (hW i) hi
      · rw [add_zero]
        exact hW j
    · rw [Finset.sum_add_distrib]
      simp

theorem sumDiagonalWidthIn (h : FParts s t) {W : ι → Width}
    (hW : ∀ i, DiagonalWidthIn (s i) (W i)) :
    DiagonalWidthIn t (∑ i, W i) :=
  .sum fun i _ => (hW i).mono (h.sub i)

theorem sum_diagonal (h : FParts s t) :
    (∑ i, {W | DiagonalWidthIn (s i) W}) = {W | DiagonalWidthIn t W} := by
  ext V
  rw [Set.mem_fintype_sum]
  constructor
  · rintro ⟨W, hW, rfl⟩
    exact h.sumDiagonalWidthIn hW
  · intro (hv : DiagonalWidthIn t V)
    exact ⟨_, fun i => hv.restrict (s i), h.sum_restrict_diag hv.2 (fun _ _ => hv.off)⟩

theorem sum_pd_diagonal (h : FParts s t) :
    (∑ i, {W | DiagonalWidthIn (s i) W ∧ W.PD (s i)}) =
      {W | DiagonalWidthIn t W ∧ W.PD t} := by
  ext V
  rw [Set.mem_fintype_sum]
  constructor
  · rintro ⟨W, hW, rfl⟩
    exact ⟨h.sumDiagonalWidthIn (fun i => (hW i).1), h.sumPD (fun i => (hW i).2)⟩
  · rintro ⟨hv, hp⟩
    exact ⟨_, fun i => ⟨hv.restrict _, hp.restrict (h.sub i)⟩,
      h.sum_restrict_diag hv.2 (fun _ _ => hv.off)⟩

end FParts

namespace FParts₂

variable {s₁ s₂ t : Scope} {D₁ D₂ : Set Width}

theorem addGrid (h : FParts₂ s₁ s₂ t)
    (h₁ : IsGrid s₁ D₁) (h₂ : IsGrid s₂ D₂) :
    IsGrid t (D₁ + D₂) := by
  have hh : FParts (Bool.rec s₂ s₁) t := bool_iff.mpr h.swap
  have e := hh.sumGrid (D := Bool.rec D₂ D₁) (by rintro (_|_) <;> assumption)
  rw [Fintype.sum_bool] at e
  exact e

theorem addDiagonalWidthIn (h : FParts₂ s₁ s₂ t) {U V : Width}
    (hu : DiagonalWidthIn s₁ U) (hv : DiagonalWidthIn s₂ V) :
    DiagonalWidthIn t (U + V) :=
  .add (hu.mono h.left) (hv.mono h.right)

theorem add_diagonal (h : FParts₂ s₁ s₂ t) :
    {W | DiagonalWidthIn s₁ W} + {W | DiagonalWidthIn s₂ W} = {W | DiagonalWidthIn t W} := by
  have hh : FParts (Bool.rec s₂ s₁) t := bool_iff.mpr h.swap
  have e := hh.sum_diagonal
  rw [Fintype.sum_bool] at e
  exact e

theorem add_pd_diagonal (h : FParts₂ s₁ s₂ t) :
    {W | DiagonalWidthIn s₁ W ∧ W.PD s₁} + {W | DiagonalWidthIn s₂ W ∧ W.PD s₂} =
      {W | DiagonalWidthIn t W ∧ W.PD t} := by
  have hh : FParts (Bool.rec s₂ s₁) t := bool_iff.mpr h.swap
  have e := hh.sum_pd_diagonal
  rw [Fintype.sum_bool] at e
  exact e

end FParts₂
end OAI.NumberTheory.BSD
