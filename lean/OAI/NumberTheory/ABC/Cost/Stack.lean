module

public import OAI.NumberTheory.ABC.Cost.Data
public import OAI.NumberTheory.ABC.Cost.Scene
import OAI.NumberTheory.Transcendence.Tensor.Layout.Basic

/-!
# Stack tensors

Definitions for §§11–12. We use one fixed tag space for all stacks
(the product of labels with alternatives) and zero padding, including
for the distinguished block C.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ABC

/-- Sites chosen from the master scale. -/
def Scale.scene (σ : Scale) : Cost.Scene :=
  .ofScale σ.S (le_trans (by norm_num : (1 : ℝ) ≤ 10 ^ 10) σ.hS)

namespace Cost.Data
open NumberField OAI.NumberTheory.Transcendence.Tensor
open Fintype (card)
open Real (log)

variable {K : Type} [Field K] [NumberField K] {σ : Scale} (d : Data K σ)

abbrev MinusN := Fin σ.n → d.Minus
abbrev PlusN := Fin σ.n → d.Plus
abbrev DN := Fin σ.n → d.D

/-- M holds tag (label and alternative), transport row and probe column. -/
abbrev MLeg := Fin σ.N × d.Alt × d.DN × d.Col

/-- Masks at A, transport column at L, M leg as above, masks at T. -/
abbrev Base := d.MinusN × d.DN × d.MLeg × d.PlusN

/-- Indices of a stack. Keep probe row at T as well. -/
abbrev X := d.Base × d.Row

def baseLayout : Layout Plane d.Base :=
  (Layout.atom σ.scene.A _).prod
    ((Layout.atom σ.scene.L _).prod
      ((Layout.atom σ.scene.M _).prod (.atom σ.scene.T _)))

def layout : Layout Plane d.X :=
  d.baseLayout.prod (.atom σ.scene.T _)

/-- A probe contribution inserted into each tag. -/
abbrev Blocks := Fin σ.N → d.Alt → Matrix d.Row d.Col (𝓞 K)

/-- Stack at M. Coefficients vanish unless the masks match; on matching
masks they are transport coefficient times probe contribution. -/
def stack (z : d.Blocks) : d.X → 𝓞 K :=
  fun ((a, x, (i, l, y, c), b), r) =>
    if a = d.minus ∘ x ∧ b = d.plus ∘ y then
      (∏ j, (d.R i j (y j) (x j) : 𝓞 K)) * z i l r c
    else 0

/-- Differences from the first probe, stacked over the first j labels. -/
def old (j : ℕ) : d.Blocks :=
  fun i l => if i.val < j then d.probe i d.first - d.probe i l else 0

/-- Singleton tag at a given target and the first alternative. -/
def spike (target : Fin σ.N) (z : Matrix d.Row d.Col (𝓞 K)) : d.Blocks :=
  fun i l => if i = target ∧ l = d.first then z else 0

/-- Tensor accumulating probe differences. -/
def U (j : ℕ) : d.X → 𝓞 K :=
  d.stack (d.old j)

/-- Tensor holding the first probe at the target. -/
def C (target : Fin σ.N) : d.X → 𝓞 K :=
  d.stack (d.spike target (d.probe target d.first))

/-- Reference price: mask wires AL and MT, transport wire LM,
and probe-row wire MT (here use row rather than column dimension). -/
def P : ℝ :=
  dist σ.scene.A σ.scene.L * log (card d.MinusN) +
  dist σ.scene.L σ.scene.M * log (card d.DN) +
  dist σ.scene.M σ.scene.T * log (card d.PlusN) +
  dist σ.scene.M σ.scene.T * log (card d.Row)

/-! ## Basic lemmas -/

lemma layout_supp : d.layout.supp ⊆ σ.scene.sites := by
  unfold layout baseLayout
  repeat' first
  | refine (Layout.supp_prod ..).trans (Set.union_subset ?_ ?_)
  | refine (Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr ?_)
  all_goals simp

lemma stack_apply (z : d.Blocks) (a x i l y c b r) :
    d.stack z ((a, x, (i, l, y, c), b), r) =
      if a = d.minus ∘ x ∧ b = d.plus ∘ y then
        (∏ j, (d.R i j (y j) (x j) : 𝓞 K)) * z i l r c
      else 0 := rfl

/-- Entry rule after embedding into K or reducing. -/
lemma map_stack_apply {A : Type} [CommRing A] (f : 𝓞 K →+* A)
    (z : d.Blocks) (a x i l y c b r) :
    (f ∘ d.stack z) ((a, x, (i, l, y, c), b), r) =
      if a = d.minus ∘ x ∧ b = d.plus ∘ y then
        (∏ j, (d.R i j (y j) (x j) : A)) * f (z i l r c)
      else 0 := by
  simp only [Function.comp_apply, stack_apply, apply_ite f, map_mul, map_prod,
    map_intCast, map_zero]

end Cost.Data
end OAI.NumberTheory.ABC
