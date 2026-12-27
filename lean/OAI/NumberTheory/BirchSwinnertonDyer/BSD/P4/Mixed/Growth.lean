module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mixed.Tape
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ModelPlan.Rich

/-!
# Unary seeds on a common supply of supports

Joint tameness is requested via `Reel`, a family with budget. Require
solutions at each sufficiently large fixed band radius; the short and
middle markers can vary, subject to reaching the chosen endpoint cost.

As a particular case this allows a family parametrized by all log-cutoffs
and supplied axes, with parameter linear in absolute log-cutoff,
exact marker endpoints and minimal supports. See `Bench` and `BenchPull`: for
tapes this universal family suffices.

Each seed request can have its own cost. We can join finitely many
requests by taking a common larger cost and band radius.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mixed
open P2 Filter

abbrev Request := (α : Type) → Reel α → Prop

variable {α : Type} {g g' : ℝ}

/-- Centered band with endpoints ±t times scale. -/
structure Reel.Center (r : Reel α) (t : ℝ) : Prop where
  high : ∀ i, r.h i = t * Real.exp (r.c i)
  far : ∀ i, r.z i = t * Real.exp (r.c i)

/-- Require solutions with band centered, all sufficiently large
radii; marker endpoints reaching cost g. -/
def Grows (U : Scope) (g : ℝ) (P : Request) : Prop :=
  ∀ᶠ t in atTop, ∀ {α : Type} (r : Reel α),
    r.Center t → r.OK U g → P α r

def Green (U : Scope) (P : Request) : Prop :=
  ∃ g, Grows U g P

/-- Available on any rich system. -/
def Evergreen (P : Request) : Prop :=
  ∀ M : ModelPlan, M.Rich → Green M.Allows P

variable {U W : Scope} {P Q T : Request}

namespace Grows

lemma mono (h : Grows U g P) (le : g ≤ g') : Grows U g' P :=
  Filter.Eventually.mono h (fun _ ht _ r c o => ht r c (o.mono le))

lemma restrict (h : Grows U g P) (le : ∀ B, W B → U B) : Grows W g P :=
  Filter.Eventually.mono h (fun _ ht _ r c o => ht r c
    ⟨o.light, fun i => le _ (o.blocks i), o.lin, o.bound⟩)

lemma imp (h : Grows U g P)
    (f : ∀ {α : Type} (r : Reel α), P α r → Q α r) :
    Grows U g Q :=
  Filter.Eventually.mono h (fun _ ht _ r c o => f r (ht r c o))

lemma and (h : Grows U g P) (k : Grows U g Q) :
    Grows U g (fun α r => P α r ∧ Q α r) :=
  (Filter.Eventually.and h k).mono (fun _ ht _ r c o => ⟨ht.1 r c o, ht.2 r c o⟩)

lemma green (h : Grows U g P) : Green U P := ⟨g,h⟩

end Grows

namespace Green

lemma restrict (h : Green U P) (le : ∀ B, W B → U B) : Green W P :=
  let ⟨_,h⟩ := h
  (h.restrict le).green

lemma imp (h : Green U P)
    (f : ∀ {α : Type} (r : Reel α), P α r → Q α r) :
    Green U Q :=
  let ⟨_,h⟩ := h
  (h.imp f).green

lemma and (h : Green U P) (k : Green U Q) :
    Green U (fun α r => P α r ∧ Q α r) :=
  let ⟨_,h⟩ := h
  let ⟨_,k⟩ := k
  ((h.mono (le_max_left ..)).and (k.mono (le_max_right ..))).green

end Green

namespace Evergreen

lemma imp (h : Evergreen P)
    (f : ∀ {α : Type} (r : Reel α), P α r → Q α r) :
    Evergreen Q :=
  fun M m => (h M m).imp f

lemma and (h : Evergreen P) (k : Evergreen Q) :
    Evergreen (fun α r => P α r ∧ Q α r) :=
  fun M m => (h M m).and (k M m)

lemma pair (h : Evergreen P) (k : Evergreen Q)
    (f : ∀ {α : Type} (r : Reel α), P α r → Q α r → T α r) :
    Evergreen T :=
  (h.and k).imp fun r ⟨a,b⟩ => f r a b

lemma light : Evergreen (fun _ r => r.b.Light) := by
  intro _ _
  exact ⟨0,Eventually.of_forall (fun _ _ _ _ o => o.light)⟩

end Evergreen

variable (R : Realization) [R.World]

def Solo (a : UW) : Request :=
  fun _ r => Nonempty (Tape R r a)

def Plays (a : UW) (δ : Matrix a.ι a.ι ℤ) : Request :=
  fun _ r => ∃ x : Tape R r a, x.Plays x δ

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mixed
