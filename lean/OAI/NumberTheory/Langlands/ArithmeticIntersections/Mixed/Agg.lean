module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithNeutral
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Average
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Density
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Passage.Total

/-!
# Aggregation along an arithmetic passage

First finite averages (neutral amplification and direct sum), then take
a limit. Maps can incorporate arbitrary "relabelings" of the finite cells.
The operation is used for `mixed:assembled` and `toric:assembly`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Arith Filter

variable {I : Type}

/-- Aggregation setup. -/
structure Agg (U : UFrame I) (R : I → Arith) (S : Arith) (ι : I → Type) where
  p : Passage U R S
  avg (i : I) : Avg (R i) (ι i)

/-- A bundle for each cell, in each row. -/
abbrev Grid (R : I → Arith) (ι : I → Type) := ∀ i, ι i → (R i).Bundle

variable {U : UFrame I} {R : I → Arith} {S : Arith} {ι : I → Type}

namespace Grid

abbrev Cuts (X : Grid R ι) := ∀ i j, (X i j).Cut

/-- Integral arrows indexed by rows and two cells therein. -/
abbrev Arrows (X Y : Grid R ι) := ∀ i j k, Mor (X i j).obj (Y i k).obj

/-- Admissible grid. -/
structure Good (X : Grid R ι) (U : UFrame I) : Prop where
  neutral : ∀ᶠ i in U.f, ∀ j, (X i j).Neutral
  bounded : ∃ M : ℝ, ∀ᶠ i in U.f, ∀ j, (X i j).rank ≤ M

end Grid

namespace Agg

abbrev Perm (ι : I → Type) := ∀ i, Equiv.Perm (ι i)

variable (A : Agg U R S ι) (X : Grid R ι)

/-- Average each row. -/
abbrev row : ∀ i, (R i).Bundle :=
  fun i => (A.avg i).bundle (X i)

@[instance_reducible]
def bundle : S.Bundle :=
  A.p.total (A.row X)

/-- Canonical bridge from the averages. -/
def bridge (u : UI U (A.row X)) : Bridge A.p (A.row X) (A.bundle X) :=
  A.p.toTotal u

/-- Aggregating integral arrows.

In row `i`, take arrows at cell pairs `(j, σ i j)`. -/
def map (Y : Grid R ι) (σ : Perm ι) (f : X.Arrows Y) :
    Mor (A.bundle X).obj (A.bundle Y).obj :=
  A.p.totalMor (A.row X) (A.row Y) fun i =>
    (A.avg i).map (X i) (Y i) (σ i) (fun j => f i j (σ i j))

abbrev mapG (Y : Grid R ι) (σ : Perm ι) (f : X.Arrows Y) :=
  (A.bundle X).map (A.bundle Y) (A.map X Y σ f)

abbrev rowCut (c : X.Cuts) : ∀ i, (A.row X i).Cut :=
  fun i => (A.avg i).cut (X i) (c i)

/-- Aggregation of cuts (returns a correct output when one exists). -/
def cut (c : X.Cuts) : (A.bundle X).Cut :=
  A.p.totalCut (A.row X) (A.rowCut X c)

/-- The cut relation (we include goodness of the grid). -/
structure Cut (c : X.Cuts) (b : (A.bundle X).Cut) : Prop where
  good : X.Good U
  ui : UI U (A.row X)
  cut : (A.bridge X ui).Cut (A.rowCut X c) b

variable {A X} in
theorem Cut.self {c b} (h : A.Cut X c b) : A.Cut X c (A.cut X c) :=
  ⟨h.good, h.ui, A.p.totalCut_spec _ h.ui ⟨b, h.cut⟩⟩

end Agg

/-!
## Laws
-/

namespace Agg

open scoped Ac Topology

variable (A : Agg U R S ι)
include A

theorem finite (i : I) : Finite (ι i) := (A.avg i).finite
theorem nonempty (i : I) : Nonempty (ι i) := (A.avg i).nonempty

omit A

structure Ready : Prop where
  valid (i : I) : (A.avg i).Valid
  neutralTensor (i : I) : NeutralTensor (R i)

/-- Laws for aggregation. -/
structure Laws : Prop where
  ui {X : Grid R ι} : X.Good U → UI U (A.row X)
  neutral {X : Grid R ι} : X.Good U → (A.bundle X).Neutral

  -- Cuts
  uniq {X c b d} : A.Cut X c b → A.Cut X c d → b = d
  congr {X : Grid R ι} {c b} {d : X.Cuts} :
    A.Cut X c b → (Most U.f fun i j => c i j = d i j) → A.Cut X d b
  top {X : Grid R ι} : X.Good U → A.Cut X (fun _ _ => ⊤) ⊤
  bot {X : Grid R ι} : X.Good U → A.Cut X (fun _ _ => ⊥) ⊥

  inf {X c b d e} :
    A.Cut X c b → A.Cut X d e → A.Cut X (fun i j => c i j ⊓ d i j) (b ⊓ e)
  sup {X c b d e} :
    A.Cut X c b → A.Cut X d e → A.Cut X (fun i j => c i j ⊔ d i j) (b ⊔ e)

  -- Ranks and degree lower bounds
  rank {X c b} : A.Cut X c b →
    Tendsto (fun i => avgReal (fun j => (R i).rank (c i j).obj)) U.f (𝓝 (S.rank b.obj))
  lower {X : Grid R ι} (_ : X.Good U) (c : X.Cuts) {r : ℝ} :
    (∀ᶠ i in U.f, ∀ j, (r : EReal) ≤ (X i j).d (c i j)) →
    A.Cut X c (A.cut X c) ∧ (r : EReal) ≤ (A.bundle X).d (A.cut X c)

  -- Interaction with arrows
  push {X Y : Grid R ι} (σ : Perm ι) (f : X.Arrows Y) {c b} (d : Y.Cuts) :
    Y.Good U → A.Cut X c b →
    (Most U.f fun i j =>
      ((X i j).map (Y i (σ i j)) (f i j (σ i j))).push (c i j) = d i (σ i j)) →
    A.Cut Y d ((A.mapG X Y σ f).push b)

  pull {X Y : Grid R ι} (σ : Perm ι) (f : X.Arrows Y) {d e} (c : X.Cuts) :
    X.Good U → A.Cut Y d e →
    (Most U.f fun i j =>
      ((X i j).map (Y i (σ i j)) (f i j (σ i j))).pull (d i (σ i j)) = c i j) →
    A.Cut X c ((A.mapG X Y σ f).pull e)
  map_id {X : Grid R ι} (σ : Perm ι) (f : X.Arrows X) :
    X.Good U → (Most U.f fun i j => σ i j = j ∧ f i j j = aid _) →
    A.map X X σ f = aid _
  map_seq {X Y Z : Grid R ι} (σ τ υ : Perm ι)
      (f : X.Arrows Y) (g : Y.Arrows Z) (h : X.Arrows Z) :
    X.Good U → Y.Good U → Z.Good U →
    (Most U.f fun i j => τ i (σ i j) = υ i j ∧
      f i j (σ i j) ≫ₐ g i (σ i j) (υ i j) = h i j (υ i j)) →
    A.map X Y σ f ≫ₐ A.map Y Z τ g = A.map X Z υ h

class API : Prop where
  laws {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith} {ι : I → Type}
    (A : Agg U R S ι) : A.Ready → A.Laws

end Agg

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
