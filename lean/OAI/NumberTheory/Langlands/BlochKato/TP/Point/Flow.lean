module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Seed
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Flow from a family of seeds to a point

The shared core of germination and completion.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Point

open Filter
open scoped Topology ENNReal

variable {I : Type}

/-- Like a lift, over a family. -/
structure Flow (S : I → Seed) (u : Ultrafilter I) (s : I → ℝ≥0∞) where
  target : Point
  X : Type
  [action : MulAction target.M X]
  [inh : Nonempty X]
  stone : target.Stone X
  Ω : Type
  idx : Ω → I
  env : Filter Ω
  projection : env.map idx = (u : Filter I)
  rep : X → (ω : Ω) → (S (idx ω)).D
  ext {x y} : (∀ᶠ ω in env, rep x ω = rep y ω) → x = y
  compact {α : Type} [Finite α] (A : ∀ i, Set (α → (S i).D)) :
    (∀ᶠ i in u, Pre.stable (S i).M (A i)) →
    target.Compact {x : α → X | ∀ᶠ ω in env, (fun j => rep (x j) ω) ∈ A (idx ω)}
  cost {α : Type} [Finite α] (A B : ∀ i, Set (α → (S i).D)) :
    (∀ᶠ i in u, Pre.stable (S i).M (A i)) →
    (∀ᶠ i in u, Pre.stable (S i).M (B i)) →
    Tendsto (fun i => s i * (S i).h (A i) (B i)) u (𝓝 (target.h
      {x : α → X | ∀ᶠ ω in env, (fun j => rep (x j) ω) ∈ A (idx ω)}
      {x | ∀ᶠ ω in env, (fun j => rep (x j) ω) ∈ B (idx ω)}))
  solve {α β : Type} [Finite α] [Finite β]
      (R : ∀ i, Set ((α → (S i).D) × (β → (S i).D))) :
    (∀ᶠ i in u, Pre.stable (S i).M (R i)) → ∀ x : α → X,
    (∀ᶠ ω in env, ∃ y, ((fun j => rep (x j) ω), y) ∈ R (idx ω)) →
    ∃ y : β → X, ∀ᶠ ω in env, ((fun j => rep (x j) ω), (fun j => rep (y j) ω)) ∈ R (idx ω)

attribute [instance] Flow.action Flow.inh

def Flowing : Prop :=
  ∀ {I : Type} (S : I → Seed) (u : Ultrafilter I) (s : I → ℝ≥0∞),
    (∀ i, s i ≠ 0) → (∀ i, s i ≠ ⊤) → Nonempty (Flow S u s)

theorem Flowing.germination (h : Flowing) : Germination := by
  intro S
  obtain ⟨F⟩ := h (fun _ : Unit => S) (pure ()) (fun _ => 1)
    (fun _ => one_ne_zero) (fun _ => ENNReal.one_ne_top)
  have : F.env.NeBot := (map_neBot_iff (f := F.idx)).mp (by rw [F.projection]; infer_instance)
  refine ⟨{
    target := F.target
    X := F.X
    stone := F.stone
    Ω := F.Ω
    env := F.env
    rep := F.rep
    ext := F.ext
    compact := fun ha => F.compact (fun _ => _) (.of_forall (fun _ => ha))
    cost := ?_
    solve := fun R hr => F.solve (fun _ => R) (.of_forall (fun _ => hr))
  }⟩
  intro α _ A B ha hb
  refine tendsto_nhds_unique (F.cost (fun _ => A) (fun _ => B) (.of_forall fun _ => ha)
    (.of_forall fun _ => hb)) ?_
  simp only [one_mul]
  exact tendsto_const_nhds

end OAI.NumberTheory.Langlands.BlochKato.TP.Point
