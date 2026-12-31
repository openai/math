module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Model.Mist
public import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Expand

/-!
# Viewing screen
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Grid

open Function Filter Studio
open scoped ENNReal

variable {P S : Type} [AddCommGroup P] [AddCommGroup S] [Lattice P] [PartialOrder S] [Turn S]
variable {I : ℕ → Type}
variable {X : World P S} {A : System X}

abbrev Nets (g : Mesh I P) :=
  ∀ᶠ n in Scale.uf.f, ∀ i, Apart (g n i)

namespace Space

/-- Viewing geometry: a grid of thin targets, fresh at their marks. -/
structure View (s : Space P S) (x : ℕ) (d : Plan P S I)
    {g : Mesh I P} (c : Plan P S (Expand g)) : Prop where
  tall : s.Tall d
  nets : Nets g
  fresh : ∀ᶠ n in Scale.uf.f, ∀ j : Expand g n, Agree x j.m (d n j.i) 0
  thin : ∀ᶠ n in Scale.uf.f, ∀ j, s.Thin x j.m (c n j)
  slices : s.Slices x d c

end Space

namespace System

def cloud (A : System X) (x : ℕ) {g : Mesh I P} (c : Plan P S (Expand g)) :
    Submodule X.T.target.R (A.ambient (Expand g)) :=
  X.T.submodule (fun n ↦ Submodule.pi Set.univ fun j ↦
    (A.stage n).mist x j.m (c n j))

structure Screen (A : System X) (x : ℕ) (d : Plan P S I)
    {g : Mesh I P} (c : Plan P S (Expand g)) : Prop where
  view : X.s.View x d c
  cloud : A.cloud x (onSpots g d) = A.cloud x c

variable {x : ℕ} {d : Plan P S I} {g : Mesh I P} {c : Plan P S (Expand g)}

theorem mem_cloud {w : A.ambient (Expand g)} :
    w ∈ A.cloud x c ↔ ∀ᶠ ω in X.T.env, ∀ j,
      X.T.rep w ω j ∈ (A.stage _).mist x j.m (c _ j) := by
  simp only [cloud, Point.Transfer.mem_submodule, Submodule.mem_pi, Set.mem_univ, forall_const]

end System

end OAI.NumberTheory.Langlands.BlochKato.TP.Grid
