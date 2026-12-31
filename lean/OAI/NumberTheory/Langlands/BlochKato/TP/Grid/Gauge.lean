module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Stage
public import OAI.NumberTheory.Langlands.BlochKato.TP.Growth
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.UltraAdd

/-!
# Batch gauges: the unary axiom
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Grid

open Function Filter Studio
open scoped ENNReal

/-! ### Batches -/

section

/-- Shared transfer data. -/
structure World (P S : Type) [AddCommGroup P] [AddCommGroup S] where
  s : Space P S
  E : ℕ → Point
  weight : ℕ → ℝ≥0∞
  κ : ℕ → Cardinal.{0}
  T : Point.Transfer E Scale.uf.ultra weight κ

theorem World.pull {P S : Type} [AddCommGroup P] [AddCommGroup S] (X : World P S)
    {p : ℕ → Prop} (h : ∀ᶠ n in Scale.uf.f, p n) : ∀ᶠ ω in X.T.env, p (X.T.idx ω) :=
  eventually_map.mp (X.T.projection.symm ▸ h)

/-- Batch of twists. -/
abbrev Plan (P S : Type) [Zero P] [Zero S] (I : ℕ → Type) := ∀ n, I n → Twist P S

variable {P S : Type} [AddCommGroup P] [AddCommGroup S] [Lattice P] [PartialOrder S] [Turn S]
variable {I : ℕ → Type}

def Rect (d : Plan P S I) : Prop :=
  ∀ᶠ n in Scale.uf.f, ∀ i, (d n i).2 = 0

namespace Space

variable (s : Space P S)

def total (d : Plan P S I) (n : ℕ) : ℝ := ∑ᶠ i, s.vol (d n i)

abbrev Tall (d : Plan P S I) := ∀ᶠ n in Scale.uf.f, ∀ i, s.High (d n i)

/-- Allowed batch, with no growth requirement on number of rows. -/
structure Good (d : Plan P S I) : Prop where
  finite : ∀ n, Finite (I n)
  high : ∀ᶠ n in Scale.uf.f, ∀ i, s.High (d n i)
  axes : ∃ a : Finset ℕ, ∀ᶠ n in Scale.uf.f, ∀ i, (d n i).axes ⊆ a
  qp : Scale.QP' (s.total d)

end Space

structure System (X : World P S) where
  stage (n : ℕ) : Model X.s (X.E n)

variable {X : World P S}

namespace System

variable (A : System X)

structure OK : Prop where
  space : X.s.OK
  finite : ∀ n, X.weight n ≠ ⊤
  stage : ∀ n, (A.stage n).OK

abbrev ambient (I : ℕ → Type) : Type :=
  X.T.Obj (fun n ↦ I n → (A.stage n).V)

def w (d : Plan P S I) : Submodule X.T.target.R (A.ambient I) :=
  X.T.submodule (fun n ↦ Submodule.pi Set.univ fun i ↦ (A.stage n).W (d n i))

variable {A}

omit [Lattice P] [PartialOrder S] [Turn S] in
theorem mem_w {d : Plan P S I} {z : A.ambient I} :
    z ∈ A.w d ↔ ∀ᶠ ω in X.T.env, ∀ i,
      X.T.rep z ω i ∈ (A.stage _).W (d _ i) := by
  simp only [w, Point.Transfer.mem_submodule, Submodule.mem_pi, Set.mem_univ,
    forall_const]

end System

end

/-! ### Batch gauges: the unary axiom -/

section

variable {P S : Type} [AddCommGroup P] [AddCommGroup S] [Lattice P] [PartialOrder S] [Turn S]
variable {I J : ℕ → Type} {X : World P S}

abbrev Deck (I J : ℕ → Type) (P : Type) := ∀ n, J n → Card (I n) P

def Space.Deals (s : Space P S) (x : ℕ) (d : Plan P S I) (e : Plan P S J)
    (C : Deck I J P) : Prop :=
  ∀ᶠ n in Scale.uf.f, ∀ j, s.Valid x (d n) (e n j) (C n j)

def System.Read (A : System X) (x : ℕ) (d : Plan P S I) (e : Plan P S J)
    (C : Deck I J P) (z : A.ambient I) (w : A.ambient J) : Prop :=
  ∀ᶠ ω in X.T.env, ∀ j, (A.stage (X.T.idx ω)).Read x
    (d _) (e _ j) (C _ j) (X.T.rep z ω) (X.T.rep w ω j)

/-- A submodule for each batch of sections. Conditions asked separately on domains. -/
structure Gauge (A : System X) where
  val {I : ℕ → Type} (d : Plan P S I) : Submodule X.T.target.R (A.ambient I)

abbrev Domain (P S : Type) [Zero P] [Zero S] := ∀ I, Plan P S I → Prop

abbrev Space.rectDomain (s : Space P S) : Domain P S :=
  fun _ d ↦ s.Good d ∧ Rect d

abbrev Space.fullDomain (s : Space P S) : Domain P S :=
  fun _ d ↦ s.Good d

namespace Gauge

variable {A : System X}

/-- Unary rule on a domain. -/
structure RuleOn (g : Gauge A) (D : Domain P S) : Prop where
  le {I : ℕ → Type} {d} : D I d → g.val d ≤ A.w d
  read {I J : ℕ → Type} {d e} : D I d → D J e →
    ∀ {x C}, X.s.Deals x d e C →
      ∀ {z w}, z ∈ g.val d → w ∈ A.w e → A.Read x d e C z w → w ∈ g.val e

/-- Unary rule on good rectangular batches. -/
abbrev RectRule (g : Gauge A) := g.RuleOn X.s.rectDomain

/-- Unary rule on good batches. -/
abbrev Rule (g : Gauge A) := g.RuleOn X.s.fullDomain

instance : Nonempty (Gauge A) := ⟨⟨fun _ ↦ ⊥⟩⟩

end Gauge

def System.Echo (A : System X) (x : ℕ) (e : Plan P S J) (C : Deck I J P)
    (z : A.ambient I) (w : A.ambient J) : Prop :=
  ∀ᶠ ω in X.T.env, ∀ k, (A.stage (X.T.idx ω)).Echo x (e _ k) (C _ k)
    (X.T.rep z ω) (X.T.rep w ω k)

end

end OAI.NumberTheory.Langlands.BlochKato.TP.Grid
