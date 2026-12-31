module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Badge.Tag
public import OAI.NumberTheory.Langlands.TensorPP.PortPP
public import OAI.NumberTheory.Langlands.Port.Apart
public import OAI.NumberTheory.Langlands.Grid.GridGen

/-!
# Array layouts
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Badge

open NumberTheory.Langlands

open scoped Ac
open Filter

variable {W : Ac.{0}} [Tensor W]

open Grid

variable {ι κ : Type} {R : ι → W} {C : κ → W} {X Y : W}

/-- Rooms for list entries, pairwise apart. -/
structure Sleeve (R : ι → W) (X : W) where
  p (i) : Port (R i) X
  apart : Pairwise fun i k => (p i).Apart (p k)

/-- Countably many pairwise-apart unit ports. -/
def Packs (r : W → ℝ) : Prop :=
  ∀ (R : ℕ → W), (∀ n, r (R n) = 1) → ∃ X, r X = 1 ∧ Nonempty (Sleeve R X)

def Sleeve.post (u : Sleeve R X) (q : Port X Y) : Sleeve R Y where
  p i := (u.p i).trans q
  apart _ _ h := (u.apart h).post q

def Sleeve.pre {R' : ι → W} (u : Sleeve R X) (q : ∀ i, Port (R' i) (R i)) :
    Sleeve R' X where
  p i := (q i).trans (u.p i)
  apart _ _ h := (u.apart h).through ⟨_, rfl⟩ ⟨_, rfl⟩

def Sleeve.select (u : Sleeve R X) (f : κ → ι) (hf : Function.Injective f) :
    Sleeve (fun k => R (f k)) X where
  p k := u.p (f k)
  apart _ _ h := u.apart (fun e => h (hf e))

variable (B : WireSys W)

/-- Sleeve presentation. -/
def grid (P : ∀ i j, B.pred (R i ⊗ₒ C j))
    (u : Sleeve R X) (v : Sleeve C Y) (e : ι × κ) : B.pred (X ⊗ₒ Y) :=
  B.ten.port ((u.p e.1).tensor (v.p e.2)) (P e.1 e.2)

variable {B}

/-- Sleeve presentation of a grid of copies of the same edge. -/
abbrev Button.read (p : Button B) (u : Sleeve (fun _ : ι => p.R) X)
    (v : Sleeve (fun _ : κ => p.C) Y) :=
  grid B (fun _ _ => p.P) u v

abbrev Bolts.read (p : Bolts B) (s : ι → ℕ) (t : κ → ℕ)
    (u : Sleeve (fun i => p.R (s i)) X) (v : Sleeve (fun j => p.C (t j)) Y) :=
  grid B (fun i j => p.P (s i) (t j)) u v

variable (r : Expr (ℕ × ℕ) → ℝ)

def Presents (p : Button B) : Prop :=
  ∀ X Y, B.mass X = 1 → B.mass Y = 1 →
    ∀ (u : Sleeve (fun _ : ℕ => p.R) X) (v : Sleeve (fun _ : ℕ => p.C) Y)
      (w : Expr (ℕ × ℕ)), rk (w.eval (p.read u v)) = r w

def Arrives (p : Bolts B) : Prop :=
  ∀ (w : Expr (ℕ × ℕ)) (ε : ℝ), 0 < ε → ∃ N : ℕ,
    ∀ s t : ℕ → ℕ, (∀ i, N ≤ s i) → (∀ i, N ≤ t i) →
      ∀ X Y, B.mass X = 1 → B.mass Y = 1 →
        ∀ (u : Sleeve (fun i => p.R (s i)) X) (v : Sleeve (fun j => p.C (t j)) Y),
          |rk (w.eval (p.read s t u v)) - r w| < ε

end OAI.ArithmeticGeometry.Langlands.Viaduct.Badge
