module

public import OAI.NumberTheory.Langlands.WireSys.Emb.Emb

/-!
# Tagged edges

An edge is tagged if it can be unmoored from its row endpoint after
restricting that row wire to a flat pin.
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Badge

open NumberTheory.Langlands

open scoped Ac
open Filter

variable {W : Ac.{0}} [Tensor W]

variable {R C : W} {B L : WireSys W} (j : B.Emb L)

/-- Uniform pin bound, including across spectators. -/
def Capped (w : L.pred R) (k : ℝ) : Prop :=
  ∀ (Y : W) (x : B.pred (R ⊗ₒ Y)), k * rk (j x ⊓ L.ten.cyl Y w) ≤ rk x

/-- Defect between edge and column substitute. -/
def defect (w : L.pred R) (k : ℝ) (P : B.pred (R ⊗ₒ C)) (D : L.pred C) : ℝ :=
  rk P + rk D - 2 * (k * rk (j P ⊓ L.ten.rect w D))

/-- The pin nearly saturates its bound even on the full wire;
and the edge conditioned by this pin nearly equals a column cut. -/
def Tagged (ε : ℝ) (P : B.pred (R ⊗ₒ C)) : Prop :=
  ∃ (w : L.pred R) (k : ℝ), 0 ≤ k ∧ Capped j w k ∧
    1 - ε ≤ k * rk w ∧ ∃ D : L.pred C, defect j w k P D ≤ ε

/-- Approximable in rank by tagged edges on these very wires. -/
def Flickers (P : B.pred (R ⊗ₒ C)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ P' : B.pred (R ⊗ₒ C), Tagged j ε P' ∧ dist P' P ≤ ε

variable {j} {ε η : ℝ}

lemma Tagged.mono {P : B.pred (R ⊗ₒ C)} (h : Tagged j ε P) (le : ε ≤ η) :
    Tagged j η P := by
  obtain ⟨w,k,a,b,c,d,e⟩ := h
  exact ⟨_,_,a,b,(by linarith),d,e.trans le⟩

variable (B)

/-- Family of row wires, column wires, and edges. -/
structure Bolts where
  R : ℕ → W
  C : ℕ → W
  massR (a) : B.mass (R a) = 1
  massC (b) : B.mass (C b) = 1
  P (a b) : B.pred (R a ⊗ₒ C b)

/-- Single edge. -/
structure Button where
  R : W
  C : W
  massR : B.mass R = 1
  massC : B.mass C = 1
  P : B.pred (R ⊗ₒ C)

variable {B}

/-- Only diagonal edges require tags. -/
def Sticks (j : B.Emb L) (p : Bolts B) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, Tagged j ε (p.P n n)

abbrev Bolts.get (p : Bolts B) (a b : ℕ) : Button B :=
  ⟨_,_,p.massR a,p.massC b,p.P a b⟩

def Button.rep (p : Button B) : Bolts B :=
  ⟨fun _ => p.R, fun _ => p.C, fun _ => p.massR, fun _ => p.massC, fun _ _ => p.P⟩

end OAI.ArithmeticGeometry.Langlands.Viaduct.Badge
