module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Setting.Spindle
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.GlassAQ

/-!
# Calibration with a singleton-supported basis

We exhibit a basis at tower level — actual rectangular witnesses,
not just rank equalities. In this basis the pinned operators
(Frobenius and coefficient actions) have scalar matrices equal
to the crystalline ones.
 -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta

open _root_.CategoryTheory CategoryTheory Log P2 P3.Vol P4

variable {R : Realization} {s : Setting} {p : Nat.Primes}
variable {X Y : Wallet R.W} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Matrix of an arithmetic arrow, changed to the tower. -/
def Wallet.tower (p : Nat.Primes) (f : X ⟶ Y) :
    Matrix Y.back.shape X.back.shape (R.F p) :=
  ((Wallet.bill _).map f).matrix.map (R.af p)

/-- A basis of a tower object. -/
structure Needle (p : Nat.Primes) (X : Wallet R.W) (ι : Type) [Fintype ι] [DecidableEq ι] where
  col : Matrix X.back.shape ι (R.F p)
  row : Matrix ι X.back.shape (R.F p)
  cr : col * row = Wallet.tower p (𝟙 X)
  rc : row * col = 1

/-- In this basis, the operator reads as the given scalar matrix. -/
def Needle.Reads (n : Needle p X ι) (f : X ⟶ X) (a : Matrix ι ι ℚ_[p]) : Prop :=
  Wallet.tower p f = n.col * a.map (algebraMap ℚ_[p] (R.F p)) * n.row

/-- The whole witness is localized. -/
def Needle.Local [R.World] (n : Needle p X ι) (U : Set ℝ) : Prop :=
  (∀ i j, n.col i j ∈ (R.paletteFPlus p).live U) ∧
  ∀ i j, n.row i j ∈ (R.paletteFPlus p).live U

/-- Tower calibration at singleton. -/
def CompassAt (s : Setting) (x : ℝ) (X : s.A) (phi : X ⟶ X) (op : s.J → (X ⟶ X)) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℚ_[s.p] s.V),
    ∃ n : Needle s.p X ι, n.Local (s.B.model.spread {x}) ∧
      n.Reads phi (LinearMap.toMatrix b b s.φ) ∧
      ∀ a, n.Reads (op a) (LinearMap.toMatrix b b (s.ψ a))

abbrev Compass (s : Setting) := CompassAt s s.k.o

/-- The arithmetic model can be moved to any spare axis, with tower comparison there. -/
def Moved (s : Setting) (X : s.SA) (phi : X ⟶ X) (op : s.J → (X ⟶ X)) : Prop :=
  ∀ x ∈ s.B.model.axes, x ∉ Set.range s.B.axis →
    ∃ (Y : s.SA) (psi : Y ⟶ Y) (g : s.J → (Y ⟶ Y)) (e : X ≅ Y),
      CompassAt s x (s.report.obj Y) (s.report.map psi) (fun a => s.report.map (g a)) ∧
      phi ≫ e.hom = e.hom ≫ psi ∧
      ∀ a, op a ≫ e.hom = e.hom ≫ g a

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
