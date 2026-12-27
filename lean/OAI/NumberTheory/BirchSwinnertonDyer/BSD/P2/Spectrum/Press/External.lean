module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Rank.Rank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum.Press.Sector
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Finsupp.Weight

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum


namespace Press

open Gauss MeasureTheory Filter
open scoped Classical Topology

variable {d : Type} [Fintype d]

/-- Euclidean pairing, base coordinate first. -/
def dot (x y : Plane d) : ℝ :=
  x.1 * y.1 + ∑ i, x.2 i * y.2 i

/-- Density of the limiting measure, up to normalization
(ambient dimension `card d + 1`). -/
def density (x : Plane d) : ℝ :=
  ((Real.sqrt (x.1^2 + ∑ i, (x.2 i)^2))^(Fintype.card d + 2))⁻¹

def lam (d : Type) [Fintype d] : Measure (Plane d) :=
  volume.withDensity fun x => ENNReal.ofReal (density x)


abbrev Board (J Item : Type) := Finset ((J → ℚ) × Item)

/-- Linear combination. -/
def lc {J : Type} [Fintype J] {A : Type*} [AddCommMonoid A] [Module ℚ A]
    (F : J → A) (v : J → ℚ) : A := ∑ j, v j • F j

namespace Model
variable {J K Item : Type} (W : Board J Item)
  (leg : Item → K) (b : Item → ℝ) (T a : ℝ)

abbrev fiber (k : K) := {i : W // leg i.val.2 = k}

abbrev Count (k : K) := fiber W leg k → ℕ
abbrev Menu : Option K → Type
| none => J →₀ ℕ
| some k => Count W leg k

variable {W leg} {k : K}

def bonus (m : Count W leg k) := ∑ i : fiber W leg k, b i.val.val.2 * m i

def expr [Fintype J] (m : Count W leg k) : MvPolynomial J ℚ :=
  ∏ i, (lc MvPolynomial.X i.val.val.1)^m i

abbrev row (x : ∀ l, Menu W leg l) : J →₀ ℕ := x none

variable (W leg) [Fintype J] [Fintype K]

def game : Game (Option K) ℚ where
  D := Menu W leg
  entry x := AddMonoidAlgebra.coeff (∏ k, expr (x (some k))) (row x)
  score x := ((∑ k, bonus b (x (some k))) - a * (row x).degree) / T

def stat : ∀ l, Menu W leg l → ℝ
| none, w => -(a * w.degree) / T
| some _, m => bonus b m / T

theorem score_stat (x) : (game W leg b T a).score x = ∑ l, stat W leg b T a l (x l) := by
  simp only [game,Fintype.sum_option,stat,←Finset.sum_div,row]; ring

end Model

def factorC (d : Type) [Fintype d] :=
  Real.Gamma ((Fintype.card d + 2)/2) / Real.pi ^ ((Fintype.card d : ℝ)/2)

/-- Measures and needed properties. -/
structure Basis (d : Type) [Fintype d] where
  nu : ℝ → Measure (Plane d)
  pos : 0 < factorC d
  ac (T : ℝ) : 0 < T → nu T ≪ volume
  integrable (T : ℝ) (f : Plane d → ℝ) : Measurable f →
    (∀ᶠ x in 𝓝 0, f x = 0) → (∃ C : ℝ, ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖)) →
    Integrable f (nu T)
  lam_finite {s : Set (Plane d)} : sᶜ ∈ 𝓝 0 → lam d s < ⊤
  converge (f : Plane d → ℝ) : Integrable f (lam d) →
    Tendsto (fun T => ∫ x, f x ∂nu T) atTop (𝓝 (factorC d * ∫ x, f x ∂lam d))
  formula (p : SVal d) (hp : Climate p) (P : Page d)
    (T a : ℝ) (hT : 0 < T)
    {K J Item : Type} [Fintype K] [Fintype J] (W : Board J Item)
    (leg : Item → K) (pos : Option K → Point d) (ho : pos none = 0)
    (x : Item → Plane d) (b : Item → ℝ)
    (hx : ∀ i ∈ W, pos (some (leg i.2)) = P.place (x i.2))
    (hb : ∀ i ∈ W, b i.2 < a) (z : ℝ) :
    (Model.game W leg b T a).ScalarCap p pos z ↔
      (∫ y, H.Rank.bulk W Prod.fst (fun i => dot (x i.2) y + b i.2) a ∂nu T) ≤ z

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum.Press
