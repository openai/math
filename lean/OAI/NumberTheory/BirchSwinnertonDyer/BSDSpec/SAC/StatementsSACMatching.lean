module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.StatementsSACRiemannRoch


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC

variable {n : ℕ} (w : Weights)

def edge (a b : Fin n) (h : a ≠ b) : Edge n :=
  if e : a < b then ⟨(a,b),e⟩ else ⟨(b,a),(le_of_not_gt e).lt_of_ne (Ne.symm h)⟩

def Incident (e : Edge n) (i : Fin n) :=
  i = e.val.1 ∨ i = e.val.2

def Matching (D : Divisor n) (m : Finset (Edge n)) : Prop :=
  (∀ e ∈ m, (graph w D).Adj e.val.1 e.val.2) ∧
  ∀ e ∈ m, ∀ f ∈ m, ∀ i, Incident e i → Incident f i → e = f

open Classical in
def uncovered (m : Finset (Edge n)) : Finset (Fin n) :=
  Finset.univ.filter fun i => ∀ e ∈ m, ¬ Incident e i

def PerfectMatching (D : Divisor n) (m : Finset (Edge n)) : Prop :=
  Matching w D m ∧ uncovered m = ∅

open Classical in
def matchingSum (D : Divisor n) : ℝ :=
  ∑ m : Finset (Edge n), if Matching w D m then
    (∏ e ∈ m, - w.energy (D.2 e)) * ∏ i ∈ uncovered m, width w D i
  else 0

def Critical (s : Seam) (A B : Pole) : Prop :=
  w.width A + w.μ s = 0 ∧ w.width B + w.ν s = 0

open CategoryTheory Limits MonoidalCategory

variable {C : Type 1} [SmallCategory C] [Abelian C] [Abelian (Ind C)]
variable [(Ind.yoneda (C := C)).PreservesZeroMorphisms]
variable [MonoidalCategory C] [Length C]
variable (R : Cohomology C)

/-- Product formula on a list of edges covering the axes in pairs.
Always read the edge factor using the lower-numbered axis first.
One can take A and B multiples of H (`Weights.width_H`). -/
def ProductFormula {I : Type} [Finite I] (D : Divisor n)
    (e : I → Edge n) : Prop :=
  Concentrated R D (Nat.card I) (∏ᶠ i, w.energy (D.2 (e i))) ∧
  ∀ (A B : I → Pole), (∀ i, Critical w (D.2 (e i)) (A i) (B i)) →
    Nonempty (R.H D (Nat.card I) ≅
      tensorPi (fun i => R.H (pair (A i) (B i) (D.2 (e i))) 1))

structure MatchingFormulas : Prop where
  forest {n : ℕ} (D : Divisor n) (h : (graph w D).IsAcyclic) :
    chi R D = matchingSum w D
  /-- In particular when the graph is a simple cycle. -/
  defect {n : ℕ} (D E : Divisor n) (same : D.2 = E.2)
    (h : ∀ i, ((graph w D).induce {j | j ≠ i}).IsAcyclic) :
    chi R D - matchingSum w D = chi R E - matchingSum w E
  at_zero {n : ℕ} (D : Divisor n) (h : (graph w D).IsAcyclic)
    (zero : ∀ i, width w D i = 0) :
    (¬ (∃ m, PerfectMatching w D m) → ∀ j, IsZero (R.H D j)) ∧
    ∀ m, PerfectMatching w D m →
      m.card * 2 = n ∧ (∀ m', PerfectMatching w D m' → m' = m) ∧
      ProductFormula w R D (fun i : ↥m => i.val)
  triangular {n k : ℕ} (D : Divisor n) (u v : Fin k → Fin n)
    (pairs : Function.Bijective (Sum.elim u v))
    (zero : ∀ i, width w D (u i) = 0)
    (shape : ∀ i a, (graph w D).Adj (u i) a → ∃ j ≥ i, a = v j) :
    ProductFormula w R D (fun i => edge (u i) (v i)
      (show Sum.elim u v (.inl i) ≠ Sum.elim u v (.inr i) from
        pairs.1.ne (by simp)))

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC
