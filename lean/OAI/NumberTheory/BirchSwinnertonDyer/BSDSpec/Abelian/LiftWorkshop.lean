module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.LiftChart
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.BiHeight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.Components
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.Good

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian


namespace LiftChart

variable {A : Points ℚ}

/-- The real log norm on frames: additive in both laws, usual scaling,
continuous for the ordinary topology. Continuity on affine probes as for
`LocalLog` in Arithmetic. -/
structure RealLog (M : BiLine A A) (l : M.E (algebraMap ℚ ℝ) → ℝ) : Prop where
  scale (a : ℝˣ) (x) :
    l (a • x) = Real.log ‖(a : ℝ)‖ + l x
  horizontal {x y} (h : (M.pt x).2 = (M.pt y).2) :
    l ((M.h _).add x y) = l x + l y
  vertical {x y} (h : (M.pt x).1 = (M.pt y).1) :
    l ((M.v _).add x y) = l x + l y
  continuous {S T : Type} [CommRing S] [TopologicalSpace T]
      {f : ℚ →+* S} (x : M.E f) (i : T → S →+* ℝ)
      (h : ∀ t, (i t).comp f = algebraMap ℚ ℝ)
      (hc : ∀ a, Continuous (fun t => i t a)) :
    Continuous (fun t => l (M.map (i t) (h t) x))

end LiftChart

open LiftChart CategoryTheory

/-- Workshop for the reduction test on bounded lifts.

* The real log norm is well-defined.
* Charts covering P exist, provided P is symmetric and m annihilates
  the geometric component groups. We can use Néron models, and
  at good primes the chart supports the test.
* For any chart covering P, the real log norm realizes the height matrix
  scaled by -m (height convention: negative sum of log norms).
-/
def LiftWorkshop : Prop :=
  ∀ (A : Points ℚ), A.IsAV →
    (∀ M : BiLine A A, ∃! l, RealLog M l) ∧
    ∀ (P : BiLine A A) (r : ℕ) (y : Fin r → A.rational) (m : ℤ),
      (P.Symmetric (𝟙 A) → A.KillsComponents m →
        ∃ C : LiftChart A r, C.Covers P y m ∧ C.Neron ∧
          ∀ q, (A.over ℚ_[q.val]).Extends (baseRing q) → C.Good q) ∧
      ∀ C : LiftChart A r, C.Covers P y m →
        ∀ l, RealLog C.M l → ∀ i j,
          l (C.M.map (algebraMap ℚ ℝ) rfl (C.marks.h i j)) =
            -(m : ℝ) * P.height (y i) (y j)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian
