module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Aurora
import OAI.NumberTheory.Langlands.LatticeModifications.LensLimits

/-! # Specialize a row-family to the diagonal -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel

open _root_.CategoryTheory

open Filter LatticeModifications Emission

variable {K : Ac.{0}} [Tensor K] {G : Type} [AddCommGroup G] [Serre.Available.{0}]
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {x : I → Rod K G} {y : J → Rod K G}
  {b : U.Branch V} (s : Scope x b y)

theorem swing (X Y : I → K)
    (f : ∀ i, (x i).wire (X i) (Y i))
    (g : ∀ i j, (y j).wire (X i) (Y i))
    (h : ∀ᶠ i in U.f, ∀ p, (s.foot i p).WireRel (X i) (Y i) (f i) (g i)) :
    s.WireRel X Y f (fun j => g (b.base j) j) := by
  filter_upwards [h] with i hi p
  refine Lens.Rel.congr (hi p) ?_
  refine (b.back i).mono ?_
  rintro j rfl
  rw [UFrame.Branch.slice_base]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel
