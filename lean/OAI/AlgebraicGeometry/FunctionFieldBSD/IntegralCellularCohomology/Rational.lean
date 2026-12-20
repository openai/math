module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.LFunctions.Special
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.Top
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.CellTrace
public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusPolynomials.Spec
import OAI.AlgebraicGeometry.FunctionFieldBSD.IntegralCellularCohomology.Moment
import OAI.AlgebraicGeometry.FunctionFieldBSD.LFunctions.Descend

/-!
# Rationality on G_m

Descend the cellular ratio by its ghost coordinates.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.IntegralCell

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open Elle La Sel

variable {p : ℕ} [Fact p.Prime]
variable [TameTheory] [CellTheory] [FFPoly.Available]

lemma rational (A : AGp (Sp (G p))) (hA : A.AbVar) : ∃ L, IsL p A L := by
  obtain ⟨ℓ, gt, prime⟩ := Nat.exists_infinite_primes (p+1)
  have ne : ℓ ≠ p := Nat.ne_of_gt gt
  have : Fact ℓ.Prime := ⟨prime⟩
  have h := ready ne hA
  obtain ⟨C⟩ := CellTheory.cells ne
  obtain ⟨c₁⟩ := coordinates h.lattice C.good1
  obtain ⟨c₂⟩ := coordinates h.lattice C.good2
  have eq := moment ne hA.toGood C c₁ c₂
  let i := Rat.castHom ℚ_[ℓ]
  obtain ⟨L, hL⟩ := (ratio c₁.F c₂.F).descend i (fun r hr => ⟨_, (eq r hr).symm⟩)
  refine ⟨L, fun r hr => i.injective ?_⟩
  rw [← PolyFrac.ghost_map, hL.ghost_eq, eq r hr]
  rfl

instance : GmRational where
  rational _ _ f := rational f.A f.dual.left

end OAI.AlgebraicGeometry.FunctionFieldBSD.IntegralCell
