module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Root
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.SectorCondition

/-!
# Raw equation size
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open MvPolynomial Set OAI.NumberTheory.Transcendence

namespace Root
variable {ι : Type} {r : Root ι} {d h : ℝ}

theorem snoc_inj {i : ι} (hi : i ∉ range r.idx) :
    Function.Injective (fun j => Option.elim j i r.idx) := by
  rintro (_|j) (_|j') e
  · rfl
  · exact (hi ⟨j',e.symm⟩).elim
  · exact (hi ⟨j,e⟩).elim
  · exact congrArg some (r.inj e)

theorem Size.raw (hs : r.Size d h) (i : ι) :
    Arith.IntMvSize d h (r.raw i) := by
  by_cases hi : i ∈ range r.idx
  · have hd := (Nat.cast_nonneg _).trans (hs i).1
    obtain ⟨j,rfl⟩ := hi
    rw [raw_idx]
    exact ⟨by simpa only [totalDegree_zero,Nat.cast_zero], fun _ => by
      change ‖(0 : ℤ)‖ ≤ _; rw [norm_zero]; exact (Real.exp_pos _).le⟩
  · exact intSize_rename (hs i) (snoc_inj hi)

end Root
end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
