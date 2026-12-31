module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBasic

/-!
# Finite coordinate jet tapes
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

@[ext] structure TapeIdx (ι : Type) (n : ℕ) where
  val : List ι
  property : val.length ≤ n
  deriving DecidableEq

variable {ι : Type} {n : ℕ}

instance : CoeOut (TapeIdx ι n) (List ι) := ⟨TapeIdx.val⟩

instance [Fintype ι] : Finite (TapeIdx ι n) := by
  let read : (Σ k : Fin (n+1), Fin k.val → ι) → TapeIdx ι n :=
    fun ⟨k, f⟩ => ⟨List.ofFn f, (List.length_ofFn ▸ Nat.lt_succ_iff.mp k.isLt)⟩
  apply Finite.of_surjective read
  rintro ⟨w, h⟩
  refine ⟨⟨⟨w.length, Nat.lt_succ_iff.mpr h⟩, w.get⟩, ?_⟩
  apply TapeIdx.ext
  exact List.ofFn_get _

instance [Fintype ι] : Fintype (TapeIdx ι n) := Fintype.ofFinite _

abbrev Tape (ι F : Type) (n : ℕ) := TapeIdx ι n → F

def tape (n : ℕ) {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Axes E ι] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (x : E) : Tape ι F n :=
  fun w => pds w.val f x

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
