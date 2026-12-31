module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS.JSTheorem.Theorem
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS.CapacityGoal
import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS.Scene.BackdropStage
import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS.Scene.Explain

/-!
# JS+JO theorem from capacity
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS

open Studio

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [MeasurableSpace K] [BorelSpace K]

private lemma killed (S : Stage K) (p : ℕ) (M : Coef) (kill : ∀ a : M, p • a = 0)
    (k d) :
    (p : Module.End S.E.R (((S.F M).slot k d).cycles 0)) = 0 := by
  have h : p • AddMonoidHom.id M = 0 := by ext a; exact kill a
  have zero : (p : DC.End ((S.F M).slot k d)) = 0 := by
    rw [← nsmul_one]
    change p • DC.id _ = _
    rw [← S.spools.slot_id M k d,← S.spools.slot_nsmul,h,S.spools.slot_zero]
  simpa only [map_zero,map_natCast] using congrArg (DC.End.cyclesRing _ 0) zero

theorem ofCapacity (cap : CapacityGoal) : JSTheorem := by
  intro K _ _ _ _ _ _ _ _ S rd G C L p _ M kill v x y ne l h b
  by_cases shape : l ≤ h ∧ 0 ≤ b
  swap
  · exact ⟨1,one_pos,fun _ he => (shape ⟨he.lo_hi, he.thick⟩).elim⟩
  let s : Scene p (S.F M) := {
    x := x
    y := y
    ne := ne
    l := l
    h := h
    b := b
    lh := shape.1
    thick := shape.2
    wrap := S.bed.Wrap {x, y}
    clock := L.clock p M (primary_of_kill kill)
    clear := C.clear x M
    vibrato := v
    modp := killed S p M kill
  }
  have back : s.Backdrop := Scene.backdrop (rd.loom M) (rd.polished M) (rd.boost M) rfl
  let m : Music s := {
    G := G
    A := fun i => C.act i M
    clear := fun i => C.clear i M
    taylor := fun i => L.taylor i M
    jump := fun i => L.jump p i M kill
    bright := fun i j => L.bright i j (primary_of_kill kill)
    comm := fun h => C.comm h M
  }
  obtain ⟨c,pos,bound⟩ := cap s back m
  refine ⟨c,pos,?_⟩
  intro e he t ht d hd sx sy
  exact Scene.verdict back.toRuns pos bound he ht hd sx sy

end OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS
