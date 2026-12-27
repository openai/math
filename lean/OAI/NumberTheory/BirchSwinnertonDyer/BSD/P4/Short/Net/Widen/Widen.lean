module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Splice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Net.BridgeCore
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Net.Iron

/-!
# Support widening
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Net
open P2 Log

variable {α I : Type} [Fintype I] [LinearOrder I] {b : Budget α} {N : Net b}
    {R : Realization} [R.World]
    {M : ModelPlan} {n : ℕ∞} {C : Catalog R M n}
    {A B : Walls α I} {w : N.Fabric I}

theorem Widen.exists_self (d : Retreat A B)
    (hw : Ready C A w) (hu : Ready C B w) :
    Nonempty (Widen d hw hu Set.Subset.rfl) := by
  have hx : Ready C B (w.reaxis (.refl I)) :=
    ⟨⟨hw.tuned.ok.reaxis hu.tuned.ok.allows (fun _ => id)⟩⟩
  obtain ⟨k⟩ := Widen.exists_reaxis d hw hx
  exact ⟨k.change w.ironRefl hu⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Net
