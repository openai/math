module

public import OAI.Geometry.Langlands.EF.Shrink.Frame
import OAI.Geometry.Langlands.EF.Shrink.NetLemmas

/-!
# EF Shrink: placed nets

Identify the active part of a rack with an unpadded network, for tensor evaluation.
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Shrink

open Page

variable {s : Scale} {u p d : ℕ} {f : Fibration s u} {P V : Type}

/-- Identify an embedded set with the active cells. -/
structure Fills (live : Node s → Bool) (loc : V → Cell s) : Prop where
  inj : Function.Injective loc
  live_iff (v) : live v.1 = true ↔ v ∈ Set.range loc

theorem Fills.live {l : Node s → Bool} {i : V → Cell s} (h : Fills l i) (v) :
    l (i v).1 = true :=
  (h.live_iff _).mpr ⟨v, rfl⟩

/-- Also identify active pull slots. -/
structure Placed (r : Rack f p d P) (loc : V → Cell s) (pull : V × Fin d → V × Fin d) :
    Prop extends Fills r.live loc where
  src (v i) :
    r.links.src (loc v, i) = (loc (pull (v, i)).1, (pull (v, i)).2)

def Fills.activeEquiv {r : Rack f p d P} {loc : V → Cell s}
    (h : Fills r.live loc) : V ≃ r.Active :=
  Equiv.ofBijective (fun v => ⟨loc v, h.live _⟩) <| by
    constructor
    · intro v v' e
      exact h.inj (congrArg Subtype.val e)
    · intro w
      obtain ⟨v, hv⟩ := (h.live_iff w.val).mp w.property
      exact ⟨v, Subtype.ext hv⟩

theorem Placed.tensor [Fintype V]
    {S : Schema s d u} {r : S.Floor p} {loc : V → Cell s}
    {pull : V × Fin d → V × Fin d} (h : Placed r loc pull)
    (x : Cell s → S.X) (z : Fin p → Packet s) :
    S.tensor r x z =
      contract pull (fun a => S.width (x (loc a.1)) a.2)
        (fun v => S.table (x (loc v)) (r.pins.read z (loc v))) := by
  unfold Schema.tensor terminalTensor
  apply contract_padding loc h.inj h.src
  · intro v i
    exact ite_eq_left (h.live v)
  · intro v
    simp only [Schema.tableAt, h.live, ↓reduceIte]
  · intro v hv i
    exact ite_eq_right (mt (h.live_iff v).mp hv)
  · intro v hv a b
    simp only [Schema.tableAt, ite_eq_right (mt (h.live_iff v).mp hv)]

end OAI.Geometry.Langlands.EF.Shrink
