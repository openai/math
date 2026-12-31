module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Room
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.DepotKeys

/-!
# Resize and credential

The adjustability credential belongs to shift, not to a particular
slot. Use to compare scenes at all four layouts.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium

open LatticeModifications Supply PIT Emission _root_.CategoryTheory DG Filter Galley
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
variable {a o : Room K r} {e : Link a o} {s : ℕ → ℕ} {F : Face}

abbrev Room.Good (a : Room K r) (s : ℕ → ℕ) (F : Face) :=
  a.raw.Grown a.U a.btn s F a.recd

namespace Link

abbrev Air (e : Link a o) (s : ℕ → ℕ) (F : Face) :=
  e.k.Air a.btn o.btn s F a.recd o.recd 1

abbrev Adjustable (e : Link a o) :=
  e.k.Adjusts a.street o.street

theorem Adjustable.connects {L} (h : e.Adjustable) (v : Allowed r L) :
    e.k.Connects (a.plan L) (o.plan L) :=
  let ⟨_l, hl, u⟩ := v.seedLane
  Shift.Adjusts.connects h hl (fun _ => u) (fun _ => u)
    (fun _ _ => Set.Subset.rfl) (fun _ _ => Set.Subset.rfl)

theorem Air.left (h : e.Air s F) : a.Good s F := h.src
theorem Air.right (h : e.Air s F) : o.Good s F := h.tgt

end Link
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium
