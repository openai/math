module

public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.Journey
public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.KeelLine
public import OAI.NumberTheory.Langlands.BlochKato.Descent.Cup

/-!
# The zero-cost cup
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace World.Booth

open scoped Pointwise
open Descent Section Fam

open ArithmeticIntersections Packet Mark Section

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} {W : World C k B E r s} [HaveMarker]
  {T : Surface (C.G k)}

local notation "G" => C.G k
local notation "A" => W.stage.slots
local notation "J" => Chart G Early

variable (b : W.Booth T) [b.F.Sound] [BasicAPI] [AxisAPI]
variable (i : Bool) (p : T.Bad) {d : ℝ} (n : 0 ≤ d)

abbrev brine : b.Keel i := Keel.line b i ((T.solid p.val).nonneg n)

def salt : Cup b.F i p where
  model := (b.brine i p n).model
  cube := by
    use d / logPrime p.val
    unfold Cube
    rw [far_solid, div_mul_cancel₀ _ (logPrime_pos p.val).ne']
    exact (b.brine i p n).path.glass

@[simp]
theorem salt_weight : (b.salt i p n).weight = d := by
  simp [Cup.weight,salt,brine,Keel.line,b.F.ax.charges_line,T.mass_solid]

@[simp]
theorem salt_note [OrdinaryAPI] [Scope.RoomAPI] : (b.salt i p n).note = 0 := by
  have e : (b.salt i p n).raised = b.F.free := by
    simp [Cup.raised,Cup.piece,Cup.debt,far_solid,
      div_mul_cancel₀ _ (logPrime_pos p.val).ne']
    change twist _ (b.F.line (-_)) = b.F.line 0
    rw [b.F.basic.twist_line, add_neg_cancel]
  rw [Cup.note,e]
  exact congrFun (cash_free (F := b.F)) (i,p)

def emptyTray : Trayful b.F i := fun p => b.salt i p (le_refl 0)

@[simp] theorem emptyTray_model : (b.emptyTray i p).model = b.F.free := by
  simp [emptyTray, salt, brine, Keel.line]

@[simp] theorem emptyTray_weight [Fintype T.Bad] : (b.emptyTray i).weight = 0 := by
  simp [Trayful.weight, emptyTray]

@[simp] theorem emptyTray_notes [OrdinaryAPI] [Scope.RoomAPI] :
    (b.emptyTray i).notes = 0 := funext fun _ => salt_note ..

end World.Booth
end OAI.NumberTheory.Langlands.BlochKato
