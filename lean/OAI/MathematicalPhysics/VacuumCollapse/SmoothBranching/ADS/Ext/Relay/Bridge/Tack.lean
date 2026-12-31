module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Lantern
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastTake
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Split

/-!
# Setting up the bridge tracks

There are four tracks, one bridge and three mates. Here we tack
these to specific tuned pencils.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra ZoomCalc Silo

def board [Grain] : Board where
  p := Grain.p
  pos := Grain.pos
  small := Grain.tiny.trans (by norm_num)
  y₁ := Wall.y1 Grain.p
  y₂ := Wall.y2 Grain.p
  loc₁ := by rw [show (0.5670 : ℝ) = 0.567 by norm_num]; exact Wall.y1_bounds _
  loc₂ := Wall.y2_bounds Grain.p

def role (i : Track) : Role := if i = 0 then .bridge else .mate

def track (n : ℕ) : Track := ⟨n % 4, Nat.mod_lt _ (by decide)⟩

@[simp] lemma track_val (i : Track) : track i.val = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)

variable [Request] [Design]

set_option exponentiation.threshold 4096 in
def col (i : Track) : Year.Color :=
  ⟨i.val, i.isLt.trans_le (le_trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 2 ≤ 4096))
    ((Slot.base_step _).le.trans (c_start (by decide))))⟩

lemma col_injective : Function.Injective col := fun _ _ e => Fin.ext (congrArg (fun k : Year.Color => k.val) e)

variable [Grain]

abbrev plate := board.plate

def stick (i : Track) : Stick := ⟨plate i, (role i).cell (col i)⟩

variable [Forecast] [Zoom]

structure Plays (i : Track) (a : Take) : Prop where
  role : a.role = Bridge.role i
  col : a.color = Bridge.col i

variable [Tube]

def lamp (i : Track) (b : Brochure) (e : Bool) (v : K) :=
  bulb (stick i) b e v

def run (i : Track) (b : Brochure) (e : Bool) (v : K) :=
  (lamp i b e v).run

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge
