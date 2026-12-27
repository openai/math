module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CellCore

/-!
# Bead addresses

The fixed unary geometry as a cell address.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead

open SharedCat

def Spec.cut {ι : Type} (s : Spec) (i : ι) (τ : ℕ := 1) : Cut (TT ι) :=
  ⟨LegTwist.oneLeg i (τ • s.leg),
    map_nonneg _ (nsmul_nonneg s.leg_pos.le _)⟩

variable {C : Context} (B : Bead C)

/-- Cut on the physical/test **name** line (i.e. live coordinates). -/
abbrev cut (τ : ℕ := 1) := B.toSpec.cut (B.x : ℝ) τ

/-- Address for the bead word. -/
@[instance_reducible]
def cell (w : Wrd Unit) (τ : ℕ := 1) (L : Leg := 0) : TCell where
  w := w.reaxis (fun _ => (B.x : ℝ))
  ps := {B.cut τ}
  d := LegTwist.base C.R.ref + LegTwist.oneLeg (B.x : ℝ) L

@[simp] lemma cell_w (w τ L) :
    (B.cell w τ L).w = w.reaxis (fun _ => (B.x : ℝ)) := rfl

@[simp] lemma cell_ps (w τ L) :
    (B.cell w τ L).ps = {B.cut τ} := rfl

@[simp] lemma cell_d (w τ L) :
    (B.cell w τ L).d = LegTwist.base C.R.ref + LegTwist.oneLeg (B.x : ℝ) L := rfl

lemma cell_d_zero (w τ) : (B.cell w τ).d = LegTwist.base C.R.ref := by simp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead
