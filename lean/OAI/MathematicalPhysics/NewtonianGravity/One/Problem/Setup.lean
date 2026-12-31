module

public import OAI.MathematicalPhysics.NewtonianGravity.One.World
public import OAI.MathematicalPhysics.NewtonianGravity.Three.TCore

/-!
# Encounter installations

We use one programmable installation per station, with labels given by the train (`dock`).
The virtual box has unit side lengths.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Problem
open Three

variable (P : Problem) (i : Option P.D.Ext)

def setup : Setup P.D where
  idx := P.t.dock i
  w := Dim.Weights.ofMass (P.t.dock i) P.m
  pos := Dim.Weights.pos_ofMass (P.t.dock i) P.m P.m_pos
  ordered := by
    intro a b hab
    rw [Dim.Weights.mu_ofMass _ _ P.m_pos, Dim.Weights.mu_ofMass _ _ P.m_pos]
    exact div_le_div_of_nonneg_right (P.ordered i hab)
      (Finset.sum_nonneg (s := Finset.univ) fun j _ => (P.m_pos ((P.t.dock i).body j)).le)
  sidePow := 0

lemma setup_m : (P.setup i).m = P.m :=
  Dim.Weights.mass_ofMass _ _ P.m_pos P.m_total

lemma setup_M : (P.setup i).w.M = (P.t.dock i).M P.m :=
  Dim.Weights.M_ofMass _ _ P.m_pos P.m_total

lemma setup_mu : (P.setup i).w.mu = (P.t.dock i).unitMass P.m := by
  calc
    _ = _ := ((P.setup i).pos.unitMass_mass (P.setup i).idx).symm
    _ = _ := congrArg (P.t.dock i).unitMass (P.setup_m i)

end OAI.MathematicalPhysics.NewtonianGravity.One.Problem
