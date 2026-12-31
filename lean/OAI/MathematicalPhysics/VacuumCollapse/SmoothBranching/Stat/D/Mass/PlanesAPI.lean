module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.LaunchAPI

/-!
# Short plane approximation rules

Presence of the coherent mass correction and estimates on a cylinder
launch imply both short plane approximation rules. The paired rule is
also useful to read out moments (even without regard to cubic estimates).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Mass

set_option autoImplicit false

public section

open Ultra Render

local notation "N" => Freq.N

class PlanesAPI [Wave.Data] : Prop where
  rule [Freq] [Later] {c : Hy Chart} {d : Hy Core} {op : Hy Divider} {P : Hy ℕ}
      {δ : ℝ} {bs : Family (Backstage NoiseSlot)} {u : Hy Seed} :
    Ev (4*c.span < (P:ℤ)) →
    Day c d → Divider.Good op →
    Scene c d (budget c d (op.face d)) P δ bs →
    Troupe.Small δ u → Boost δ u.1 →
      PlaneRule ((bs.toTroupe N c).wave u) ((bs.toTroupe N c).mass u)
        (force d (sun c d) (op.face d)) (benchmark d (sun c d))

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Mass
