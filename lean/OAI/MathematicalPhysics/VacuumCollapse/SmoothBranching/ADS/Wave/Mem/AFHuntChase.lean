module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Fit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveEchoGeneric
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIOrder

/-!
# Pure-word exclusion

Reflecting proof, ADS hcell (invariance before the mixed harmonic gap).
Work at the coarse tube widths and leave one slot open. Chase the
rotated centers in twistor space, using complementary graphs (there
can be at most two flags here); also use row energy separation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false

public section

/-- Selection rule for three pure words (one flag per word).
Only the same-flag terms or the direct pairing can contribute.
In particular interaction does not generate positive mixed rows,
and at the primary a carrier-only interaction cannot generate positive higher harmonics. -/
class ChaseTheory [Request] [Design] [Block] [Loom] : Prop where
  chase {C : Canopy} {primary : Bool} (hc : C.Valid primary 1.1)
      {u v w : Word} (hu : C.Positive u) (hv : C.Positive v) (hw : C.Positive w)
      (hout : C.Positive (u+v-w))
      (pu : ∀ i j, u i ≠ 0 → u j ≠ 0 → C.flag i = C.flag j)
      (pv : ∀ i j, v i ≠ 0 → v j ≠ 0 → C.flag i = C.flag j)
      (pw : ∀ i j, w i ≠ 0 → w j ≠ 0 → C.flag i = C.flag j)
      {e} (he : e ≤ primary) {x y z}
      (hx : C.Tube e 1.1 u x) (hy : C.Tube e 1.1 v y) (hz : C.Tube e 1.1 w z)
      {L} (hne : Pack.afOrder L x y z ≠ 0) :
    v = w ∨ ∀ i j k, u i ≠ 0 → v j ≠ 0 → w k ≠ 0 →
      C.flag i = C.flag j ∧ C.flag j = C.flag k

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
