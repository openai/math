module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.EpochAura
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Recovery
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Cross

/-! # Point arrow calculus implementation -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch

theorem glint (e : Epoch) {s : Finset ℝ} (hs : e.Zone s) : (e.phase hs).Glint := by
  exact solar_glint e hs

theorem recovery (e : Epoch) {s : Finset ℝ} (hs : e.Zone s) : Recovery e hs := by
  exact stellar_recovery e hs

namespace Make

def pilot (e : Epoch) {s : Finset ℝ} (hs : e.Zone s) : Pilot e hs :=
  (e.phase hs).pilot (e.glint hs) (e.recovery hs)

/-- Kernel seal, see `OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.AccessMark`. -/
noncomputable opaque atlasSeal (e : Epoch) {s : Finset ℝ} (hs : e.Zone s) :
    {x : Atlas e hs // x = (Make.pilot e hs).atlas} :=
  ⟨_, rfl⟩

theorem pilot_same (e : Epoch) {s : Finset ℝ} (hs : e.Zone s)
    (k : Docking) {q r : ℝ} {A B : Short s}
    (le : A ≤ B) (root : A.val.root = B.val.root) (cut : q ≤ r) :
    (pilot e hs).go k le (P3.Stars.Aster.canSwitch_same root cut) =
      (e.good_const Bgt.spark k q A).mono
        (e.good_const Bgt.spark k r B) hs (fun _ => le) (fun _ => root) (fun _ => cut) :=
  (e.glint hs).go_same k le root cut

end Make
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch
