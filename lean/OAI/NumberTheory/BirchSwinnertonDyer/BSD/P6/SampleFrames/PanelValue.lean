module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleFrames.Panel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.J
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Shift

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleFrames

open _root_.CategoryTheory CategoryTheory P4 Common SampleSeed Lambda

variable [HighOn] {C : Context} (P : Pool C)

/-- Same key on each pool: change pools by the horizontal shift isomorphism. -/
theorem panel_eq (Q : Pool C) (Y : SampleSeed) (n : ℕ) :
    (panel P Y n).frame.key = (panel Q Y n).frame.key :=
  Frame.key_col (panel P Y n).frame (panel Q Y n).frame (P.shiftD Q (Y.primary n)) (.refl _)
    (fun i => P.cCol_shiftD Q (Y.primary n) ((Y.bc n).col i) (Y.bc_real n i))
    (fun p i => P.jetD_shiftD Q (Y.primary n) p (Y.bp n p i))

theorem panel_tate :
    (panel P tate 0).frame.key = P.stamp (GS.Gm ℚ) := by
  rw [← P.lieFrame_key _ frames.tateBase.gen]
  exact Frame.key_col _ _ (asIso (toLie P).rational) (.refl Unit)
    (fun _ => toLie_arch P) (fun p _ => toLie_fin P p)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleFrames
