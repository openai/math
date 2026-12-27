module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Print
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PromenadeDress

/-!
# Arithmetic promenade theorem

Application of the Dawn maneuver to the physical arithmetic model.
Direct calibration (P4); calibrated at squares with readings (P6).
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.P4.Dawn

namespace BSD.P4.Snake.Perf.Orchestra

universe k

variable {C : Context} {T : Theme} {I J : Type} {v : I → ℝ} {u : J → ℝ}
    {X : Perf C T v u} {M : X.Orchestra}

/-- Chain-level factorization, on given lyrics with a direct `Print`. -/
theorem Print.finale {x : Lyrics T M.key 0} (g : M.Print x) : x.Finale := by
  exact g.perform

/-- Chain-level factorization, passing the action tests,
on given lyrics with a `Flash` and sufficient padding reserve. -/
theorem Flash.encore {x : Lyrics T M.key 1} (g : M.Flash x)
    (paid : Shade.Reserve T X.song.bonus) : Flash.Encore.{k} g := by
  exact g.perform paid

end BSD.P4.Snake.Perf.Orchestra

end OAI.NumberTheory.BirchSwinnertonDyer
