module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.UpDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.UpCapacity

/-! Basic ultraproduct API, with width law. -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.Privacy

variable {P : Probe} {B : P.Stone}

theorem info_up (S q : B.Privacy) (A : Type*) [Finite A] :
    S.up.info q.up A = S.info q A := by
  exact info_up_impl S q A

theorem Width.up {S q : B.Privacy} {s : ℝ} (hs : S.Width q s) :
    S.up.Width q.up s :=
  ⟨hs.nonneg, (info_up ..).trans hs.bool⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.Privacy
