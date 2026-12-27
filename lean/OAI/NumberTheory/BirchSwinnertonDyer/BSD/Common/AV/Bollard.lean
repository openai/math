module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Harbor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Slack

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV
open GS

public theorem slack_index {K : Type} [Field K] [NumberField K] [Places K]
    (Y : AV K) {P : Biext Y.toGS Y.toGS} (hp : P.IsDuality) (v : Place K)
    (n : ℕ) [NeZero n] (hs : ∀ x : Y.Sha, n • x = 0 → x = 0) :
    (Y.selSlice (.lev n)).relIndex (Y.slack v n) = (Y.harbor v n).index := by
  exact hp.slack_index_harbor v hs

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV
