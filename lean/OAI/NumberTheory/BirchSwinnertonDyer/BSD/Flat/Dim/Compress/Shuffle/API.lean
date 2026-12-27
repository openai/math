module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Providers
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Approx
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Shuffle.Impl.Impl


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Shuffle

theorem shrink : HasShrink (fun m => ∀ d, Allowed d → m.GoodFor d) := by
  exact Impl.shrink

theorem ports {k : ℕ} (step : Step k) :
    HasPorts (fun m => ∀ d, Allowed d → m.GoodFor d) := by
  exact Impl.ports step

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Shuffle
