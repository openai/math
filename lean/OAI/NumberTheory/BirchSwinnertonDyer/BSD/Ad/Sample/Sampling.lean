module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sample.Experiment
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sample.Assemble


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sample

universe u v

/-- Coordinate thermal data and evaluation across packets to preserve
distances of low-height experiments. See `CanSample`. -/
theorem canSample : CanSample.{u,v} := by
  exact assemble

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sample
