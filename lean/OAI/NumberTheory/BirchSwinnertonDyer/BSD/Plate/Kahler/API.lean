module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Package
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Impl

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Kahler

public theorem nonempty_package
    {X : Type} [TopologicalSpace X] [CompactSpace X]
    {C : Scene X} (g : Kahler C) :
    Nonempty g.Package := by
  exact g.nonempty_package_impl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Kahler
