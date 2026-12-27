module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Zephyr.Zephyr
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Zephyr.Shelves
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Zephyr.Counterpart
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Zephyr.Uplink
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Zephyr.Comparison
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Zephyr.Wind

/-!
# Change of entropy site
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Zephyr

public theorem changeSite : BSDSpec.Zephyr.Change :=
  ⟨probeSites, reels, counterpart, saturate, precision, comparison, wind⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Zephyr
