module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Protocol
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sound.Post

/-!
# The native kernel exists

See Protocol for API. The full raw construction (blocking analytic and
lattice dependencies out of the public API) plugs in here.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

theorem kernel_nonempty : Nonempty Kernel := by
  exact Sound.opus_complete

/-- Our mezzanine interpolation kernel. -/
def mezz : Kernel := Classical.choice kernel_nonempty

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
