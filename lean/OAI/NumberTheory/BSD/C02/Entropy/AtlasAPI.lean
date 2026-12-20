module
public import OAI.NumberTheory.BSD.C02.Assembly.Approximation
public import OAI.NumberTheory.BSD.C02.Entropy.Atlas
public import OAI.NumberTheory.BSD.C02.Entropy.Accompanies

public section
namespace OAI.NumberTheory.BSD.C02

class AtlasAPI : Prop where
  atlas {C D s K} (T : Simultaneous C D s K) :
    ∃ P : Atlas C s K, Accompanies T.S P.toFullPages

namespace Simultaneous
export AtlasAPI (atlas)
end Simultaneous

end OAI.NumberTheory.BSD.C02
