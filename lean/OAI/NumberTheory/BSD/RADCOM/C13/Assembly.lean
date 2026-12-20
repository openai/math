module
public import OAI.NumberTheory.BSD.RADCOM.C13.Stage
public import OAI.NumberTheory.BSD.RADCOM.C13.Translate
public import OAI.NumberTheory.BSD.RADCOM.C13.BuildMix.Seed
import OAI.NumberTheory.BSD.RADCOM.C13.BuildMix.Reference

namespace OAI.NumberTheory.BSD.RADCOM.C13
open Mix

public theorem stage
    [SeedService] [Construction] [Coh.HorizontalAPI] [EnergyService] [TransferAPI]
    [Translate] : Stage where
  exists_mix i _ Q R K _ S _ h p cal al := by
    obtain ⟨M,hc,he,ht,copies,hq,ha⟩ := exists_from_spectrum h.sat S cal al
    exact ⟨M,hc,he,ht,copies,Translate.translates i Q R K M h p hq ha⟩

end OAI.NumberTheory.BSD.RADCOM.C13
