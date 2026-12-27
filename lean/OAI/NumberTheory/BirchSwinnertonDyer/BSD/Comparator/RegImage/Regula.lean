module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Regula
public import OAI.NumberTheory.BirchSwinnertonDyer.Conversion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSpec.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EllDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Coefficient
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Shift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage.Calibrate

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage

open Common P6.SampleSpec

public theorem regula (E : EC ℚ) :
    BSDSpec.RegImage.Regula atlas E.spec (profile E.cof)
      (fun n => profile (E.cof.shift n)) := by
  exact proof E

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage
