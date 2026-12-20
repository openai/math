module

public import OAI.NumberTheory.BSD.RADCOM.C10.Actual.Rounded
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Calib
public import OAI.NumberTheory.BSD.RADCOM.C09.Matrix.MatrixLaw

public section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Calib

open Sheet

class Service : Prop where
  finish [UPTheory] {W : Coh} [W.Core] {G : QGroup} {a : ℕ}
      (r : Room W G a) [r.QueryLaw] [r.Rounded] [r.sky.MatrixLaw] :
    r.Secants ∧ r.limit.Calib

end OAI.NumberTheory.BSD.RADCOM.C10.Calib
