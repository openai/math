module
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.Defs
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.NeutralTensor
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.LinearDefs
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Here
public import OAI.NumberTheory.BSD.RADCOM.Hub.Sat.Defs
public import OAI.NumberTheory.BSD.RADCOM.KB
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Tensor
public import OAI.NumberTheory.BSD.RADCOM.Cat.FreeUl

/-!
# Splitting in rank ultralimits of the monster neutral category
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Split
open Sheet

class Spine [UPTheory] : Prop where
  splitting (W : Coh) [W.Here] [W.Linear KB] [W.Dense] [W.Trimmed] [W.Scaled] [W.Monster]
    {ι : Type*} [Small.{1} ι] (U : Ultrafilter ι) [FreeUl U] :
    RepSplitting (UP U (fun _ => W.N))

end OAI.NumberTheory.BSD.RADCOM.Split
