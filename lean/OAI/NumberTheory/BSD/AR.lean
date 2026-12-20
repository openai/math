module

public import OAI.NumberTheory.ShaFiniteness.Flags.Calculus
public import OAI.NumberTheory.HeckeWeil.AR.Present
public import OAI.NumberTheory.HeckeWeil.AR.ExtendedAPI
import OAI.NumberTheory.HeckeWeil.AR.Recognition
import OAI.NumberTheory.HeckeWeil.AR.ExtendedProof

public section
open OAI.NumberTheory.HeckeWeil.AR
namespace OAI.NumberTheory.BSD

instance : RecognitionAPI := recognitionAPI
instance : ExtendedAPI := extendedAPI

end OAI.NumberTheory.BSD
