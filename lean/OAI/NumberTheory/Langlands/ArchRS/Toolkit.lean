module

public import OAI.NumberTheory.Langlands.ArchRS.Tools
import OAI.NumberTheory.Langlands.Arch.VecFourier
import OAI.NumberTheory.Langlands.ArchRS.ToolLemmas
import OAI.RepresentationTheory.Langlands.CoreClosure
import OAI.NumberTheory.Langlands.Arch.GrowthClosure
import OAI.NumberTheory.Langlands.LocalTateClosure

/-! # Inputs to Godement–Jacquet -/

namespace OAI.NumberTheory.Langlands.ArchRS

open RepresentationTheory.Langlands

open Arch

attribute [local instance] localTate vecFourier hasArchInd

public theorem toolkit : Toolkit where
  archInd := hasArchInd
  growth := moderateGrowth
  fourier := vecFourier
  tate _ := inferInstance
  kTools _ := kTools
  gauss _ := gaussTools
  triAux _ := triAuxTool
  iwa _ _ := iwasawaTool
  wc := weakCompactTool

end OAI.NumberTheory.Langlands.ArchRS
