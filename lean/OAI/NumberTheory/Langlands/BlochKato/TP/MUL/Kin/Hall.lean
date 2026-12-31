module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Short
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.FleetlineAPI.Fleetline
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Tower
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Panel
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.ChartFar
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Melt
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Stamp

/-!
Frame geometry inputs to Kinematics.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.MUL

namespace Kin

open Studio Pixel Studio.Fabric Filter

variable {I : ℕ → Type} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {Λ : Type} [Ring Λ] {F : Fabric Λ (HD I K)}

variable (I K) in
structure Floatpost where
  buoy : Buoy I K
  floats : buoy.Floats
  flat : buoy.Flat

def Floatpost.pole (a : Floatpost I K) : HP I K := a.buoy.pole

instance : Preorder (Floatpost I K) := Preorder.lift Floatpost.pole

abbrev Ink (I : ℕ → Type) := {a : HB I // 0 ≤ a}

variable (K) in
def ink (q : Bells I) (a : Ink I) : HP I K := HP.tagPrime q a.1

structure Hall (F : Fabric Λ (HD I K)) : Prop extends F.HWeft where
  covered : F.Covered
  fleetline : FleetlineAPI K
  faithful : F.ChartFaithful (hRoad I K) Floatpost.pole atTop
  tower : TowerAPI K
  erase {q : Bells I} : Portable q → F.CanErase (ink K q)

end Kin
end OAI.NumberTheory.Langlands.BlochKato.TP.MUL
