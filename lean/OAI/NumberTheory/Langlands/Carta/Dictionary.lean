module

public import OAI.NumberTheory.Langlands.Carta.Atlas
public import OAI.NumberTheory.Langlands.UCusp.Satake
public import OAI.NumberTheory.Langlands.ArchGLDefs

/-!
# Dictionary with the underlying NP conventions

Such a dictionary follows from P6.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Carta

open Langlands

open Filter _root_.MeasureTheory Topology _root_.NumberField
open scoped Matrix InnerProductSpace

set_option autoImplicit false

variable (F : Type) [Field F] [NumberField F] (n : ℕ)

def atlas : Atlas F n where
  degree v := absDegree v.Comp
  norm := MGL.detNorm
  single v := MGL.single v
  haar := MGL.adelHaar n F
  center := (MGL.ratSplit n F).range
  space := MGL.spaceMeasure n F
  unip l r h := (Blocks.bin l r h).unipotent _
  period l r h := (Blocks.bin l r h).unipotentDHaar F
  K v := MGL.maxK n v.Comp
  axis v := archEmb v.Comp
  model v s := ArchGL.induce v.Comp s.b s.shape

structure Dictionary : Prop where
  charter : (atlas F n).Charter
  cusp (π : Global F n) : (atlas F n).Cusp π ↔ ∃ P : UCusp F n, π.IsIso P.rep
  component (P : UCusp F n) {π : Global F n} : π.IsIso P.rep → ∀ v σ,
    (atlas F n).Component π v σ ↔ σ.IsIso (P.loc v).rep
  satake (P : UCusp F n) {π : Global F n} : π.IsIso P.rep → ∀ v r,
    (atlas F n).SatakeMatch π v r ↔ (P.loc v).Spherical ∧ r = P.satake v
  arch (P : UCusp F n) {π : Global F n} : π.IsIso P.rep → ∀ v s,
    (atlas F n).ArchMatch π v s ↔ (atlas F n).Valid v s ∧ s.labels = (P.loc v).archBlocks

def HaveDictionary : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (n : ℕ) [NeZero n], Dictionary L n

end OAI.NumberTheory.Langlands.Carta
