module

public import OAI.NumberTheory.Langlands.Ether
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Atlas.Cargo

/-!
# Altitude test on annual cargo

The Cut comparisons for Icarus (`Tracks` in `Cargo`) are to a system
called the glass, which depends on the reading (point or slot). Here
we also include that glass into the system we use to read arrows
(the category for the probe film), and verify that the two
specializations agree, e.g. in `assay_wash`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Atlas

open scoped Ac
open LatticeModifications Place Display

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {B : Backdrop} [QLinear B.N]
variable {I J : Type} {U : UFrame I} {V : UFrame J}

variable (x : Atlas F B U V) (e : Bool) {c : Cabin} (a : x.Arms c) (j : J)

abbrev vial := RX.vial (x.mark e j) c (a j)
abbrev scent := RX.scent x.valid (x.mark e j) c (a j)
abbrev aroma := (x.scent e a j).film (x.weight j)
abbrev check := (x.scent e a j).test (x.weight j)

abbrev vessel : Porthole (x.check e a j) :=
  RX.vessel x.valid (x.mark e j) c (a j)

abbrev assay : (x.glass e a j).Emb (x.vessel e a j).sys :=
  RX.assay x.valid (x.mark e j) c (a j)

theorem vessel_W : (x.vessel e a j).W = (x.scent e a j).readout.scale :=
  RX.vessel_W _ _ _ _

theorem assay_wash {X} (q : (x.active c j).pred X) :
    x.assay e a j ((x.wash e a j).sp q) =
      (x.vessel e a j).tag ((x.aroma e a j).wash ((x.actor c j).wire X) q) :=
  RX.assay_wash x.valid (x.mark e j) c (a j) (X := X) q

theorem assay_steam (z : (j : J) → (x.band j).Ends c.J)
    {X} (q : ((x.finish e).sys j).pred X) :
    x.assay e (fun j => .ep (z j)) j
        (x.steam e (fun j => .ep (z j)) j q) =
      RX.ghost x.m c (x.weight j) q :=
  RX.assay_steam x.valid (x.mark e j) c (z j) q

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Atlas
