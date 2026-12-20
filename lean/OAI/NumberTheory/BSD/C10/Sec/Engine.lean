module

public import OAI.NumberTheory.BSD.C10.Sec.Exit
public import OAI.NumberTheory.BSD.Cat.External.Tensor

@[expose] public noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage Transport
open scoped OAI.NumberTheory.ShaFiniteness.Stage.Transport.External

namespace OAI.NumberTheory.BSD.C10

/-- The ultraproduct and numerics over which the engine runs. -/
structure EngineBase where
  N : C09.Numerics
  C : Stage
  [fullC : C.Full]
  [boundedC : C.Bounded]
  [tensorC : C.Tensor]
  [tvC : C.TensorVol]
  [flatC : C.TensorFlat]
  L : Stage
  [fullL : L.Full]
  [boundedL : L.Bounded]
  [tensorL : L.Tensor]
  [tvL : L.TensorVol]
  [flatL : L.TensorFlat]
  P : Transport (fun _ : Ind => C) L
  [exactP : P.Exact]
  [monoidalP : P.Monoidal]
  ultra : P.Ultra indFilter

namespace EngineBase
attribute [instance] fullC boundedC tensorC tvC flatC fullL boundedL tensorL tvL flatL
  exactP monoidalP

abbrev a (b : EngineBase) := b.N.a

abbrev External (b : EngineBase) := b.P.External

end EngineBase

/-- Engine data over a given base. -/
structure EngineData (b : EngineBase) where
  /-- Section object on a configuration. -/
  sec (c : Cfg) : b.P.External
  /-- The detached output object for the given exit. -/
  out {p : Pack palette} (x : Exit p) : b.P.External
  /-- Rename a section (covariantly). -/
  rename {c d : Cfg} (f : c.Iso d) : sec c ≅ₓ sec d
  /-- Split a section along a disjoint partition (all queries remain internal to a part). -/
  split {c d z : Cfg} (f : Block c d z) : sec d ≅ₓ sec c ⊗ₓ sec z
  /-- Empty configuration gives the tensor unit. -/
  nil : sec (.blank palette .empty) ≅ₓ b.P.unit
  /-- Exit a pack (the rest of the configuration is unchanged). -/
  exit {c d : Cfg} {p : Pack palette} (f : Face c d p) (x : Exit p) :
    sec d ⟶ₓ sec c ⊗ₓ out x
  /-- Project from a longer exit to a shorter one. -/
  π {p : Pack palette} {x y : Exit p} (h : x ≤ y) : out y ⟶ₓ out x

/-- An engine including its base. -/
structure Engine extends EngineBase where
  data : EngineData toEngineBase

namespace Engine
variable (e : Engine) {c d z : Cfg} {p : Pack palette}

/-- Section object. -/
def sec (c : Cfg) : e.P.External := e.data.sec c

/-- Exit object. -/
def out (x : Exit p) : e.P.External := e.data.out x

def rename (f : c.Iso d) : e.sec c ≅ₓ e.sec d := e.data.rename f

def split (f : Block c d z) : e.sec d ≅ₓ e.sec c ⊗ₓ e.sec z := e.data.split f

def nil : e.sec (.blank palette .empty) ≅ₓ e.P.unit := e.data.nil

def exit (f : Face c d p) (x : Exit p) :
    e.sec d ⟶ₓ e.sec c ⊗ₓ e.out x := e.data.exit f x

def π {x y : Exit p} (h : x ≤ y) : e.out y ⟶ₓ e.out x := e.data.π h

end Engine

end OAI.NumberTheory.BSD.C10
