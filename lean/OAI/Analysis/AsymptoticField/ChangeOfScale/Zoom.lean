module

public import OAI.Analysis.AsymptoticField.Point


open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section
namespace ChangeOfScale

class Zoom where
  big : Scale
  wee : Scale
  smaller : Ev i, wee.n i ≤ big.n i

namespace Zoom

scoped macro:max "↑z[" t:term "]" : term => `(letI := big; $t)
scoped macro:max "↓z[" t:term "]" : term => `(letI := wee; $t)

variable {E : Type}

def Rel [Zoom] {X Y : Type} [Model X (fun _ => E)] [Model Y (fun _ => E)]
    (x : X) (y : Y) : Prop :=
  ∃ u, Represents u x ∧ Represents u y

scoped macro:50 x:term:51 " ↡ " y:term:51 : term => `(Rel ↑z[$x] ↓z[$y])

open Classical

def lower [Zoom] {X : Type} (Y : Type) [Model X (fun _ => E)] [Model Y (fun _ => E)]
    [Zero Y] (x : X) : Y :=
  if h : ∃ y, x ↡ y then h.choose else 0

def raise [Zoom] (X : Type) {Y : Type} [Model X (fun _ => E)] [Model Y (fun _ => E)]
    [Zero X] (y : Y) : X :=
  if h : ∃ x, x ↡ y then h.choose else 0

end ChangeOfScale.Zoom

end

end OAI.Analysis.AsymptoticField
