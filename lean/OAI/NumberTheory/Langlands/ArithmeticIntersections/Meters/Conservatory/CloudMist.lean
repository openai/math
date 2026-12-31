module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Conservatory.CloudBill

/-!
# The cloud of a uniform clip (including all on-row inputs)
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]
open Arith Measurements Filter Patchwork _root_.MeasureTheory
open scoped Ac PF.PrimeCentral _root_.Topology Classical

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central] [Full B.R]
variable {D : Type}

namespace Conservatory

variable {c : Conservatory B} {p : Nat.Primes} {L : LabelCat B.R.Bs (Shelf D)} [L.Law]
variable {A A' : Row L.cat}

open Epoch

variable (c p) in
structure Mist (X : ℕ → Type) [∀ s, Finite (X s)] where
  pose (s) (u : c.space p s) : State ((c.X s).localD p u).data (X s)

variable {X : ℕ → Type} [∀ s, Finite (X s)] (m : c.Mist p X)

abbrev Mist.clip (i : c.Sky p) : (c.harp i).r.Clip X := fun s => m.pose s (i.rep s)

def Mist.Wet (w : ℕ → ℝ) : Prop :=
  ∀ i, (c.harp i).r.Tame w (m.clip i)

namespace Roof
variable [HaveSys] [Finite D] (r : c.Roof p L)

def sheet (A : Row L.cat) (m : c.Mist p A.lLab.flat) (hm : m.Wet norming) : c.Cloud p L A where
  chart i := ((c.harp i).stand L).scan A (m.clip i)
  patch s u :=
    let x := m.pose s u
    ((c.X s).localD p u).singlePatch (c.ceiling s) ((screen p L s).space A)
      x (-x.val.price.toReal / 2)
  covers i := .of_forall fun _ => by
    rw [Stand.scan, Stand.frame_exact _ ((r.scans i).admissible A (hm i))]
    rfl

end Roof
end Conservatory
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
