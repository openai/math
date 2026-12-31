module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Conservatory.Eaves
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Harp.VoiceProof

/-!
# The old chart as a cloud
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
variable {A : Row B.R.Bs} [HaveSys]
open Harp

namespace Roof
variable [Finite D] (r : c.Roof p L)

def old (x : (B.prime p).Lat A.asB.bdl) : c.Cloud p L (L.inclR.row A) where
  chart i := (c.harp i).strum L (chord x)
  patch _ _ := (Crate.canonical x).reed.patch _ _
  covers i := .of_forall fun _ => by
    rw [(r.voice i).lens.lyre ((c.harp i).sound_chord x)]
    rfl

theorem sounds (x : (B.prime p).Lat A.asB.bdl) (i : c.Sky p) :
    r.stage i x.pt = r.send (r.old x) i :=
  (c.harp i).spread_pt L (r.k i) x

end Roof

variable (c p) in
omit [Full B.R] [HaveSys] in
theorem integral_pitch {f : (B.prime p).Eval → ℝ} (hf : Continuous f) :
    ∫ i, f (c.harp i).pitch ∂(c.law p) = ∫ e, f e ∂(B.prime p).law := by
  have h := c.obs_pitch.comp hf
  exact (c.extends_law p _ (c.bounded h).1 h.measurable.aemeasurable).symm.trans
    (c.mean_pitch hf)

end Conservatory
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
