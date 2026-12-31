module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Suite.Raw.Lenses
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.RampAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking.Canopy
import OAI.NumberTheory.Langlands.ArithmeticIntersections.MarkSound

/-!
# Plaza: joint provisions through all ramps, zooms and quotients

Paper 1 simultaneous conclusions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Suite

open Arith Mixed Reel
set_option autoImplicit false

namespace Raw

open Beta
variable [HaveSun] {B : Base} [Full B.R] {T : PlaceTower}

def plaza (x : Raw B T) (m : Marking B) : Marking B :=
  x.wide ⊔ m ⊔ ⨆ y, ⨆ (_ : View x y), ramps y.flow T

variable [SlopeTensor B.R] [∀ p : Nat.Primes, IsAlgClosed (Ground p)]
    {x : Raw B T} {m : Marking B}

structure Plaza (x : Raw B T) (m : Marking B) : Prop where
  panorama : x.Panorama
  wide : x.wide ≤ x.plaza m
  extra : m ≤ x.plaza m
  ramp {y} (_ : x.View y) : ramps y.flow T ≤ x.plaza m
  works {y} (_ : x.View y) (p) : RampWorks y.flow T p
  joint : (x.plaza m).Joint
  sound : (x.plaza m).Sound
  delivered (p : Nat.Primes) : Delivered (x.plaza m) p x.archive

variable [PanoramaAPI] [RampAPI] [B.Regular] [B.R.GroupingKit]

/-- All provisions simultaneous: in particular a common TicketBooth at any
sample (available at any evaluation). Includes any optional extra joint tests
as here, e.g. given from BX. Or take `m=x.wide`. -/
theorem Valid.plaza (hx : x.Valid) (d : Delivery)
    (j : Marking.Joint (x.marking ⊔ m)) (s : m.Sound) : x.Plaza m := by
  have P := hx.panorama
  have jm := P.extend j
  have w {y} (h : x.View y) (p : Nat.Primes) : RampWorks y.flow T p :=
    RampAPI.works (P.valid h).spindle (P.valid h).flow
      ((P.valid h).joint.mono y.flow_le p)
  have wi : x.wide ≤ x.plaza m := le_sup_left.trans le_sup_left
  have sound : (x.plaza m).Sound :=
    (P.sound.sup s).sup <| Marking.sound_join_family fun y =>
      Marking.sound_join_family fun h p => (w h p).sound

  -- All the ramps are addable; hence included together using a canopy.
  have joint : (x.plaza m).Joint := by
    obtain ⟨n,le,top⟩ := jm.exists_canopy
    intro p
    refine (top.joint p).mono' ?_
    intro e S U dom
    refine sup_le (le p e S U) ?_
    simp only [iSup_apply]
    refine iSup_le fun y => iSup_le fun h => ?_
    have ly := y.flow_le.trans <| h.inside.trans <| le_sup_left.trans le
    have jf : Marking.JointAt (y.flow.marking T ⊔ n) p := by
      rw [sup_eq_right.mpr ly]
      exact top.joint p
    have jr : Marking.JointAt (ramps y.flow T ⊔ n) p := (w h p).has n jf
    exact le_sup_left.trans ((top p e dom).2 (jr e dom) le_sup_right)

  refine ⟨P, wi, le_sup_right.trans le_sup_left, ?_, w, joint, sound, ?_⟩
  · intro y h
    refine le_trans ?_ le_sup_right
    exact le_iSup₂_of_le y h le_rfl
  · intro p
    apply (d.2.2.2.2.2 B p _ (joint p) (sound p)).2 _ hx.archive
    exact (x.archive_le.trans ((View.inside .here).trans wi)) p

end Raw
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Suite
