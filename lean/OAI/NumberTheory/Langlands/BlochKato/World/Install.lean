module

public import OAI.NumberTheory.Langlands.BlochKato.World.Atmos
public import OAI.NumberTheory.Langlands.BlochKato.Resound
public import OAI.NumberTheory.Langlands.BlochKato.StabilizeAPI

/-!
# Install sensor states in the exterior
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.World

open ArithmeticIntersections Packet EN Lab MarkerBridge

open Ambient.Weave

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
variable {C : Reel K} {ℓ : Nat.Primes} {k : ℕ}
variable {B E : Base} {r : Arith.Reversal B.R E.R}
variable {s : Stock E.R} (W : World C k B E r s)
attribute [local instance] World.good
variable [HaveMarker] [LMS.CompletionTheory.{0}]
variable (H : Heat W.Ext) (p : Nat.Primes)
variable {G : Geo finiteKit} {A A' : Lab finiteKit}

variable (i : W.marker.Decal (W.mega.m.place (E.prime p)) G)

abbrev file : State G A → State (W.outer H p) A :=
  (W.breath H p i).install (W.atmosphere H p)

variable {W H p i} [StabilizeAPI]
variable (hi : W.DecalOK H p i)
include hi

theorem file_resound :
    Resound (atmosphereScale p) (W.file H p i) := by
  have h : (W.breath H p i).Aligned _ := hi.aligned
  have hm := hi.atmosphereOK.law.stabSpec
  exact ⟨(atmosphereScale p).2,
    dist_install h hm, install_push h hm, install_tens h hm,
    fun _ => install_zero h hm, fun _ => install_anchor h hm⟩

theorem file_seat (y : Mark.Place A) (x : State G A) :
    (W.atmosphere H p).eval y (W.file H p i x) =
      i.seat (W.spec p) (atmosphereScale p) y x :=
  eval_install hi.aligned hi.atmosphereOK.law.stabSpec y x

theorem file_padded (y : Mark.Place A) (z : Mark.Place A')
    (d : Disjoint y.wires z.wires) (x : State G A) :
    ((W.atmosphere H p).eval y (W.file H p i x)).ref.pt =
      (W.marker.land (y.prod z d)).sys _ (i.app (x ⊗ₑ (0 : State G A'))) := by
  let w := W.breath H p i
  have t : w.app (y.prod z d) (x ⊗ₑ (0 : State G A')) = w.app y x := by
    rw [w.tens,w.zero]
    apply Yard.ext
    change (Yard.tensor _ _).ref = _
    rw [Yard.ref_tensor,Yard.ref_zero,Mega.Ref.tensor_zero]
  rw [file_seat hi]
  change (w.app y x).ref.pt = _
  rw [← t]
  change (i.seat ..).ref.pt = _
  rw [Decal.ref_seat,pt_mark]

end OAI.NumberTheory.Langlands.BlochKato.World
