module

public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.SailSquare
public import OAI.NumberTheory.Langlands.BlochKato.World.Data.AxLabel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Ivl.CutCylSize
import OAI.NumberTheory.Langlands.SlotPeriod
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.HorizontalFresh
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.DivisorBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ChartSupport
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutSupports
import OAI.NumberTheory.Langlands.RawPP.Height.CutHeight

/-!
# Relative to absolute rectangle overlaps
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace Descent

open ArithmeticIntersections.Packet

theorem rect_overlap {S : Space} {I J : Ivl S} {X Y F : Cut S}
    (x : (I ⊗ᵥ J).Has X) (y : I.Has Y) (f : J.Has F) (b : J.Bare)
    (d : Apart (J,F) (I,Y)) (l : I.lo = ⊥) :
    (X ⊓ Y ⊗ᵤ F).rk =
      (I ⊗ᵥ J).size (X ⊓ I.rect J Y F) + Y.rk * J.lo.rk := by
  rw [inf_comm X (I.rect ..), Ivl.size_inf', Ivl.size_rect y f b d,
    inf_comm X _, ← sub_eq_iff_eq_add]
  rw [Cut.gap_eq, Ivl.rect, sup_assoc, sup_of_le_right x.1,
    Cut.rk_inf, Cut.rk_tensor (b.of_le f.2) d.snd.symm.snd.symm, Ivl.size, Ivl.size, l, Cut.rk_bot]
  ring

end Descent

namespace World.Booth

open scoped Pointwise
open Descent Section Fam

open ArithmeticIntersections Packet Mark Section

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} {W : World C k B E r s} [HaveMarker]
  {T : Surface (C.G k)}

local notation "G" => C.G k
local notation "A" => W.stage.slots
local notation "J" => Chart G Early

namespace Sail

variable {b : W.Booth T} {i : Bool} {S : b.Sail i}
  {P Q : Chart (C.G k) Early}

namespace Above

variable {P : Pack} (e : S.Above P Q) (p : Nat.Primes) (H : ℝ)
include e

local notation "V" => W.stage.slots.obj P.chart
local notation "Z" => W.stage.slots.obj Q.dawn
local notation "U" => S.sail Q
local notation "X" => S.square P Q
local notation "Y" => b.ambient.solid p H P.chart
local notation "w" => W.mega.window (W.spec p) 0 H
local notation "g" => W.stage.gauge 0

theorem vault : b.vault p P H (Z).hi X ((w).cut U) :=
  .approx e.bill.flat (has e.horiz).2 e.tinder.apart e.tinder.approx

theorem loss (law : b.ShadowLaw) (n : 0 ≤ H) (hp : H < P.size)
    {F} (f : (Z).Has F) (a : Apart F P.wire) (k : (g).Flat F) :
    (w).cutBonus U F ≤ (V ⊗ᵥ Z).size (X ⊓ (V).rect Z Y F) := by
  have vol : (w).scale = H := by rw [W.mega.window_scale, Arith.width, sub_zero, max_eq_left n]
  have l : (V).lo = ⊥ := by rw [b.stagePayload.mds.obj_chart]; rfl
  have r : (Y).rk = H := by
    have t := (b.ambient.solid p H).size b.stagePayload.mds P.chart
    rw [b.ambient.deg_solid _ n, Chart.width_chart, min_eq_left (le_sup_of_le_left hp.le),
      Ivl.size, l, Cut.rk_bot, sub_zero] at t
    exact t
  have y := (b.ambient.solid p H).has P.chart
  have bz := (A).bare_obj Q.dawn
  have u : Apart P.wire Z :=
    W.stage.mobile.apart_obj (Chart.apart_right.mpr (apart_wire_wire.mpr e.ne))
  have h : Apart (Z,F) (P.chart : Chart G ℝ) :=
    Chart.apart_right.mpr (u.prod a.symm).symm
  have di := W.stage.mobile.apart_obj h
  have t := Tinder.carry («A» := A) (k := (0 : ℝ)) F a
  have v : b.vault p P H (Z).hi ((V).hi ⊗ᵤ F) ((w).cut F) :=
    .approx (((W.stage.period _).flat_obj (P.fresh_chart _)).2.tensor k) f.2 a t.approx
  have L := law p P n hp _ ((W.stage.period _).flat_obj Q.fresh_dawn).2 u.hiK.symm
  have j := L.clip (by rw [vol, W.mega.floor_upper]) v
  rw [vol, inf_comm, Cut.tensor_comm (Z).hi, Ivl.strip_inf y f
    (Ivl.directKeys bz di.symm.fst.symm)] at j
  have i := L.rank ((e.vault p H).inf j)
  have x := e.bill.has
  rw [Chart.dawn, Chart.reindex_chart] at x
  rw [rect_overlap x y f bz (di.prod ((b.ambient.solid p H).apart h)) l, r] at i
  have lt := Cut.rk_mono (le_inf (has e.horiz).1 f.1)
  rw [Obs.cutBonus, Obs.rk_cut, vol]
  linarith only [i, mul_le_mul_of_nonneg_left lt n]

end Above
end Sail
end World.Booth
end OAI.NumberTheory.Langlands.BlochKato
