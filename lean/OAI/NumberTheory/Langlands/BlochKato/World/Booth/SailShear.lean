module

public import OAI.NumberTheory.Langlands.BlochKato.SailLoss
public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.SailWide
public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.SailFee
import OAI.NumberTheory.Langlands.SlotPeriod
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ChartSupport

/-!
# Small overlap excess under shearing
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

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

open _root_.Filter

theorem shear (law : b.ShadowLaw) (q : S.Ok Q)
    {p : Nat.Primes} {H} (n : 0 ≤ H)
    {j : Early} {ε : ℝ} {f : Profile G}
    (c : Motif.ClearOf (b.ambient.solid p H) j.val)
    (t : S.m.Crops W.stage 0 S.u Q.dawn (S.H.high Q) ε (.single j.val f)) :
    (W.mega.window (W.spec p) 0 H).cutBonus (S.sail Q)
      ((A).slot Q.dawn (.single j.val f)) ≤ ε * f.mass := by
  have h := t.lossless (b.ambient.solid p H) fun i s => by
    have r : i = j.val := Finset.mem_singleton.mp (Finsupp.support_single_subset s)
    exact r.symm ▸ c
  obtain ⟨P,x,d,g⟩ := ((outward_above q).and
    ((Pack.size_outward.eventually (eventually_gt_atTop H)).and
      (h.filter_mono (Motif.outward_wide _ S.near)))).exists
  rw [MP.mass_single] at g
  refine (x.loss p H law n d (b.stagePayload.mds.has_slot ..)
    (W.stage.mobile.apart_slot
      (Chart.apart_right.mpr (apart_wire_wire.mpr x.ne)) _).symm ?_).trans g
  rw [← Slots.lo_cut, ← Chart.dawn_single]
  exact ((W.stage.period _).flat_obj (Chart.fresh_dawn _)).1
variable [b.F.Sound] [AxisAPI]

theorem shear_clean (law : Motif.Law W.stage 0) (p : S.Ok P)
    {j : Early} {f} (c : Motif.ClearOf S.H.cap j.val)
    (q : S.Ok (P.cut (.single j f))) :
    S.sail P ⊓ (A).slot P.dawn (.single j.val f) = ((A).obj P.dawn).lo := by
  refine ((has p).inf (b.stagePayload.mds.has_slot ..)).size_eq_zero.mp ?_
  have e := size law q
  rw [crop p c q, Chart.dawn_single, Motif.size_crop, size law p] at e
  linarith only [e]

end Sail
end World.Booth
end OAI.NumberTheory.Langlands.BlochKato
