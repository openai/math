module

public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.Voyage
import OAI.NumberTheory.Langlands.BlochKato.World.PoiseContinuity
import OAI.NumberTheory.Langlands.CutGauge

/-!
# Lower semicontinuity of the premium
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

open _root_.Filter _root_.Topology

variable [LMS.CompletionTheory.{0}] [BasicAPI]
variable [Fintype T.Bad] {b : W.Booth T} {i : Bool}

local notation "Gₜ" => TimeGroup G
local notation "Cash" => W.Basket T

open Convolution

namespace Voyage

variable {x y : b.Sail i} {z : TimeGroup (C.G k) → b.Sail i}
    {L R : W.Basket T}

variable [b.F.Sound] [AxisAPI] {h : Heat W.Ext} (e : b.Exchange h)
include e

theorem lsc [LMS.JTheory.{0}] (v : Voyage x y z) (Z : Cash) :
    LowerSemicontinuous (fun g => (z g).premium Z) := by
  intro f
  obtain ⟨P,h,_,a,_⟩ := (z f).round Z Z
  let Q : J := P.chart
  have away : Q.wire ∉ x.u ∪ y.u := v.based f ▸ h.1
  have cd : Continuous (fun g => (z g).d) := by
    simp_rw [v.d]
    fun_prop
  have ok : ∀ᶠ g in 𝓝 f, (z g).Ok Q :=
    ((cd.tendsto f).eventually (gt_mem_nhds h.2)).mono fun g d =>
      ⟨by rwa [v.based], d⟩
  have p := v.continuous Q away
  have cp : ContinuousAt (fun g => W.poise Z ((z g).sail Q)) f := by
    refine W.tendsto_poise tendsto_const_nhds (p.tendsto f) (N := P.keys.card) ?_
    refine ok.mono fun g q => ⟨P.keys,?_,le_rfl⟩
    have t := (Sail.has q).2
    rwa [Slots.obj_hi] at t
  have ls := (W.stage.gauge 0).lsc_cut.comp p
  intro t ht
  let tax g := t + ((Q.width - (z g).aim) * (z g).drift)
    + W.poise Z ((z g).sail Q)
  have c : ContinuousAt tax f := by
    simp_rw [tax,v.aim,v.drift]
    exact ContinuousAt.add (by fun_prop) cp
  have goal (g) (h : (z g).Ok Q) :
      (z g).premium Z > t ↔ tax g < (z g).fee Q := by
    rw [Sail.premium_eq e h a,gt_iff_lt,lt_sub_iff_add_lt,lt_sub_iff_add_lt]
  obtain ⟨u,d,d'⟩ := exists_between ((goal f h).mp ht)
  suffices l : ∀ᶠ g in 𝓝 f, u < (z g).fee Q by
    filter_upwards [ok,c.eventually (gt_mem_nhds d),l] with g i j k
    exact (goal g i).mpr (lt_trans j k)
  rcases lt_or_ge u 0 with n|n
  · exact Eventually.of_forall fun _ => n.trans_le ENNReal.toReal_nonneg
  · filter_upwards [ls f _ ((ENNReal.ofReal_lt_iff_lt_toReal n (Sail.finite e.motif h).ne).mpr d'),
      ok] with g j i
    exact (ENNReal.ofReal_lt_iff_lt_toReal n (Sail.finite e.motif i).ne).mp j

end Voyage
end World.Booth
end OAI.NumberTheory.Langlands.BlochKato
