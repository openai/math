module

public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.Voyage
public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.SeaTrack
public import OAI.NumberTheory.Langlands.BlochKato.World.Basket
public import OAI.NumberTheory.Langlands.BlochKato.World.PoiseCorrect
import OAI.NumberTheory.Langlands.BlochKato.Convolution.Price.Adjust
import OAI.NumberTheory.Langlands.SlotPeriod

/-!
# Convolution mixes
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

open Analysis.Langlands

variable {x y : b.Sail i} {z : TimeGroup (C.G k) → b.Sail i}
    {L R : W.Basket T}

def mix (x y : b.Sail i) (L R : Cash) (D : ℝ) : Mix G W.mega.space where
  banned := x.u ∪ y.u
  i := -1
  L := x.track L
  R := y.track R
  p := tariff (L.tensor R)
  C := D

variable [b.F.Sound] [AxisAPI] {h : Heat W.Ext} (e : b.Exchange h)
include e

variable (v : Voyage x y z) (a : L.Based x.u) (b' : R.Based y.u)
  [W.stage.slots.DivisorAlgebra]

include v a b' in
theorem mix_succeeds [E.Regular] [Mega.HaveCross] [LMS.JTheory.{0}]
    (l : L.Limited) (r : R.Limited) :
    ∃ D, Mix.Valid (A) (mix x y L R D) (W.stage.gauge 0) := by
  obtain ⟨_,h⟩ := W.poise_correct L x.near a l
  obtain ⟨_,h'⟩ := W.poise_correct R y.near b' r
  have c := W.poise_correctCross (L.tensor R) L R x.near y.near a b' (fun _ => rfl)
  obtain ⟨D,t⟩ := W.poise_correct (L.tensor R) (x.near.union y.near) (a.tensor b')
    (l.tensor r a b' x.near y.near v.disjoint)
  refine ⟨D,{
    epoch := by change (-1:ℝ) < 0; norm_num
    local_exclusions := x.near.union y.near
    left := Sail.valid_track e Set.subset_union_left a _
    right := Sail.valid_track e Set.subset_union_right b' _
    disjoint := v.disjoint
    price := t.sound
    sum := c.sumLaw (W.full.realizes.sumLaw _ _) h h'
    reset := ⟨_, t.reset, fun _ p _ => (W.stage.period _).split_obj p⟩
  }⟩

omit [W.stage.slots.DivisorAlgebra] in
include v a b' in
theorem wins (D : ℝ) (g : Gₜ) {t} (ht : t ≤ (z g).premium (L.tensor R)) :
    Mix.Wins (A) (mix x y L R D) g t := by
  intro P Q T' p q r' hp hq hr
  change P.width = x.d + 1 at hp
  change Q.width = y.d + 1 at hq
  change T'.width = x.d + 1 + Age.u g * (y.d + 1) at hr
  have p' : Sky (x.u ∪ y.u) x.d P.young :=
    ⟨p.away,by rw [Chart.young,Chart.width_reindex,hp]; exact lt_add_one _⟩
  have q' : Sky (x.u ∪ y.u) y.d Q.young :=
    ⟨q.away,by rw [Chart.young,Chart.width_reindex,hq]; exact lt_add_one _⟩
  have h : (z g).Ok T'.young := by
    rw [Sail.Ok, v.based]
    refine ⟨r'.away, ?_⟩
    rw [v.d, Chart.young,Chart.width_reindex,hr]
    linarith only [Age.u_pos g]
  refine ⟨(z g).sail T'.young, ?_, ?_, ?_, ?_, ?_⟩
  · have k := Sail.has h
    rwa [Chart.dawn_young r'.fresh] at k
  · have k := Sail.size e.motif h
    rwa [Chart.dawn_young r'.fresh,v.aim] at k
  · have k := Sail.supports h
    rwa [v.based] at k
  · have k := v.cover g p' q' h
    rwa [Chart.dawn_young p.fresh,Chart.dawn_young q.fresh,Chart.dawn_young r'.fresh] at k
  · change _ ≤ tariff (L.tensor R) _
    rw [Sail.tariff_eq e h ((a.tensor b').fresh (x.near.union y.near) r'.away),
      EReal.coe_le_coe_iff,Chart.young,Chart.width_reindex,hr,v.aim,v.drift]
    exact add_le_add_left ht _

end Voyage
end World.Booth
end OAI.NumberTheory.Langlands.BlochKato
