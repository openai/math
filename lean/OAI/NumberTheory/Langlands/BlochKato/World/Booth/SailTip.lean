module

public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.SailTrim
public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.SailIsoTip
public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.SailShear
public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.SailHood
import OAI.NumberTheory.Langlands.BlochKato.TipBonus
import OAI.NumberTheory.Langlands.BlochKato.FineWalk
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ChartSupport
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutSupports
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SupportInter
import OAI.NumberTheory.Langlands.SlotPeriod

/-!
# No horizontal drift of the tip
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

open _root_.Filter _root_.Topology

variable [LMS.CompletionTheory.{0}] [LMS.JTheory.{0}] [Mega.HaveCross]
  {v : Nat.Primes} {z : W.Visit v}
  (law : Motif.Law W.stage 0) (sh : b.ShadowLaw)
  [b.F.Sound] [AxisAPI] [BasicAPI]

omit [HaveMarker] [b.F.Sound] [AxisAPI] [BasicAPI] in
theorem tip_lo (d : Apart z P.wire) :
    W.tip v z ((A).obj P.dawn).lo = 0 := by
  apply tip_apart_cut (W.stage.mobile.apart_obj (Chart.apart_right.mpr d)).loK
  exact ne_of_eq_of_ne ((W.stage.period _).flat_obj P.fresh_dawn).1 ENNReal.zero_ne_top

include law

theorem tip_hood (p : S.Ok P) (d : Apart z P.wire) :
    W.tip v z (S.hood.sail P) = 0 := by
  have s := supports (hood_ok p)
  change Supports (insert P.wire ∅) _ at s
  apply tip_apart_cut _ (finite law (hood_ok p)).ne
  rw [show insert P.wire ∅ = ({P.wire} : Set Wire) by ext; simp] at s
  exact (apart_singleton.mpr d).of_support (Local.singleton _) s

include sh

variable [W.slots.DetectionLaws] [W.stage.slots.DetectionLaws]
  [W.stage.slots.ArrowLaws] [E.Regular]

theorem run_tip_bounded {u} (l : Local u) (s : S.u ⊆ u) (t : Supports u z)
    (bd : IsScalarBound 0 z)
    (p : Sky u S.d P) (q : Sky u S.d Q) :
    W.tip v z (S.sail P) = W.tip v z (S.sail Q) := by
  obtain ⟨H,n,h⟩ := exists_tip_bonus bd
  obtain ⟨j,c,c'⟩ := pair_clear S (b.ambient.solid v H)
  refine FineWalk.level (fun P : J => P.width) (fun P => W.tip v z (S.sail P))
    (Sky u S.d) S.d (fun _ g => g.2) (fun _ _ => same_tip law l s t bd) ?_ p q
  intro ε ep
  filter_upwards [trim law S.hood c ep] with d f
  obtain ⟨f,rfl,g⟩ := f
  intro Q q w
  let R := Q.cut (.single j f)
  have e : R.width = Q.width - f.mass := by simp [R]
  have r : Sky u S.d R := ⟨q.1, e.symm ▸ w⟩
  refine ⟨R, r, e, ?_⟩
  have a : S.Ok Q := FilmPath.restrict s le_rfl q
  have a' : S.Ok R := FilmPath.restrict s le_rfl r
  have D := apart_wire.mpr ⟨_,l,t,q.1⟩
  have j₁ := shear_clean law (hood_ok a) c (hood_ok a')
  have j₂ := shear sh (hood_ok a) n c' (g _ (hood_ok a) (S.hood_d.trans_lt w))
  rw [crop a c a']
  refine (abs_shear _ _ h (hood_le a) ?_ ?_ ?_ (tip_hood law a D) ?_).trans j₂
  · rw [j₁]; exact (has a).1
  · rw [j₁]; exact tip_lo D
  · rw [← Slots.lo_cut, ← Chart.dawn_single]
    exact tip_lo D
  · rw [← crop (hood_ok a) c (hood_ok a')]
    exact tip_hood law a' D

theorem run_tip (p : S.Ok P) (q : S.Ok Q) (d : Apart z P.wire) (e : Apart z Q.wire) :
    W.tip v z (S.sail P) = W.tip v z (S.sail Q) := by
  obtain ⟨u,l,t,a⟩ := apart_wire.mp d
  obtain ⟨w,m,t',a'⟩ := apart_wire.mp e
  have h := (W.continuous_tip v (S.sail P)).continuousAt.tendsto.comp (tendsto_chop 0 z)
  have g := (W.continuous_tip v (S.sail Q)).continuousAt.tendsto.comp (tendsto_chop 0 z)
  refine tendsto_nhds_unique h (g.congr' ?_)
  exact Eventually.of_forall fun c =>
    (run_tip_bounded law sh (S.near.union (l.subset Set.inter_subset_left)) Set.subset_union_left
      ((W.supports_chop _ (t.inter t' l m) c).mono Set.subset_union_right)
      (isScalarBound_chop _ _ _)
      ⟨not_or.mpr ⟨p.1, fun h => a h.1⟩,p.2⟩
      ⟨not_or.mpr ⟨q.1, fun h => a' h.2⟩,q.2⟩).symm

end Sail
end World.Booth
end OAI.NumberTheory.Langlands.BlochKato
