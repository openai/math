module

public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.VoyageMix
public import OAI.NumberTheory.Langlands.BlochKato.Convolution.Theory

/-!
# Voyage test against all outer references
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

variable [E.Regular] [Mega.HaveCross] [LMS.JTheory.{0}]
    [W.stage.slots.DivisorAlgebra] [Convolution.Theory]

variable (v : Voyage x y z) (a : L.Based x.u) (b' : R.Based y.u)

include v a b' in
theorem tested_limited (l : L.Limited) (r : R.Limited) :
    Tested T.score (x.premium L) (y.premium R) (fun g => (z g).premium (L.tensor R)) := by
  obtain ⟨_,m⟩ := mix_succeeds e v a b' l r
  intro U hn hu _ f hf hi
  exact Convolution.Theory.bound _ b.stagePayload W.full.sat_range hu hn
    _ m f (fun g => wins e v a b' _ g (hf g)) hi

omit [W.stage.slots.DivisorAlgebra] [Convolution.Theory] [E.Regular] [Mega.HaveCross] in
theorem tendsto_premium (x : b.Sail i) (L : Cash) :
    Tendsto (fun n => x.premium (L.clip n)) atTop (𝓝 (x.premium L)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero (fun _ => dist_nonneg) (fun n => x.dist_premium e (L.clip n) L)
  simpa only [mul_zero,Basket.error] using L.tendsto_error.const_mul (x.d+1)

include v a b' in
theorem tested :
    Tested T.score (x.premium L) (y.premium R) (fun g => (z g).premium (L.tensor R)) := by
  have aux (w : b.Sail i) (Z : Cash) (c : ℝ) :
      Tendsto (fun n => w.premium (Z.clip n) + c * (L.error n + R.error n))
        atTop (𝓝 (w.premium Z)) := by
    simpa using (tendsto_premium e w Z).add
      ((L.tendsto_error.add R.tendsto_error).const_mul c)
  refine tested_limit (aux _ _ (x.d+1)) (aux _ _ y.d) (Eventually.of_forall fun n =>
    (tested_limited e v (a.clip n) (b'.clip n) (L.limited_clip n) (R.limited_clip n)).less
      _ _ ?_)
  intro g
  apply le_add_of_sub_left_le
  apply le_trans (le_abs_self _)
  rw [← Real.dist_eq, dist_comm]
  refine ((z g).dist_premium e _ _).trans ?_
  apply le_trans (mul_le_mul_of_nonneg_left (a.error_tensor b' x.near y.near v.disjoint n)
    (add_nonneg (z g).nonneg zero_le_one))
  rw [v.d]
  exact le_of_eq (by ring)

end Voyage
end World.Booth
end OAI.NumberTheory.Langlands.BlochKato
