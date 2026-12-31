module

public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.Receipt
public import OAI.NumberTheory.Langlands.BlochKato.Kit.BreathPrice
import OAI.NumberTheory.Langlands.BlochKato.Descent.ArcLimit

/-!
# A receipt survives the roundtrip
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
  {stk : Stock E.R} {W : World C k B E r stk} [HaveMarker]
  {T : Surface (C.G k)}

local notation "G" => C.G k
local notation "J" => Chart G Early

open _root_.Filter _root_.Topology

variable [LMS.CompletionTheory.{0}] [BasicAPI]
variable {b : W.Booth T} {i : Bool}

local notation "Gₜ" => TimeGroup G
local notation "Cash" => W.Basket T


open Lab EN
variable {h : Heat W.Ext} {A Y : Lab finiteKit}

local notation "Δ" => b.kit h

local notation "Small" => Kit.remote Δ
local notation "Big" j:arg => W.outer h (Subtype.val j)
local notation "Sky" j:arg => W.atmosphere h (Subtype.val j)

namespace Reservoir

variable (V : b.Reservoir h i)

variable {D : Lab finiteKit} (g : Piece A D)

def rush (_V : b.Reservoir h i) (g : Piece A D) (t : ℝ) : (Small).Refs A :=
  (Small).fillSide i fun _ => readLine _ g t

def trip (t : ℝ) (Z : V.Crew A) : V.Crew A := fun j => roundtrip g t (Z j)

theorem rush_side (t) : (Small).OneSide i (V.rush g t) := by
  intro j
  rw [rush,Remote.fillSide_off]; rfl

theorem board_rush (t j) : V.board (V.rush g t) j = readLine (Big j) g t := by
  simp only [board,rush,Remote.fillSide_own,readLine]
  rw [(V.e j).map_push,(V.e j).map_tens,V.anchor,(V.e j).map_zero]

theorem solo_rush (t j) : V.solo j (V.rush g t) = (Δ).puff g i j t := by
  rw [solo,rush,Remote.fillSide_own,Kit.puff]

theorem land_cont : Continuous (V.land (A:=A)) := by
  refine continuous_pi (fun j => ?_)
  rcases show j=i ∨ j=(!i) by cases i <;> cases j <;> simp with rfl | rfl
  · refine continuous_pi (fun p => ?_)
    simp_rw [V.land_at]
    have k : LipschitzWith 1 ((V.e p).project (A:=A)) :=
      LipschitzWith.of_dist_le_mul (fun x y => by
        rw [NNReal.coe_one,one_mul]
        exact (V.e p).dist_project_le x y)
    exact k.continuous.comp (continuous_apply _)
  · simp_rw [land,Remote.fillSide_off]
    exact continuous_const

namespace Receipt

variable [Fintype T.Bad] {V} {Z : V.Crew A} {c}

private theorem trip_lower {f} (r : V.Receipt Z f c)
    (h : Continuous f)
    (mirror : ∀ t : ℝ, 0 ≤ t →
      f (V.rush g t) + f (V.rush g (-t)) = f 0 + f 0)
    {t} (ht : 0 ≤ t) :
    c ≤ f (V.land (V.trip g t Z)) := by
  let y u := V.board (V.rush g u)
  let W' u := V.blend (V.blend Z (y u) (t/u)) (y (-u)) (arcβ t u)
  have l : Tendsto W' atTop (𝓝 (V.trip g t Z)) := by
    refine tendsto_pi_nhds.mpr (fun j => ?_)
    simp_rw [W',blend,y,V.board_rush]
    exact arc_roundtrip g ht _
  have k : Tendsto (fun u => c + arcβ t u * (2*f 0 - 2*c)) atTop (𝓝 c) := by
    simpa using ((arc_zero t).mul_const (2*f 0 - 2*c)).const_add c
  refine le_of_tendsto_of_tendsto k ((h.comp V.land_cont).tendsto' _ _ rfl |>.comp l) ?_
  filter_upwards [eventually_gt_atTop t] with u p
  obtain ⟨a,b,e⟩ := arc_weights ht p
  refine le_trans ?_ (r.test _ _ (V.rush_side g u) (V.rush_side g (-u)) _ _ a b)
  linear_combination (-arcβ t u)* (mirror u (ht.trans p.le)) + (c-f (V.rush g u))*e
variable [b.F.Sound] [AxisAPI] [Kit.SiteAPI]
  [RRAPI] [OrdinaryAPI] [Scope.RoomAPI]
variable [Cart.WindowAPI] [SweepAPI] [Scope.SunAPI] [PaintAPI] [StabilizeAPI]

theorem travel {ι : Type} [Fintype ι] {a : Mark.Place A} {f} (s : Pitched T f)
    {x : ι → Score2 W.Ext} (r : V.Receipt Z ((Δ).reckoning a f x) c)
    (l : ∀ j, ConeParallel ((Δ).breathe a g 1) ((Δ).breathe a g (-1)) (x j))
    {t} (ht : 0 ≤ t) :
    c ≤ (Δ).reckoning a f x (V.land (V.trip g t Z)) := by
  refine trip_lower g r ?_ ?_ ht
  · exact continuous_iff_continuousAt.mpr fun _ =>
      Kit.flow V.orchard.kit a s tendsto_const_nhds tendsto_id
  · intro u p

    let F := (Δ).reckoning a f x
    have h : (F (V.rush g u) - F 0) + (F (V.rush g (-u)) - F 0) = 0 := by
      unfold F
      rw [r.detail _ (V.rush_side g _), r.detail _ (V.rush_side g _), ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [V.solo_rush,V.solo_rush]
      linear_combination Kit.puff_value g a V.orchard.kit i j s p l
    unfold F at h; linear_combination h

end Receipt
end Reservoir
end World.Booth
end OAI.NumberTheory.Langlands.BlochKato
