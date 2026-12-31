module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Roller
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Crystal
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Pilot

/-!
# Blank turn passive estimates and lighting the catalyst

No unary or seam input. Uses the dummy turns with two unlit voices.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Pad ED Slot Filter
open scoped NNReal
open Cap hiding Cost

variable {K V : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K] [AddCommGroup V]
theorem spare_badge (w : Widths) (d : Costs K) (z : ℕ)
    (wide : (Chart.little K).wide w (.inl z) d = 1) (v : Place ℚ) :
    Spare (Chart.little K) w d z (badge K v 1) (badge K (berth v) 1) :=
  ⟨wide,width_badge ..,width_badge ..,badge_nonneg _ _ zero_le_one,
    badge_nonneg _ _ zero_le_one,badge_inf _ (berth_ne v) zero_le_one zero_le_one⟩

variable [Division] [TorsionData] [Code.Phases]
variable {h : V → ℝ} {w : Widths}
variable (W : World (Chart.little K) w h)
variable {S : Type} [SMul ℝ≥0 S] {c : Catalog S (Pole K)} {μ : Mix S V}

variable [Quartic] [Package] [ActorLaws] [W.B.Scalar]
variable [RadAPI] {m M : ℕ} [NeZero M]

namespace Yard

variable {W} (yard : Yard W c μ)
include yard

variable {g : Turn V} {d : Costs K}

theorem ice_roll [NeZero m] (unlit : Unlit g w d) (hit : Paint h m g.w)
    (f : Fiber m M) (v : Place ℚ) :
    Rolling W (ice W) g f d 0 v ((Chart.little K).vol w d) := by
  refine yard.opens (ice_halves W) hit le_rfl ?_ ?_ (yard.blank_hoist unlit hit f v) ?_
  · rw [unlit.u,W.scroll.zero]
    exact Sailed.zero _
  · rw [unlit.v,W.scroll.zero]
    exact Sailed.zero _
  intro q hq
  refine Eventually.of_forall fun _ => Eventually.of_forall fun _ => ?_
  rw [Port.row,Port.row,ice_bot W _ _ _ _ hq]
  exact inf_le_right.trans bot_le

theorem ice_blank [NeZero m] (unlit : Unlit g w d) (hit : Paint h m g.w)
    (f : Fiber m M) (v : Place ℚ) :
    (stall W (ice W) g f).Blank W.E f (wallLoc (g.wall W.m)) d
      (tack K g.z v) ((Chart.little K).vol w d) where
  toOpened := yard.ice_roll unlit hit f v
  sunny := ice_score W
  bot := ice_bot W _ _ _ _ zero_lt_one 1

end Yard

theorem Yard.sparks [SMulCommClass K0 W.E.R W.R] (yard : Yard W c μ)
    (spare : ∀ m, 2 ≤ m → ∃ p, Paint h m p) :
    CatalystInput (Chart.little K) w W.B W.E M 64 := by
  refine pilot _ _ _ _ W.excellent.radial.closed (fun d z hz => ?_)
  let v := dock true
  refine ⟨_,_,spare_badge _ _ _ hz v,fun m _ hm => ?_⟩
  obtain ⟨p,hp⟩ := spare m hm
  obtain ⟨g,rfl,rfl,unlit⟩ := exists_unlit hz p
  refine ⟨wallLoc (g.wall W.m),fun f => ⟨stall W (ice W) g f,?_⟩⟩
  rw [poi_badge,one_smul]
  exact yard.ice_blank unlit hp f v

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
