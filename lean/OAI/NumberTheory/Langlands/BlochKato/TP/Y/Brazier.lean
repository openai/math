module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Blaze
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Voices
import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Ember

/-!
# The hearth

Lamps powered by an orthogonal roster, at an axis of nominal width one.
Equipping them with hearth geometry for the independence argument.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Pad ED Cap

variable {K V : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  [AddCommGroup V] [Module ℚ V] {h : V → ℝ} {w : Widths}

variable [Division] [TorsionData] [Code.Phases] [Quartic] [Package] [ActorLaws]

variable (W : World (Chart.little K) w h)

variable {ι : Type} [Fintype ι] {x : ℕ} (hx : w.b x = 1) (p : ι → V)
variable (ortho : ∀ q : ι → ℚ, h (∑ i, q i • p i) = ∑ i, (q i : ℝ)^2)
include hx ortho

def brazier : Lamp W.B ι where
  fee := (Chart.little K).unit (.inl x)
  width := (Chart.little K).gw (.inl x)
  beam i := (hum W x).comp {
    toFun q := q • p i
    map_zero' := zero_smul _ _
    map_add' _ _ := add_smul _ _ _
  }
  fee_nonneg := poi_nonneg.mpr (Chart.little_H_nonneg _)
  width_fee := by rw [Chart.gw_unit,ite_eq_left rfl]
  neg := dark_box_neg W.excellent hx
  focus q t := by
    have hp := hum_focus W x (∑ i, q i • p i) t
    rw [ortho,map_sum] at hp
    exact hp

theorem brazier_cheap {g : ℕ} {c : ℝ} (hc : 0 ≤ c) (n : Notch g c) :
    Lamp.Cheap W.E W.B (c • (brazier W hx p ortho).fee) g n.δ :=
  n.cheap W.excellent (i := .inl x) hx hc

theorem brazier_hearth (M : ℕ) (v : Place ℚ) {b : ℝ} (hb : 1 ≤ b)
    {L : Costs K} (hL : 0 ≤ L) (clear : L.1 x = 0) :
    Hearth M (brazier W hx p ortho) ((b-1) • wing K x v) L
      (wing K x v) (tack K x v) b := by
  have nice := Shape.unary_regular W.excellent.radial.closed
    (smul_nonneg (zero_le_one.trans hb) (tack_nonneg K x v))
  refine ⟨smul_nonneg (sub_nonneg.mpr hb) (wing_nonneg ..), wing_nonneg ..,
    hL, nice, hb, ?_, ?_⟩
  · intro r s t _ hs ht
    refine pin_credit K ?_ (add_nonneg (sub_nonneg.mpr hb) hs) ht
    simp only [Prod.fst_add, Prod.smul_fst, Finsupp.add_apply,Finsupp.smul_apply,
      clear,smul_zero,add_zero,← add_smul]
    simp [wing,tack,badge]
  intro i r
  obtain ⟨t,ht,c⟩ := mark_sailed W x (r • p i) (berth v) le_rfl
  exact ember nice _ _ ht c.cost

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
