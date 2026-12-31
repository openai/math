module

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Sharp
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle.ColorCarrier
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.ColorLane
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Lanes
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WindowRat
import OAI.NumberTheory.Langlands.SatMonoReduce

/-!
# Lifting carrier incidences to slot splitting and crossings
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle.Seated

open scoped Ac
open Arith

variable {R : Arith}

open ETape Filter


variable {s : Spindle R} {A : Palettes R} {S : Set GField} {r u w : ℝ}
variable {F K : GField} {B C : Box 0.54}

local notation "t" => s.complete A.P r
local notation "col" => s.color A.P r


lemma specialized {D E : R.Bundle} {f : Mor D.obj E.obj} {v : R.Place} (σ : Specialization v)
    [σ.Good] (a b) (hf : (D.map E f).Monic) (m : ((v.reduce a b).map f).Monic)
    {X : D.Cut} {Y : E.Cut} (h : (D.map E f).push X = Y) :
    ((v.reduce a b).map f).push (σ.sp a b D X) = σ.sp a b E Y := by
  refine eq_of_le_of_rk_ge (σ.push_sp_le _ _ _ _ _ h.le) ?_
  have rk : R.rank Y.obj = R.rank X.obj :=
    h ▸ (len R.G).sb_push_monic hf X
  change R.deg (σ.sp a b E Y).obj ≤ R.deg _
  rw [R.deg_push_of_monic m, σ.deg_sp, σ.deg_sp, rk]

variable (h : s.Seated A S r) (hf : F ∈ S)
  {v : R.Place} (σ : Specialization v) [σ.Good] (a b : ℝ)
include h hf

lemma ev_cell_sp (Z : Set F.G) (hw : B.mass < w) :
    ((v.reduce a b).map ((t).ev B w)).push (σ.sp a b _ ((col F).cell B w Z)) =
      σ.sp a b _ (s.slot w F (bar B Z)) :=
  specialized σ a b (h.tape.evG_monic hw) ((h.tape.ev_sat hw).reduce_monic ..)
    (h.cell_ev hf Z (B.mass_pos.le.trans hw.le))

lemma lane_range (hc : (col F).Valid) (Z : Set F.G) (hw : B.mass < w) :
    ((v.reduce a b).map (((col F).lane B Z).ev w)).range =
      σ.sp a b _ (s.slot w F (bar B Z)) := by
  rw [← h.ev_cell_sp hf σ a b Z hw, σ.sp_of_sat a b (hc.rational B w Z), AF.sub, ← Mor.range_seq,
    ← AF.map_seq]
  rfl

variable {q : Nat.Primes} {Z W : Set F.G}

lemma sends_of_carrier (hc : (col F).Valid) (hv : (A.P.place q).Coprime v) (le : a ≤ b)
    (k : ∀ᶠ w in atTop, σ.sp a b _ (s.slot w F (bar B Z)) ≤
      σ.sp a b _ (s.slot w F (bar C W))) :
    ((col F).lane B Z).Sends ((col F).lane C W) v a b := by
  refine Lane.sends_of_eventually (hc.lane_good h.tape.toLaws hv _ _) (hc.lane_good h.tape.toLaws hv _ _) le ?_
  filter_upwards [eventually_gt_atTop B.mass, eventually_gt_atTop C.mass, k] with w bw cw kw
  rw [h.lane_range hf σ a b hc Z bw, h.lane_range hf σ a b hc W cw]
  exact kw

lemma spans_of_carrier (hv : (A.P.place q).Coprime v)
    (k : ∀ᶠ w in atTop, σ.sp a b _ (s.slot w F (bar B Z)) ⊔
      σ.sp a b _ (s.slot w F (bar B W)) = σ.sp a b _ (s.slot w F B.profile)) :
    σ.sp a b _ ((col F).cell B u Z) ⊔ σ.sp a b _ ((col F).cell B u W) = ⊤ := by
  obtain ⟨x,m,le,kx⟩ := ((eventually_gt_atTop B.mass).and ((eventually_ge_atTop u).and k)).exists
  have full : ((t).evG B x).push ⊤ = s.slot x F B.profile := by
    have x0 := B.mass_pos.le.trans m.le
    rw [Mor.push_top, h.ev B x0, h.slot_profile hf x0]
  have sx : σ.sp a b _ ((col F).cell B x Z) ⊔ σ.sp a b _ ((col F).cell B x W) = ⊤ := by
    have mon := (h.tape.ev_sat m).reduce_monic v a b
    apply mon.push_injective
    rw [Mor.push_sup, h.ev_cell_sp hf σ a b Z m, h.ev_cell_sp hf σ a b W m, kx,
      ← specialized (E := s.X x) σ a b (h.tape.evG_monic m) mon full, σ.sp_top]
  have iso := (h.tape.sharp q B le).away hv a b
  rw [← specialized σ a b (h.tape.radSG_iso q B le).monic iso.monic (h.rad hf Z q le),
      ← specialized σ a b (h.tape.radSG_iso q B le).monic iso.monic (h.rad hf W q le),
      ← Mor.push_sup, sx, Mor.push_top, iso.epic.range]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle.Seated
