module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Refrain
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ratio

/-! # Lane thinness -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category Preadditive


namespace BSD.P4
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth Wide Shore

namespace Rec

variable {R : P2.Realization}

lemma Light.basket {X Y : ℤ → Fog R} (hx : Light X) (hy : Light Y) :
    Light (fun i => (basket (X i) (Y i)).pt) := by
  simp only [basket_eq]
  exact ThinSeq.sigmaBool (X:=fun i b => (RCat.binPair (X i) (Y i) b).seq) hx hy

lemma Light.fog {X : ℤ → RCat R.W.tameA .L} (hx : Light X) :
    Light (fun i => (fog R).obj (X i)) :=
  ThinSeq.map (s:=mass) hx R.W.extend.obj fun _ _ =>
    ENNReal.ofReal_le_ofReal (by rw [← R.W.extend.map_id]; exact R.W.extend_rembed.rk_le (𝟙 _))

end Rec

open Rec
namespace Basin
variable (B : Basin) (Y : Primary)

lemma light_flats (t) {p} (h : Profile.Tidy p) :
    Light (flats (B.lane Y) t p).lane := by
  have hx := B.lane_lithe Y (.const _ t)
  have hm := (Sounder.log intParam).exp (h.height_poly Place.sizeR)
  apply Light.fog (X:=fun i => (B.lane Y i).pierY t (p i))
  exact (hx.Y (A:=fun i => (B.lane Y i).sea t) (s:=fun _ => sky)
    (.const ..) hm (fun _ => arch_mem)).thin_log

open RankCat

section
variable {C : Type*} [Category C] [Preadditive C] [RankCat C]
    {V : Type} [Nontrivial V] {v : V}

private lemma rank_retract {x y : C} {f : x ⟶ y} {g : y ⟶ x}
    (e : f ≫ g = 𝟙 _) :
    rk (𝟙 x) ≤ rk (𝟙 y) := by
  rw [← e]
  exact (rk_comp_le_left ..).trans (by simpa using rk_comp_le_right f (𝟙 y))

open XTide in
private lemma rank_layer (X : XTide v C) (P : Pack C) (s t : ℝ) :
    let a := max (X.X (min s t)).ceil (X.X t).ceil
    rk (𝟙 (X.layer P s t)) ≤
      rk (𝟙 (((X.X t).band v).B (-a) (-min (X.X t).floor a))) := by
  refine (rank_retract (X.berthSplitting P (min_le_right s t)).s_p).trans ?_
  have h := rank_retract (X.undetect (X.high_right (min s t) t) v).id
  erw [probeEnd, lower, toLow, berthPole, update_self_apply, deg_single,
    Finsupp.single_eq_same, sub_add_cancel] at h
  exact h

end

/-- Exponentially small ranks for integral cutoff layers: they split
off the berth sections, which detect on a short archimedean band. -/
lemma step_rank (s t : ℝ) :
    ∃ k : ℤ → ℝ, ExpLin (fun n : ℤ => ell n) k ∧
      ∃ δ > 0, ∀ n, rk (𝟙 ((B.lane Y n).step s t)) ≤
        k n * Real.exp (-δ * |(n:ℝ)|) := by
  have lo := B.lane_lithe Y (.const _ (min s t))
  have hi := B.lane_lithe Y (.const _ t)
  have a := lo.ceil.max hi.ceil
  have w := ((hi.floor.min a).neg.sub a.neg).max (.const _ 0)
  obtain ⟨k,hk,δ,hδ,u⟩ := hi.unit
  refine ⟨_, hk.mul w, _, hδ, fun n => ?_⟩
  refine (rank_layer (B.lane Y n).toXTide _ s t).trans ?_
  have z := u n arch 0
  erw [B.hub_unit] at z
  erw [B.hub_rank]
  rw [mul_right_comm (k n)]
  exact mul_le_mul_of_nonneg_right z (le_max_right ..)

lemma stack_rank (t : ℝ) :
    ∃ k : ℤ → ℝ, ExpLin (fun n : ℤ => ell n) k ∧
      ∃ δ > 0, ∀ n, rk (𝟙 (((B.refrain Y).raw.slot t).lane n)) ≤
        k n * Real.exp (-δ * |(n:ℝ)|) := by
  let L := B.refrain Y
  obtain ⟨k,hk,δ,hδ,h⟩ := B.step_rank Y L.raw.base t
  let b := rk (𝟙 ((L.raw.slot t).lane 0))
  refine ⟨_, ExpLin.ite (· = 0) (.const _ b) hk, _, hδ, fun n => ?_⟩
  split
  · subst n; simp; exact le_rfl
  · rename_i hn
    refine (rank_retract ((L.bolt.cell t n).fixed.snd_inr (L.bolt.dark hn))).trans ?_
    refine le_trans ?_ (h n)
    have h := B.R.W.extend_rembed.rk_le (𝟙 ((B.lane Y n).step L.raw.base t))
    erw [B.R.W.extend.map_id] at h
    exact h

lemma light_stack (t) : Light ((B.refrain Y).stack.slot t).lane := by
  obtain ⟨k,hk,δ,hδ,H⟩ := B.stack_rank Y t
  refine Slender.thin_log (.of_bound hk hδ (fun n h hh => ?_))
  erw [radiusRank_single, ite_eq_left (by simpa)]
  exact ENNReal.ofReal_le_ofReal ((H n).trans
    (le_mul_of_one_le_right ((rk_nonneg _).trans (H n)) (by linarith)))

lemma light_chime {p} (h : Profile.Tidy p) :
    Light ((B.refrain Y).chime p).lane :=
  Light.basket (B.light_flats Y _ h) (B.light_stack Y _)

end Basin
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
