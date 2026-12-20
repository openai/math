module
public import OAI.NumberTheory.BSD.RADCOM.C02.Sync.Sky
public import OAI.NumberTheory.BSD.RADCOM.C02.Sync.Song
public import OAI.NumberTheory.BSD.RADCOM.C02.Sync.Passage
import OAI.NumberTheory.HeckeWeil.AR.Charge

/-!
# Vocal rooms, as singers; representation in a sky

Pairing at infinity is recovered by letting time go to infinity on
the point argument of the ray-vs-point pairing. An embedding in a
sky specializes by time one; it admits a passage at infinity.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C02.Sync

open OAI.NumberTheory.HeckeWeil AR G Filter
open scoped Topology

variable {F : Frame} [Copies F] {A : F} {S : Signals F}

/-- Good room for performance. -/
structure Vocal (r : Room S) : Prop where
  ray {A : F} (x : S.Var A) : IsRay (r.play x)
  zero {A : F} (x : S.Var A) : r.play x 0 = 0
  tight {A : F} (x : S.Var A) : Tight (r.play x 1)
  center {A : F} (x : S.Var A) : Center (dev (r.play x 1))

/-- Singer from sky of a room. -/
@[instance_reducible]
def singer (r : Room S) : Singer S where
  W := sky r.W
  v x := heading (r.play x)

/-- Interpretation of signals in the sky. -/
abbrev lead (r : Room S) : Voice S (sky r.W) := (singer r).v

variable {r : Room S}

namespace Vocal

lemma at_lead (hr : Vocal r) (x : S.Var A) {t : ℝ} (ht : 0 ≤ t) :
    atTime t (lead r x) = r.play x t :=
  heading_apply (hr.ray x) (hr.zero x) ht

lemma tight_lead (hr : Vocal r) (x : S.Var A) : Tight (lead r x) := by
  apply (Tits.tight_iff _).mpr
  change Tight (atTime 1 _)
  rw [hr.at_lead _ zero_le_one]
  exact hr.tight x


lemma center_lead (hr : Vocal r) (x : S.Var A) : Center (dev (lead r x)) := by
  rw [sky_center, dev, atTime_shift, max_eq_left zero_le_one,
    one_mul, sky_len, hr.at_lead _ zero_le_one]
  exact hr.center x

end Vocal

variable {W : Web F} [Lat W]

lemma atTime_cue [Blocks W] (m : Cue A) {t : ℝ} (ht : 0 ≤ t) :
    atTime t (m.run (sky W) 1) = m.run W t := by
  induction m <;> simp [Cue.run, anchor, atTime_shift, atTime_zero,
    atTime_act, atTime_ten, atTime_stack, atTime_mix, *]

lemma Vocal.at_note (hr : Vocal r) (z : Broadcast S A) {t : ℝ} (ht : 0 ≤ t) :
    atTime t (note (lead r) z) = z.run r.play t := by
  induction z with
  | cue m => exact atTime_cue m ht
  | ten => rw [note, Broadcast.run, atTime_ten]; congr 1
  | var x s hs =>
    rw [note, Broadcast.run, atTime_dil hs.le, mul_comm, hr.at_lead x (by positivity)]

lemma ray_pair_congr {X : Type*} [Cat X] {f g : ℝ → X}
    (e : ∀ t, 0 ≤ t → f t = g t) (x : X) : rayPair f x = rayPair g x := by
  unfold rayPair limUnder
  congr 1
  refine Filter.map_congr ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t h
  rw [e t h]

omit [Copies F] in
private lemma sky_pair (x y : sky W A) :
    Tendsto (fun t => charge (atTime 1) x (atTime t y) / t) atTop (𝓝 (pair x y)) := by
  have s (w : sky W A) : Tendsto (fun t => size (atTime t w) / t) atTop (𝓝 (size w)) :=
    (seen w).dist (seen 0)
  have hi : Tendsto (fun t => pair (atTime t x) (atTime t y) / t^2) atTop (𝓝 (pair x y)) := by
    unfold pair
    refine (((((s x).pow 2).add ((s y).pow 2)).sub
      (((seen x).dist (seen y)).pow 2)).div_const _).congr ?_
    intro
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hi ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t h
    rw [le_div_iff₀' h]
    simpa only [pair_dil_right h.le, atTime_dil h.le, mul_one] using
      sky_solar.pair_le_charge x (dil t y)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t h
    rw [sq, ← div_div, div_le_div_iff_of_pos_right h, le_div_iff₀' h]
    simpa only [sky_solar.charge_dil h.le, atTime_dil h.le, mul_one] using
      sky_solar.charge_le_pair (dil t x) (atTime t y)

lemma Vocal.pair (hr : Vocal r) (z : Broadcast S A) (m : Cue A) :
    Tendsto (fun t => r.pairing z m t / t) atTop
      (𝓝 (pair (note (lead r) z) (m.run (sky r.W) 1))) := by
  refine (sky_pair ..).congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  rw [atTime_cue _ ht, Room.pairing, charge]
  congr 1
  refine ray_pair_congr (fun s hs => ?_) _
  rw [atTime_dil hs, mul_one, hr.at_note _ hs]


/-- A realization in the sky of a room. -/
structure Stave (s : Singer S) (r : Room S) where
  vocal : Vocal r
  e : Emb s.W (sky r.W)
  law : Law e
  var {A : F} (x : S.Var A) : e (s.v x) = lead r x

namespace Stave

variable {s : Singer S} (d : Stave s r)

/-- Specialization at time one. -/
def R (x : s.W A) : r.W A := atTime 1 (d.e x)

lemma solar : AxialSolar (d.R (A:=A)) where
  size x := (sky_size _).symm.trans (d.e.size_map _)
  dist_le x y := (sky_solar.dist_le ..).trans_eq (d.e.dist ..)
  shift x t := by rw [R, d.law.shift, sky_solar.shift, R]

lemma center (x : s.W A) : Center x ↔ Center (d.R x) :=
  (d.e.center x).symm.trans (sky_center _)

lemma R_dil (x : s.W A) {t : ℝ} (ht : 0 ≤ t) : d.R (dil t x) = atTime t (d.e x) := by
  rw [R, d.e.dil, atTime_dil ht, mul_one]

lemma R_var (x : S.Var A) {t : ℝ} (ht : 0 ≤ t) :
    d.R (dil t (s.v x)) = r.play x t := by
  rw [d.R_dil _ ht, d.var, d.vocal.at_lead _ ht]

include d in
lemma pair (z : Broadcast S A) (m : Cue A) :
    Tendsto (fun t => r.pairing z m t / t) atTop
      (𝓝 (pair (note s.v z) (m.run s.W 1))) := by
  rw [← d.e.pair_map, d.law.note_eq d.var, d.law.cue]
  exact d.vocal.pair z m

lemma charge (z : Broadcast S A) (m : Cue A) :
    charge d.R (note s.v z) (d.R (m.run s.W 1)) = r.pairing z m 1 := by
  have h : d.R (m.run s.W 1) = m.run r.W 1 := by
    rw [R, d.law.cue, atTime_cue _ zero_le_one]
  rw [h]
  refine ray_pair_congr (fun t ht => ?_) _
  rw [d.R_dil _ ht, d.law.note_eq d.var, d.vocal.at_note _ ht]

/-- Passage at infinity. -/
def passage : Passage (fun _ => r.W) s.W (fun t => t) where
  filter := atTop
  positive := eventually_gt_atTop _
  Read f a := Tendsto f atTop (𝓝 a)
  const _ := tendsto_const_nhds
  add' := Tendsto.add
  mul' c h := h.const_mul c
  le' := le_of_tendsto_of_tendsto
  Rel f x := Sees f (d.e x)
  total x := ⟨_, seen (d.e x)⟩
  cong hx e := hx.of_near (tendsto_const_nhds.congr' (by
    filter_upwards [e] with t h
    simp [h]))
  len' hx := by rw [← d.law.len]; exact hx.len
  dist' hx hy := by rw [← d.e.dist]; exact (hx.dist hy).pow 2
  zero := by intro A; rw [d.e.zero]; exact seen (0 : sky r.W A)
  shift' _ hx := by rw [d.law.shift]; exact hx.shift _
  act' _ hx := by rw [d.e.act]; exact hx.act _
  ten' hx hy := by rw [d.e.ten]; exact hx.ten hy
  inf' hx hy := by rw [d.law.inf]; exact hx.inf hy
  sup' hx hy := by rw [d.law.sup]; exact hx.sup hy
  stack I := by intros _ _ _ h; rw [d.law.stack]; exact sees_stack I h
  mix' I := by intros _ _ _ _ h; rw [d.law.mix]; exact h.mix I _

lemma rel_dil (x : S.Var A) {t : ℝ} (ht : 0 ≤ t) :
    d.passage.Rel (fun u => r.play x (u*t)) (dil t (s.v x)) := by
  refine d.passage.cong (seen (d.e _)) ?_
  filter_upwards [d.passage.positive] with u hu
  rw [d.e.dil, d.var, atTime_dil ht, mul_comm, d.vocal.at_lead _ (mul_nonneg hu.le ht)]

lemma rel (x : S.Var A) : d.passage.Rel (r.play x) (s.v x) := by
  simpa using d.rel_dil x zero_le_one

end Stave
end OAI.NumberTheory.BSD.RADCOM.C02.Sync
