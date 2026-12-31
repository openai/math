module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.ChamberDefs
public import OAI.NumberTheory.Langlands.BLine.Box.Trunk

/-! # Basic chamber estimates -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta

open ArithmeticGeometry.Langlands
open BLine Real Filter Topology

variable (p : ℕ) [Fact p.Prime]

lemma p_one : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
lemma p_pos : (0 : ℝ) < p := zero_lt_one.trans (p_one p)
lemma p_log_pos : 0 < log (p : ℝ) := log_pos (p_one p)

lemma minus_log_pRad (d : ℝ) : -log (pRad p d) = log p * d := by
  rw [pRad, log_rpow (p_pos p)]; ring

def rad (k : ℤ) : ℝ := pRad p ((p : ℝ)^k)

lemma norm_beta (k) : ‖beta p k‖ = rad p k := by simp [beta, rad]

lemma rad_pos (k) : 0 < rad p k := pRad_pos ..

lemma rad_lt (k) : rad p k < 1 :=
  (pRad_strictAnti p (zpow_pos (p_pos p) k)).trans_eq (pRad_zero p)

lemma rad_anti : StrictAnti (rad p) :=
  (pRad_strictAnti p).comp_strictMono (zpow_right_strictMono₀ (p_one p))

lemma minus_log_rad (k) : -log (rad p k) = w p k := minus_log_pRad ..

lemma w_pos (k) : 0 < w p k := mul_pos (p_log_pos _) (zpow_pos (p_pos _) k)

lemma w_mono : StrictMono (w p) := fun _ _ h ↦
  mul_lt_mul_of_pos_left (zpow_right_strictMono₀ (p_one p) h) (p_log_pos _)

lemma beta_mem (k) : beta p k ∈ unitBall (C p) := by
  rw [mem_unitBall, norm_beta]
  exact (rad_lt ..).le

open AG

lemma F_succ (k) (z : C p) : F p (k + 1) z = (F p k z)^p :=
  pfrobPow_succ p k z

lemma F_add (i j) (z : C p) : F p i (F p j z) = F p (i+j) z := by
  unfold F; rw [pfrobPow_add]; rfl

lemma F_zero (z : C p) : F p 0 z = z := by simp [F]

lemma F_neg (i) (z : C p) : F p (-i) (F p i z) = z := by rw [F_add, neg_add_cancel, F_zero]

lemma norm_F (k) (z : C p) : ‖F p k z‖ = ‖z‖ ^ ((p : ℝ)^k) := by
  induction k using Int.induction_on with
  | zero => rw [F_zero, zpow_zero, Real.rpow_one]
  | succ k ih =>
    rw [F_succ, norm_pow, ih, ← Real.rpow_mul_natCast (norm_nonneg _),
        zpow_add_one₀ (p_pos p).ne']
  | pred k ih =>
    apply (pow_left_inj₀ (norm_nonneg _) (by positivity) (Fact.out : p.Prime).ne_zero).mp
    rw [← norm_pow, ← F_succ, ← Real.rpow_mul_natCast (norm_nonneg _),
      ← zpow_add_one₀ (p_pos p).ne', sub_add_cancel, ih]

lemma dist_F (k) (z z' : C p) : dist (F p k z) (F p k z') = (dist z z') ^ ((p : ℝ)^k) := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, norm_F]

lemma beta_succ (k) : beta p (k+1) = (beta p k)^p := by
  ext n
  simp only [beta, Tilt.val_scale, Tilt.val_pow, ← map_pow, ← QpBar.scale_mul_nat]
  rw [zpow_add_one₀ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)]
  congr 2; ring

lemma F_beta_zero (k) : F p k (beta p 0) = beta p k := by
  induction k using Int.induction_on with
  | zero => rw [F_zero]
  | succ k ih => rw [F_succ, ih, beta_succ]
  | pred k ih =>
    apply (pfrobEquiv (C p) p).injective
    change (_ : C p) ^ p = (_ : C p) ^ p
    rw [← F_succ, ← beta_succ, sub_add_cancel, ih]

lemma Stone.standard_fleck (k) : (Stone.standard p).fleck k = beta p k := F_beta_zero ..

variable {p}

lemma Stone.norm_fleck (s : Stone p) (k) : ‖s.fleck k‖ = rad p k := by
  rw [Stone.fleck, norm_F, ← Tilt.norm_sharp, s.2, ← sharp_beta_zero, Tilt.norm_sharp,
    ← norm_F, F_beta_zero, norm_beta]

lemma Stone.fleck_lt (s : Stone p) (k) : ‖s.fleck k‖ < 1 := (s.norm_fleck k).trans_lt (rad_lt ..)

variable (a : Params p)

lemma Params.norm_center : ‖a.center‖ = rad p a.j := a.stone.norm_fleck _

namespace Params

section
omit [Fact p.Prime]

lemma mpos : 0 < a.m := a.ne.card_pos

lemma mpos' : (0 : ℝ) < a.m := by exact_mod_cast a.mpos

lemma one_le_m : (1 : ℝ) ≤ a.m := by exact_mod_cast a.mpos

instance : Nonempty a.K := a.ne.coe_sort

lemma d_lt' : (a.d : ℝ) < (p : ℝ)^a.j := by
  simpa using Rat.cast_lt (K := ℝ) |>.mpr a.d_lt

end

def dval : ℝ := log p * a.d

lemma dval_pos : 0 < a.dval := mul_pos (p_log_pos _) (by exact_mod_cast a.d_pos)

lemma dval_lt : a.dval < w p a.j :=
  mul_lt_mul_of_pos_left a.d_lt' (p_log_pos _)

lemma center_inner : rad p a.j < pRad p a.d :=
  (pRad_strictAnti p) a.d_lt'

lemma outer_lt : pRad p a.d < 1 :=
  ((pRad_strictAnti p) (show (0 : ℝ) < a.d by exact_mod_cast a.d_pos)).trans_eq (pRad_zero p)

lemma inner (k : a.K) : rad p k < rad p a.j :=
  rad_anti p (a.jump _ k.property)

lemma inner' (k : a.K) : rad p k < pRad p a.d :=
  (a.inner k).trans a.center_inner

lemma center_pos : 0 < a.centerHeight :=
  mul_pos (mul_pos a.b_pos a.mpos') (sub_pos.mpr a.dval_lt)

lemma level_pos (k) : 0 < a.level k :=
  mul_pos (mul_pos a.b_pos a.mpos') (w_pos ..)

lemma center_lt : a.centerHeight < a.level a.j :=
  mul_lt_mul_of_pos_left (sub_lt_self _ a.dval_pos) (mul_pos a.b_pos a.mpos')

lemma level_mono : StrictMono a.level := fun _ _ h ↦
  mul_lt_mul_of_pos_left (w_mono p h) (mul_pos a.b_pos a.mpos')

omit [Fact p.Prime] in
lemma inner_le_peak (k) (hk : k ∈ a.K) : 30 * a.level k ≤ a.peak :=
  mul_le_mul_of_nonneg_left (Finset.le_sup' a.level hk) (by norm_num)

lemma peak_pos : 0 < a.peak := by
  obtain ⟨k, hk⟩ := a.ne
  exact (mul_pos (by norm_num) (a.level_pos _)).trans_le (a.inner_le_peak _ hk)

omit [Fact p.Prime] in
lemma level_eq (k) : a.level k = a.b * log p * (a.depth k : ℝ) := by
  simp only [level, w, depth]
  push_cast; ring

lemma depth_pos (k) : 0 < a.depth k :=
  mul_pos (by exact_mod_cast a.mpos)
    (zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _)

end Params

variable {a} (D : Chamber a)
namespace Chamber

lemma bd_nonneg (v) (hv : v ∈ D.box.bd) : 0 ≤ extend D.H v := by
  by_cases h : v = D.box.outer.g
  · rw [h, D.outer_H]
  exact (a.level_pos _).le.trans (D.levels v hv h).1

lemma bd_peak (v) (hv : v ∈ D.box.bd) : extend D.H v ≤ a.peak := by
  by_cases h : v = D.box.outer.g
  · rw [h, D.outer_H]
    exact a.peak_pos.le
  exact (D.levels v hv h).2.trans (a.inner_le_peak _ (D.k_mem v hv h))

lemma collar {v} (hv : v ∈ D.box.bd) (hi : v ≠ D.box.outer.g) :
    ∀ᶠ z in v.cn, dist z (D.sample v) < D.r v :=
  ((continuous_eval (D.sample v)).continuousAt.tendsto.comp (tendsto_pt_cn v)).eventually
    (gt_mem_nhds (D.small v hv hi))

lemma small_self {v} (hv : v ∈ D.box.bd) (hi : v ≠ D.box.outer.g) :
    dist (D.sample v) (D.sample v) < D.r v := by
  rw [dist_self]
  exact (v.nonneg _).trans_lt (D.small _ hv hi)

lemma sample_norm {v} (hv : v ∈ D.box.bd) : ‖D.sample v‖ < pRad p a.d := by
  by_cases h : v = D.box.outer.g
  · rw [h, D.sample_outer, a.norm_center]
    exact a.center_inner
  exact D.norm_inner v hv h _ (D.small_self hv h)

lemma eval_le {x} (hx : x ∈ D.box.set) : x 0 ≤ pRad p a.d := by
  rw [← D.outer_r, ← D.outer_c]
  exact hx.1

lemma eval_lt {x} (hx : x ∈ D.box.trunk) : x 0 < pRad p a.d := by
  rw [← D.outer_r, ← D.outer_c]
  exact hx.1

lemma cn_outer {r} (hr : pRad p a.d < r) {x} (hx : x ∈ D.box.set) :
    ∀ᶠ z in x.cn, ‖z‖ < r := by
  filter_upwards [((continuous_eval (0 : C p)).continuousAt.tendsto.comp (tendsto_pt_cn x)).eventually
    (gt_mem_nhds ((D.eval_le hx).trans_lt hr))] with z hz
  simpa [pt_apply] using hz

lemma cn_trunk {x} (hx : x ∈ D.box.trunk) :
    ∀ᶠ z in x.cn, ‖z‖ < pRad p a.d := by
  filter_upwards [((continuous_eval (0 : C p)).continuousAt.tendsto.comp (tendsto_pt_cn x)).eventually
    (gt_mem_nhds (D.eval_lt hx))] with z hz
  simpa [pt_apply] using hz

variable [IsAlgClosed (C p)]

lemma nonneg {x} (hx : x ∈ D.box.set) : 0 ≤ extend D.H x := by
  rw [← extend_const 0 x]
  exact (harmOn_const _).box_le D.harm (by simpa only [extend_const] using D.bd_nonneg) _ hx

lemma le_peak {x} (hx : x ∈ D.box.set) : extend D.H x ≤ a.peak :=
  D.harm.box_max D.bd_peak _ hx

include D in
lemma center_le_peak : a.centerHeight ≤ a.peak := by
  have h := D.box.trunk_subset D.center_mem
  rw [← D.center_H, ← (D.harm _ h).extend_pt]
  exact D.le_peak h

lemma tendsto {x} (hx : x ∈ D.box.set) : Tendsto D.H x.cn (𝓝 (extend D.H x)) :=
  (D.harm _ hx).tendsto

lemma heights {z} (hz : pt z ∈ D.box.trunk) : D.H z ∈ Set.Ioc 0 a.peak := by
  have h := D.box.trunk_subset hz
  rw [← (D.harm _ h).extend_pt]
  exact ⟨D.pos _ hz, D.le_peak h⟩

end Chamber
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta
