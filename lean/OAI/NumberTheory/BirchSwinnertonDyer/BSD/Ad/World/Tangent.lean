module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.IIDTiny
public import OAI.NumberTheory.BirchSwinnertonDyer.Tx
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Dance.Tactic.Tactic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Core.Core

/-!
# Stabilized tangent pseudo-distance

At an anchor `t`, take tangent pseudo-distances **before** stabilization, then
the ultralimit. Consequently compatible with reindexes, pairing and the
twin-hole kernel estimate; does not require any uniformity of tiny radial
scales. This lets the local twin-hole estimate propagate agreement with an
anchor along grid paths (Ad G.8 and H.5).
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World

open H.Row CAT _root_.Filter Filter Topology

variable {S : World} {A B : Slot} [Live A] [Live B] (t : ℝ)

namespace Layout
variable (w v : S.Layout)

/-- scaled tangent pseudo-distance at the literal anchor -/
@[expose] def shotTd (a b : w.Shot A) (n : ℕ) : ℝ :=
  S.μ * tx (S.foot A n t ⊗ₛ w.seat n) (a n) (b n)

private theorem tx_perm (r : Reindex A B) (o x y : Core S.e A) :
    tx (r ◂ₛ o) (r ◂ₛ x) (r ◂ₛ y) = tx o x y :=
  tx_preserve _ (Core.dist_perm _) ..

private theorem shotTd_pad (a b : w.Shot A) :
    (w.pair v).shotTd t (w.pad v a) (w.pad v b) = w.shotTd t a b := by
  funext n
  simp only [pair, pad, shotTd]
  rw [← Core.ten_assoc, tx_perm]
  rw [tx_preserve (fun x => (x : Core S.e _) ⊗ₛ v.seat n) (fun _ _ => Core.dist_ten_right ..)]

private theorem shotTd_pad' (a b : v.Shot A) :
    (w.pair v).shotTd t (w.pad' v a) (w.pad' v b) = v.shotTd t a b := by
  rw [← shotTd_pad t v w]
  funext n
  simp only [pad', shotTd, pair]
  rw [← tx_perm ((Reindex.refl A).mul (.swap _ _)) (S.foot A _ _ ⊗ₛ (v.seat _ ⊗ₛ w.seat _)),
    Core.perm_mul, Core.ten_swap, Core.perm_refl]

private theorem shotTd_perm (a b : w.Shot A) (r : Reindex A B) :
    w.shotTd t (fun n => r.mul (.refl _) ◂ₛ a n) (fun n => r.mul (.refl _) ◂ₛ b n) =
      w.shotTd t a b := by
  funext n
  unfold shotTd
  rw [← tx_perm (r.mul (.refl _)) (S.foot A _ _ ⊗ₛ _), Core.perm_mul, Core.perm_refl, perm_foot]

private theorem shotTd_pairs (ha : S.a.Rated A) (hb : S.a.Rated B)
    (a a' : w.Shot A) (b b' : v.Shot B) (n : ℕ) :
    (w.pair v).shotTd t (w.pairs v a b) (w.pairs v a' b') n ^ 2 =
      w.shotTd t a a' n ^ 2 + v.shotTd t b b' n ^ 2 := by
  have h : braid _ _ _ _ ◂ₛ ((S.foot A n t ⊗ₛ w.seat n) ⊗ₛ (S.foot B n t ⊗ₛ v.seat n)) =
      S.foot (A * B) n t ⊗ₛ (w.seat n ⊗ₛ v.seat n) := by
    rw [← ten_foot _ ha hb]
    dance
    intros; rfl
  simp only [pair, pairs, shotTd, ← h, tx_perm]
  rw [mul_pow, mul_pow, mul_pow, tx_pair_sq _ Core.dist_sq_ten, mul_add]

private theorem shotTd_close {x y : S.Space A} {a a' b b' : w.Shot A}
    (ha : x.Rep w a) (hb : y.Rep w b) (ha' : x.Rep w a') (hb' : y.Rep w b') :
    Tendsto (fun n => dist (w.shotTd t a b n) (w.shotTd t a' b' n)) deep (𝓝 0) := by
  have h := (((ha.close_iff _).mpr ha').add ((hb.close_iff _).mpr hb')).const_mul S.μ
  rw [add_zero, mul_zero] at h
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) h
  rw [shotTd, shotTd, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos S.μ_pos]
  exact mul_le_mul_of_nonneg_left (abs_tx_sub_le ..) S.μ_pos.le

end Layout

namespace Neb

theorem td_exists (x y : S.Port A) :
    ∃ d : ℝ, ∀ {w a b}, x.val.Rep w a → y.val.Rep w b →
      Tendsto (w.shotTd t a b) deep (𝓝 d) := by
  obtain ⟨w,a,b,ha,hb⟩ := Space.common₂ x.val y.val
  have hm : ∀ᶠ n in deep, w.shotTd t a b n ∈ Set.Icc 0 (dist x y + 1) := by
    filter_upwards [(ha.dist_lim hb).eventually (ge_mem_nhds (lt_add_one _))] with n hn
    exact ⟨mul_nonneg S.μ_pos.le (tx_nonneg ..), le_trans
      (mul_le_mul_of_nonneg_left (tx_le_dist ..) S.μ_pos.le) hn⟩
  obtain ⟨d,_,hd⟩ := isCompact_Icc.ultrafilter_le_nhds (deep.map (w.shotTd t a b))
    (le_principal_iff.mpr (show Set.Icc 0 (dist x y + 1) ∈ _ from hm))
  refine ⟨d, fun {v a' b'} ha' hb' => ?_⟩
  change Tendsto (w.shotTd t a b) deep (𝓝 d) at hd
  rw [← Layout.shotTd_pad _ _ v] at hd
  rw [← Layout.shotTd_pad' _ w]
  exact hd.congr_dist (Layout.shotTd_close _ _ (ha.pad _) (hb.pad _) (ha'.pad' _) (hb'.pad' _))

def td (x y : S.Port A) : ℝ := (td_exists t x y).choose

theorem td_lim {x y : S.Port A} {w a b} (ha : x.val.Rep w a) (hb : y.val.Rep w b) :
    Tendsto (w.shotTd t a b) deep (𝓝 (td t x y)) :=
  (td_exists t x y).choose_spec ha hb

theorem td_nonneg (x y : S.Port A) : 0 ≤ td t x y := by
  obtain ⟨w,a,b,ha,hb⟩ := Space.common₂ x.val y.val
  exact ge_of_tendsto' (td_lim t ha hb) fun _ => mul_nonneg S.μ_pos.le (tx_nonneg ..)

theorem td_le (x y : S.Port A) : td t x y ≤ dist x y := by
  obtain ⟨w,a,b,ha,hb⟩ := Space.common₂ x.val y.val
  exact le_of_tendsto_of_tendsto' (td_lim t ha hb) (ha.dist_lim hb) fun _ =>
    mul_le_mul_of_nonneg_left (tx_le_dist ..) S.μ_pos.le

theorem td_comm (x y : S.Port A) : td t x y = td t y x := by
  obtain ⟨w,a,b,ha,hb⟩ := Space.common₂ x.val y.val
  apply tendsto_nhds_unique (td_lim t ha hb)
  refine (td_lim t hb ha).congr ?_
  exact fun _ => congrArg (S.μ * ·) (tx_comm ..)

theorem td_triangle (x y z : S.Port A) : td t x z ≤ td t x y + td t y z := by
  obtain ⟨w,a,b,c,ha,hb,hc⟩ := Space.common₃ x.val y.val z.val
  refine le_of_tendsto_of_tendsto' (td_lim t ha hc) ((td_lim t ha hb).add (td_lim t hb hc)) ?_
  intro n
  simp only [Layout.shotTd, ← mul_add]
  exact mul_le_mul_of_nonneg_left (tx_triangle ..) S.μ_pos.le

theorem td_pole (x : S.Port A) :
    td t x (S.pole A t) = dist x (S.pole A t) := by
  obtain ⟨w,a,ha⟩ := x.val.represented
  have hb : (S.pole A t).val.Rep w (fun n => S.foot A n t ⊗ₛ w.seat n) := by
    rw [val_pole, mast_eq]
    exact S.bare_rep ..
  apply tendsto_nhds_unique (td_lim t ha hb)
  refine (ha.dist_lim hb).congr ?_
  simp [Layout.shotTd]

theorem td_spin (r : Reindex A B) (x y : S.Port A) :
    td t (x.spin r) (y.spin r) = td t x y := by
  obtain ⟨w,a,b,ha,hb⟩ := Space.common₂ x.val y.val
  have ha' := ha.perm r
  have hb' := hb.perm r
  rw [← val_spin] at ha' hb'
  apply tendsto_nhds_unique (td_lim t ha' hb')
  rw [Layout.shotTd_perm]
  exact td_lim t ha hb

theorem td_sq_merge (hA : S.a.Rated A) (hB : S.a.Rated B)
    (x : S.Port A) (y : S.Port B) (x' : S.Port A) (y' : S.Port B) :
    td t (x.merge hA hB y) (x'.merge hA hB y') ^ 2 = td t x x' ^ 2 + td t y y' ^ 2 := by
  obtain ⟨w,a,a',ha,ha'⟩ := Space.common₂ x.val x'.val
  obtain ⟨v,b,b',hb,hb'⟩ := Space.common₂ y.val y'.val
  have h := ha.ten hb
  have h' := ha'.ten hb'
  rw [← val_merge hA hB] at h h'
  apply tendsto_nhds_unique ((td_lim t h h').pow 2)
  refine (((td_lim t ha ha').pow 2).add ((td_lim t hb hb').pow 2)).congr ?_
  exact fun n => (Layout.shotTd_pairs t _ _ hA hB ..).symm

end Neb

namespace Sky

variable {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]

/-- Tangent pseudo-distance at the beacon `t` after stabilization. -/
def td (x y : S.Sky X) : ℝ := Neb.td t x.neb y.neb

theorem td_neb (x y : S.Sky X) : Neb.td t x.neb y.neb = td t x y := by rfl

theorem td_nonneg (x y : S.Sky X) : 0 ≤ td t x y := Neb.td_nonneg ..

theorem td_le (x y : S.Sky X) : td t x y ≤ dist x y := by
  rw [← dist_neb]
  exact Neb.td_le ..

@[simp] theorem td_self (x : S.Sky X) : td t x x = 0 :=
  le_antisymm (by simpa using td_le t x x) (td_nonneg ..)

theorem td_comm (x y : S.Sky X) : td t x y = td t y x := Neb.td_comm ..

theorem td_triangle (x y z : S.Sky X) : td t x z ≤ td t x y + td t y z :=
  Neb.td_triangle ..

@[simp] theorem td_beacon_right (x : S.Sky X) :
    td t x (S.beacon X t) = dist x (S.beacon X t) := by
  rw [← td_neb, ← dist_neb, neb_beacon]
  exact Neb.td_pole ..

@[simp] theorem td_beacon_left (x : S.Sky X) :
    td t (S.beacon X t) x = dist (S.beacon X t) x := by
  rw [td_comm, td_beacon_right, dist_comm]

theorem beacon_le_td (x y : S.Sky X) :
    |dist x (S.beacon X t) - dist y (S.beacon X t)| ≤ td t x y := by
  rw [← td_beacon_right, ← td_beacon_right]
  refine abs_le.mpr ⟨?_, sub_le_iff_le_add.mpr (td_triangle ..)⟩
  rw [td_comm _ x y, neg_le, neg_sub]
  exact sub_le_iff_le_add.mpr (td_triangle ..)

@[simp] theorem td_perm (e : X ≃ Y) (x y : S.Sky X) :
    td t (e ◂ₛ x) (e ◂ₛ y) = td t x y := by
  rw [← td_neb, ← td_neb, neb_perm, neb_perm, Neb.td_spin]

theorem td_congr (e : X ≃ Y) {x x' : S.Sky X} {y y' : S.Sky Y}
    (h : e ◂ₛ x = y) (h' : e ◂ₛ x' = y') :
    td t x x' = td t y y' := by
  rw [← h, ← h', td_perm]

variable (x : S.Sky X) (y : S.Sky Y)

theorem td_sq_ten (x' : S.Sky X) (y' : S.Sky Y) :
    td t (x ⊗ₛ y) (x' ⊗ₛ y') ^ 2 = td t x x' ^ 2 + td t y y' ^ 2 := by
  simp only [td, neb_ten, Neb.pairUp, Neb.td_spin, Neb.td_sq_merge]

@[simp] theorem td_ten_right (x' : S.Sky X) :
    td t (x ⊗ₛ y) (x' ⊗ₛ y) = td t x x' := by
  apply (sq_eq_sq₀ (td_nonneg ..) (td_nonneg ..)).mp
  simp [td_sq_ten]

@[simp] theorem td_ten_left (y' : S.Sky Y) :
    td t (x ⊗ₛ y) (x ⊗ₛ y') = td t y y' := by
  apply (sq_eq_sq₀ (td_nonneg ..) (td_nonneg ..)).mp
  simp [td_sq_ten]

end Sky
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World
