module

public import OAI.NumberTheory.BSD.RADCOM.C04.Recovery.Petal
import OAI.NumberTheory.BSD.RADCOM.C03.Quotient.Cost
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Basic

/-!
# Generic petal properties

Unary price bound, regularity, maps, pair rule.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Coh

open Filter Topology

lemma Bundle.limit_qdeg {W : Coh} [W.Metric] {A} (h : W.Bundle A)
    {ι : Type*} {l : Filter ι} [l.NeBot] {x : ι → W.G.Cut} {f : ι → ℝ} {X c}
    (hx : Tendsto x l (𝓝 X)) (hf : Tendsto f l (𝓝 c))
    (hev : ∀ᶠ i in l, W.Reg A (x i) ∧ W.qdeg A (x i) ≤ f i) :
    W.Reg A X ∧ W.qdeg A X ≤ c := by
  have lim := hx.prodMk_nhds (hf.const_sub (W.d A))
  have z := (Metric.closed h).mem_of_tendsto lim (by
    filter_upwards [hev] with i hi
    exact ⟨hi.1, sub_le_comm.mp hi.2⟩)
  exact ⟨z.1, sub_le_comm.mp z.2⟩

end OAI.NumberTheory.BSD.RADCOM.Coh

namespace OAI.NumberTheory.BSD.RADCOM.C04.Recovery.Deck
open Sheet Sheet.Arr OAI.NumberTheory.HeckeWeil.AR Filter FA

variable {W : Coh} {E : Curve} {D : Deck W E} {Ps : GoodSet}
  {v : QRow ℕ} {P : E.Point KB} {B : Box}
  {C a β γ t u : ℝ}
  {d : ℝ}
open Topology

variable [W.Zonal]
attribute [local wt_fwd] Table.Thread.toStable Ordinary.rf

namespace Ordinary
variable (h : D.Ordinary Ps C v a)
include h

lemma petal_price (k : ℕ) (hP : P ∈ fieldLabels E k) (hd : 0 < d) (hd' : d < a)
    (B : Box) (w : ℝ) :
    W.Reg (D.fam.S B w) (D.petal Ps v P d B w) ∧
    W.qdeg (D.fam.S B w) (D.petal Ps v P d B w) ≤
      (D.slot B w).codim (D.petal Ps v P d B w) * unaryRate C k B w a (E.height P) := by
  have lab : P ∈ E.labels := ⟨k,hP⟩
  obtain he|pos := B.h_nonneg.eq_or_lt
  · have e : D.petal Ps v P d B w = (D.slot B w).full := by
      apply (Ob.codim_eq_zero_iff petal_le).mp
      rw [h.petal_codim lab, rank, Box.mass, ← he, zero_mul, mul_zero, zero_mul]
    rw [e, Ob.codim_full, zero_mul]
    exact ⟨(h.rf.bundle_S ..).reg_full, (W.qdeg_full _).le⟩
  have rate : HasRate (fun v => unaryRate C k B v a (E.height P)) B.avgNu := by
    intro u v
    unfold unaryRate boxRate
    ring
  rw [h.petal_codim lab]
  apply (h.rf.bundle_S ..).limit_qdeg (h.outer_limit lab hd.le B w)
    ((h.rib_rank_limit lab hd.le B w B.h_nonneg).mul_const _)
  filter_upwards [h.price k pos hP hd hd', eventually_gt_atTop 0] with β bd hp
  exact ⟨(h.rib_thread lab hp _ B).reg w,
    h.rib_bound lab hp (add_nonneg B.h_nonneg (mul_nonneg hp.le hd.le)) _ rate bd w⟩

lemma petal_reg (hP : P ∈ E.labels) (d : ℝ) (B : Box) (w : ℝ) :
    W.Reg (D.fam.S B w) (D.petal Ps v P d B w) := by
  rcases le_or_gt d 0 with le|hd
  · rw [h.petal_full hP le]
    exact (h.rf.bundle_S ..).reg_full
  rcases le_or_gt a d with le|hd'
  · rw [h.petal_bot hP le]
    exact (h.rf.bundle_S ..).reg_bot
  obtain ⟨k,hk⟩ := hP
  exact (h.petal_price k hk hd hd' B w).1

lemma layer (hP : P ∈ E.labels) (d : ℝ) (B : Box) (w : ℝ) :
    Tendsto (fun β => D.rib Ps v P β (β * max d 0) B w) atTop
      (𝓝 (D.petal Ps v P d B w)) := by
  rw [← petal_max]
  exact h.inner_limit hP (le_max_right ..) B w

lemma stable (hP : P ∈ E.labels) (d : ℝ) (B : Box) :
    (D.fam.slot B).Stable Ps (D.petal Ps v P d B) where
  reg := h.petal_reg hP d B
  map_eq {p} hp {u u'} le := by
    apply tendsto_nhds_unique_of_eventuallyEq
      ((Arr.continuous_map _).continuousAt.tendsto.comp (h.layer hP d B u))
      (h.layer hP d B u')
    filter_upwards [eventually_gt_atTop 0] with β hβ
    exact (h.rib_thread hP hβ _ B).map_eq hp le

lemma petal_res (hP : P ∈ E.labels) (d : ℝ) (B A : Box) (w : ℝ) :
    (W.η.arr (D.fam.res B A w)).map (D.petal Ps v P d B w) ≤ D.petal Ps v P d A w := by
  by_cases hab : A ≤ B
  · apply le_of_tendsto_of_tendsto
      ((Arr.continuous_map _).continuousAt.tendsto.comp (h.layer hP d B w))
      (h.layer hP d A w)
    filter_upwards [eventually_gt_atTop 0] with β hβ
    exact h.rib_res hP hβ _ hab w
  · rw [h.rf.res_zero hab, W.η.arr_zeroT, Ob.map_zero_arr]
    exact bot_le

lemma petal_res_eq (hP : P ∈ E.labels) (d : ℝ)
    {A} (hab : A ≤ B) (band : A.band = B.band) (w : ℝ) :
    (W.η.arr (D.fam.res B A w)).map (D.petal Ps v P d B w) = D.petal Ps v P d A w := by
  apply tendsto_nhds_unique_of_eventuallyEq
    ((Arr.continuous_map _).continuousAt.tendsto.comp (h.layer hP d B w))
    (h.layer hP d A w)
  filter_upwards [eventually_gt_atTop 0] with β hβ
  exact h.rib_res_eq hP hβ _ hab band w

lemma petal_rad (hP : P ∈ E.labels) (d : ℝ) (B : Box) (p : Nat.Primes) (u u' : ℝ) :
    (W.η.arr ((D.fam.slot B).rad p u u')).map (D.petal Ps v P d B u) ≤
      D.petal Ps v P d B u' := by
  by_cases hp : p ∈ Ps ∧ u ≤ u'
  · exact ((h.stable hP d B).map_eq hp.1 hp.2).le
  · rw [(h.rf.slot_laws B).rad_zero hp, W.η.arr_zeroT, Ob.map_zero_arr]
    exact bot_le

lemma petal_along {D' : Deck W E} {a' : ℝ}
    (h' : D'.Ordinary Ps C v a') {m} (hm : D.fam.IsHom D'.fam m)
    (al : D.Along v D' (fun w => m (.tape w))) (hP : P ∈ E.labels)
    (d : ℝ) (B : Box) (w : ℝ) :
    (W.η.arr (m (.slot B w))).map (D.petal Ps v P d B w) ≤ D'.petal Ps v P d B w := by
  apply le_of_tendsto_of_tendsto
    ((Arr.continuous_map _).continuousAt.tendsto.comp (h.layer hP d B w))
    (h'.layer hP d B w)
  filter_upwards [eventually_gt_atTop 0] with β hβ
  exact h.rib_along h' hm al hP hβ _ B w

end Ordinary

namespace Paired
variable {v' : QRow ℕ} {b : ℝ} (pair : D.Paired v v' a b)
  (h : D.Ordinary Ps C v a) (h' : D.Ordinary Ps C v' b)
  {Q : E.Point KB} {d' : ℝ}
  (hP : P ∈ E.labels) (hQ : Q ∈ E.labels) (hd : 0 ≤ d) (hd' : 0 ≤ d')
include pair h h' hP hQ hd hd'

lemma petal_add {n : ℤ} (hn : n = 1 ∨ n = -1) {c}
    (k : D.Ordinary Ps C (v + n • v') c) (B : Box) (w : ℝ) :
    D.petal Ps (v + n • v') (P + n • Q) (d + d') B w ≤
      D.petal Ps v P d B w ⊔ D.petal Ps v' Q d' B w := by
  have lab := E.labels.add_mem hP (E.labels.zsmul_mem hQ n)
  apply le_of_tendsto_of_tendsto (k.inner_limit lab (add_nonneg hd hd') B w)
    ((h.inner_limit hP hd B w).sup_nhds (h'.inner_limit hQ hd' B w))
  filter_upwards [eventually_gt_atTop 0] with β hβ
  apply (k.rib_thread lab hβ _ B).le k.rf
    ((h.rib_thread hP hβ _ B).sup h.rf (h'.rib_thread hQ hβ _ B)) _ w
  filter_upwards [pair.add (T := B.band.box (β*d)) (U := B.band.box (β*d'))
    (V := B.band.box (β * (d + d'))) hP hQ hβ rfl rfl (by
      rw [mul_add, Band.h_box_of_nonneg, Band.h_box_of_nonneg, Band.h_box_of_nonneg] <;>
        positivity) hn] with u e
  exact sup_le (le_sup_of_le_left le_sup_left) (e.trans (sup_le_sup le_sup_right le_sup_right))

lemma petal_lower (B : Box) (w : ℝ) :
    D.rank B * clip01 (d/a) * clip01 (d'/b) ≤
      (D.slot B w).codim (D.petal Ps v P d B w ⊔ D.petal Ps v' Q d' B w) := by
  apply ge_of_tendsto ((D.slot B w).continuous_codim.continuousAt.tendsto.comp
    ((h.outer_limit hP hd B w).sup_nhds (h'.outer_limit hQ hd' B w)))
  filter_upwards [eventually_gt_atTop 0] with β hβ
  have x := h.rib_thread hP hβ (B.h + β*d) B
  have y := h'.rib_thread hQ hβ (B.h + β*d') B
  obtain ⟨u,e,l⟩ := (((x.sup h.rf y).codim_eventually h.rf w).and
    (pair.lower (B := B) (T := roof B β d) (U := roof B β d') hP hQ hβ rfl rfl)).exists
  rw [h_roof B hβ hd, h_roof B hβ hd', add_sub_cancel_left, add_sub_cancel_left,
    mul_div_mul_left _ _ hβ.ne', mul_div_mul_left _ _ hβ.ne'] at l
  exact l.trans_eq e

end Paired
end OAI.NumberTheory.BSD.RADCOM.C04.Recovery.Deck
