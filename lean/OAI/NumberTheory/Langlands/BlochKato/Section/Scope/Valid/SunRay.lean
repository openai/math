module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Scope.SunAPI
public import OAI.NumberTheory.Langlands.Prism.PrismLayer
public import OAI.NumberTheory.Langlands.PrismScore
import OAI.NumberTheory.Langlands.TitsMap
import OAI.NumberTheory.Langlands.RadialEnd
import OAI.NumberTheory.Langlands.IsSolarOps
import OAI.Geometry.Langlands.BTDilations
public import OAI.NumberTheory.Langlands.BlochKato.Section.Scope.Valid.StripTest

/-!
# Solar map and rays
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

namespace Scope.Valid

open Geometry.Langlands

open _root_.Filter Topology

variable {L W : Type} [CompleteLattice L] [Ranked L] [CutOK L] [Lattice W]
  [RoomAPI] {R : Scope L W} (h : R.Valid)

include h

theorem sends (x : Score2 L) : h.prism.Sends x (R.sun x) := by
  rw [← h.send_prism]
  exact h.prism.sends x.l2

theorem solar : IsSolar 0 0 R.sun := by
  rw [← show (fun x : Score2 L => h.prism.send x) = R.sun from funext h.send_prism]
  exact h.prism.isSolar

theorem sun_add (x : Score2 L) (t) : R.sun (x.addConst t) = shift (R.sun x) t :=
  h.solar.map_shift ..

theorem sun_norm (x) : dist (R.sun x) 0 = dist x 0 := by
  rw [dist_eq_d₂, dist_eq_d₂, h.solar.norm]

theorem sun_dist (x y) : dist (R.sun x) (R.sun y) ≤ dist x y := by
  rw [dist_eq_d₂, dist_eq_d₂]
  exact h.solar.d₂_le ..

theorem sun_rk (x) : rk (R.sun x) = x.mean := by
  have z : rk (0 : Score2 L) = 0 := by simp [Score2.rk_eq]
  simpa only [h.rk_zero, z, sub_zero, Score2.rk_eq] using h.solar.rk_sub x

-- Same metric argument as in ../../../Shade/Interaction.
theorem dir_ray (x : Score2 L) :
    ∀ t, (R.dir x).ray 0 t = R.sun (dilate t x) := by
  let g t := R.sun (dilate t x)
  have geo : IsGeoRay g := by
    refine IsGeoRay.of_dist (dist x 0) fun s t hs ht =>
      le_antisymm ((h.sun_dist ..).trans_eq (dist_dilate_dilate x hs ht)) ?_
    simpa only [g, h.sun_norm, dist_dilate_zero x hs, dist_dilate_zero x ht, ← sub_mul,
      abs_mul, abs_of_nonneg dist_nonneg] using abs_dist_sub_le (g s) (g t) 0
  exact Classical.epsilon_spec (p := fun ξ : Tits R.Room => ∀ t, ξ.ray 0 t = g t)
    ⟨titsEnd g, fun t => by
      rcases le_total 0 t with ht | ht
      · rw [← show g 0 = 0 by simp [g, h.solar.base]]
        exact geo.titsEnd_ray ht
      · dsimp only [g]
        rw [Tits.ray_nonpos _ _ ht, ← radialEnd_ray_zero, Tits.ray_nonpos _ _ ht, h.solar.base]⟩

theorem dir_norm (x) : dist (R.dir x) 0 = dist x 0 := by
  have e := (R.dir x).dist_ray 0 zero_le_one le_rfl
  simpa [h.dir_ray, h.sun_norm, h.solar.base] using e.symm

theorem dir_dist (x y) : dist (R.dir x) (R.dir y) ≤ dist x y := by
  apply le_of_tendsto (Tits.tendsto_ratio _ _ 0 0)
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [h.dir_ray, h.dir_ray, div_le_iff₀' ht]
  exact (h.sun_dist ..).trans_eq (dist_dilate _ _ ht.le)

theorem J_eq (x p) : R.J x p = -(R.dir x).busemann 0 p := by
  rw [← h.J_prism, Prism.J]
  apply Tendsto.limUnder_eq
  refine ((R.dir x).tendsto_Q 0 p).neg.congr (fun t => ?_)
  rw [Tits.Q, h.dir_ray, h.dir_norm, dist_comm p, dist_eq_d₂,
    ← h.send_prism, Score2.dilate_eq]
  rw [← neg_div, neg_sub]
  rfl

theorem J_sun (x y) : pairing x y ≤ R.J x (R.sun y) := by
  have opt : Tits.Optimal R.sun 1 0 (radialEnd x) (R.dir x) :=
    ⟨fun a b => by rw [one_mul]; exact h.sun_dist a b,
      by rw [h.dir_norm, radialEnd_speed, one_mul],
      fun _ => by rw [radialEnd_ray_zero, h.solar.base, h.dir_ray]⟩
  rw [h.J_eq, ← neg_le_neg_iff, neg_neg]
  simpa only [h.solar.base, radialEnd_busemann_zero, pairing_comm y, one_pow, one_mul]
    using opt.busemann_le y

theorem J_pairing (x p) : R.J x p ≤ pairing (R.sun x) p := by
  have e := (R.dir x).Q_le 0 p zero_lt_one
  rw [Tits.Q, h.dir_ray, one_dilate, h.dir_norm, dist_comm 0 p,
    dist_comm p, dist_sq_eq, h.sun_norm] at e
  rw [h.J_eq]; linarith

theorem J_lim (x p) : Tendsto (fun t => pairing (R.sun (dilate t x)) p / t)
    atTop (𝓝 (R.J x p)) := by
  have e : Tendsto (fun t => (dist p 0 ^ 2 / 2) / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  rw [h.J_eq, ← zero_sub]
  refine (e.sub ((R.dir x).tendsto_Q 0 p)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [Tits.Q, h.dir_ray, h.dir_norm, dist_comm p (R.sun _), dist_sq_eq _ p, h.sun_norm,
    dist_dilate_zero _ ht.le]
  ring

theorem J_zero_left (p) : R.J 0 p = 0 := by
  refine tendsto_nhds_unique (h.J_lim _ _) ?_
  simp [h.solar.base]

theorem J_add (x p s) : R.J (x.addConst s) p = R.J x p + s * rk p := by
  refine tendsto_nhds_unique (h.J_lim _ _) (((h.J_lim ..).add_const _).congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [← Score2.shift_eq, dilate_shift _ ht.le, h.solar.map_shift, pairing_shift, h.rk_zero]
  field_simp; ring

theorem J_shift (x p s) : R.J x (shift p s) = R.J x p + s * x.mean := by
  refine tendsto_nhds_unique (h.J_lim _ _) (((h.J_lim ..).add_const _).congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [pairing_shift_right, h.rk_zero, h.sun_rk, Score2.dilate_eq, Score2.toScore_scale,
    Score.mean_scale _ ht.le]
  field_simp; ring

theorem J_dilate (x p) {s} (hs : 0 ≤ s) : R.J (dilate s x) p = s * R.J x p := by
  rcases hs.eq_or_lt with rfl | hs
  · rw [zero_mul, zero_dilate, h.J_zero_left]
  have g : Tendsto (fun t => t * s) atTop atTop :=
    tendsto_id.atTop_mul_const' hs
  refine tendsto_nhds_unique (h.J_lim _ _) ((((h.J_lim ..).comp g).const_mul s).congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [dilate_dilate _ ht.le hs.le, Function.comp_apply]
  field_simp

theorem strip_sun {a b} (hab : a ≤ b) (x) :
    h.prism.strip a b x = R.sun (((Score2.ind x).scale (b-a)).addConst a) := by
  rw [h.sun_add]
  rcases hab.eq_or_lt with rfl | hab
  · rw [sub_self, ← Score2.dilate_eq, zero_dilate, h.solar.base, Prism.strip_le_case _ le_rfl]
  · rw [← h.send_prism, Score2.toScore_scale, Score2.toScore_ind,
      (h.prism.sends_scale_ind x (sub_pos.mpr hab)).send_eq,
      h.prism.shift_strip, zero_add, sub_add_cancel]

theorem sunFacts : R.SunFacts where
  sun_mono := h.solar.monotone
  sun_add := h.sun_add
  sun_zero := h.solar.base
  sun_norm := h.sun_norm
  sun_dist := h.sun_dist
  sun_strip hx _ _ hab := (h.strip_sun hab _).symm.trans (h.prism_strip hab hx)
  sun_rk := h.sun_rk
  sun_law x := (h.sends x).displacement
  dir_ray := h.dir_ray
  dir_norm := h.dir_norm
  dir_dist := h.dir_dist
  J_eq := h.J_eq
  J_zero_left := h.J_zero_left
  J_zero_right x := by rw [h.J_eq, Tits.busemann_self, neg_zero]
  J_lip x y p q := by
    have z := le_trans (le_abs_self _) ((R.dir x).abs_busemann_sub (R.dir y) p q)
    rw [← Tits.busemann_sub _ 0, ← Tits.busemann_sub (R.dir y) 0, mul_comm] at z
    simp only [h.J_eq]
    refine le_trans ?_ (z.trans (mul_le_mul_of_nonneg_right (h.dir_dist ..) dist_nonneg))
    exact le_of_eq (by ring)
  J_concave x := by
    refine ⟨by intro; intros; trivial, fun p _ q _ _ a b => ?_⟩
    simp only [h.J_eq, mul_neg, ← neg_add, neg_le_neg_iff]
    exact Tits.busemann_interp_le _ 0 p q a b
  J_sun := h.J_sun
  J_pairing := h.J_pairing
  J_add := h.J_add
  J_dilate := h.J_dilate
  J_shift := h.J_shift
  J_ind {x} hx {p a b} ha hb := by
    have hab := rk_mono (ha.trans hb)
    rw [rk_shift, rk_shift, add_le_add_iff_left, h.fm.mass, one_mul, one_mul] at hab
    rw [← h.J_prism, Score2.toScore_ind, Prism.J_ind _ hab ha hb, Prism.fee, Prism.intake,
      h.prism_strip hab hx, rk_shift, h.fm.mass, h.rk_zero, inf_comm]
    ring

end Scope.Valid

end OAI.NumberTheory.Langlands.BlochKato.Section
