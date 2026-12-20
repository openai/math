module
public import OAI.NumberTheory.BSD.RADCOM.C02.Moment.Pressure

/-!
# Axis test

Apply the residual bound along aligned axes in a block split, forcing
agreement of tilted valuations on projected generators. Thus the
agreement holds on a dense set.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Moment
open OAI.NumberTheory.HeckeWeil.G OAI.NumberTheory.HeckeWeil.AR MeasureTheory Filter
open scoped Topology

variable {F : Frame} {W : Web F} [Lat W] [AllTight W] {A B C : F}

namespace Tilt
variable (f : Tilt W) (s : Split W A B C)

private lemma grade (z : W A) :
    len (f.see z) =
      s.p * len (f.see (s.proj z)) + (1-s.p) * len (f.see (s.ker z)) := by
  refine closure_minimal (t := {z | len (f.see z) =
      s.p * len (f.see (s.proj z)) + (1-s.p) * len (f.see (s.ker z))}) ?_ ?_ (show z ∈ closure {x | Capped x} from bt_tight z)
  · rintro x ⟨a,b,h⟩
    have k := len_val (f.see x) (f.see (s.stack (anchor a) (anchor b)))
    rw [← f.inf, ← f.sup, s.join h, s.meet h, f.stack, f.stack, f.stack] at k
    dsimp
    linear_combination -k
  · have c (D : F) : Continuous (fun x : W D => len (f.see x)) :=
      continuous_len.comp (f.continuous D)
    exact isClosed_eq (c A) ((((c B).comp s.proj_cont).const_mul _).add
      (((c C).comp s.ker_cont).const_mul _))

section
omit [AllTight W]

private lemma call_stack (x x' y y' t) :
    call (f.see (s.stack x y)) (f.see (s.stack x' y')) t =
      s.p * call (f.see x) (f.see x') t + (1-s.p) * call (f.see y) (f.see y') t := by
  unfold call gap
  rw [← f.shift, ← f.inf, ← s.stack_shift, ← s.stack_inf, f.stack, f.stack]
  simp only [f.inf, f.shift]
  ring

private lemma anchor_eq (A : F) (t : ℝ) :
    f.see (anchor t : W A) = anchor t := by
  unfold anchor; rw [f.shift, f.zero]

variable [DisplAPI.{1}]

private lemma dist_stack (x x' y y') :
    dist (f.see (s.stack x y)) (f.see (s.stack x' y')) ^ 2 =
      s.p * dist (f.see x) (f.see x') ^ 2 + (1-s.p) * dist (f.see y) (f.see y') ^ 2 := by
  have i {A : F} (p : ℝ) (x y : W A) : IntegrableOn
      (fun t => p * (call (f.see x) (f.see y) t + call (f.see y) (f.see x) t)) (Set.Ioi 0) :=
    ((integrableOn_call ..).add (integrableOn_call ..)).const_mul _
  rw [← area_bt, ← area_bt, ← area_bt]
  unfold area
  simp_rw [f.call_stack s, add_add_add_comm (s.p * call (f.see x) (f.see x') _) _ (s.p * _) _,
    ← mul_add]
  rw [integral_add (i ..) (i ..), integral_const_mul, integral_const_mul]
  ring

private def pole (s : Split W A B C) (t : ℝ) : W A :=
  s.stack (anchor (-2*t)) 0

private lemma pole_size (t : ℝ) :
    size (f.see (pole s t)) ^ 2 = s.p * (2*t) ^ 2 := by
  rw [← dist_origin, ← f.zero, ← s.stack_zero, pole, f.dist_stack,
    f.anchor_eq, f.zero, dist_self, dist_comm _ (0 : f.web B), anchor,
    dist_sq_shift_right, dist_self, Lat.rate_one]
  ring

end

variable [DisplAPI.{1}]

private def diff (z : W A) : ℝ :=
  s.p * size (f.see (s.proj z)) ^ 2 + (1-s.p) * size (f.see (s.ker z)) ^ 2

private lemma pole_dist {t : ℝ} {z : W A} (hz : InCap (-t) t z) :
    dist (f.see z) (f.see (pole s t)) ^ 2 =
      s.p * (2*t) ^ 2 + 4*t*s.p*len (f.see (s.proj z)) + diff f s z := by
  have k := congrArg (· ^ 2)
    (dist_inf_sup (f.see z) (f.see (s.stack (anchor (-t)) (anchor t))))
  have shiftEq : s.stack (anchor (-t)) (anchor t) = OAI.NumberTheory.HeckeWeil.AR.shift (pole s t) t := by
    rw [pole, ← s.stack_shift, shift_anchor, show -2*t+t = -t by ring]
    rfl
  have ell : len (f.see (pole s t)) = s.p * (-2*t) := by
    rw [pole, f.stack, f.anchor_eq, f.zero, len_anchor, Lat.rate_one, len_zero]
    ring
  rw [← f.inf, ← f.sup, s.join hz, s.meet hz, f.dist_stack, f.anchor_eq, f.anchor_eq,
    shiftEq, f.shift, dist_sq_shift_right (f.see z), ell, f.grade s z,
    dist_comm (anchor (-t)), anchor, anchor, dist_sq_shift_right, dist_sq_shift_right] at k
  simp only [len_zero, dist_origin, Lat.rate_one] at k
  unfold diff
  linear_combination -k

private def slope (z : W A) (t : ℝ) : ℝ :=
  -pair (f.see z) (f.see (pole s t)) / (2*t)

private lemma slope_capped {z : W A} (hz : Capped z) :
    Tendsto (slope f s z) atTop (𝓝 (s.p * len (f.see (s.proj z)))) := by
  let c := (diff f s z - size (f.see z)^2) / 4
  rw [← add_zero (s.p * _)]
  refine (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop (a := c) tendsto_id)).congr' ?_
  obtain ⟨a,b,ha,hb⟩ := hz
  filter_upwards [eventually_ge_atTop (-a), eventually_ge_atTop b, eventually_gt_atTop 0]
    with t ta tb tp
  have hz : InCap (-t) t z :=
    ⟨(anchor_mono (neg_le.mp ta)).trans ha, hb.trans (anchor_mono tb)⟩
  rw [slope, pair_eq, pole_size, f.pole_dist s hz]
  dsimp only [c, id]
  field_simp
  ring

omit [AllTight W] in
private lemma slope_dist (x z : W A) {t : ℝ} (ht : 0 < t) :
    dist (slope f s x t) (slope f s z t) ≤ dist (f.see x) (f.see z) := by
  have h : size (f.see (pole s t)) ≤ 2*t := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [pole_size]
    exact mul_le_of_le_one_left (sq_nonneg _) s.lt.le
  have p : 0 < 2*t := by positivity
  rw [slope, slope, Real.dist_eq, ← sub_div, neg_sub_neg, abs_div, abs_sub_comm,
    abs_of_pos p, div_le_iff₀ p]
  exact (abs_pair_sub_left ..).trans (mul_le_mul_of_nonneg_left h dist_nonneg)

private lemma slope_lim (z : W A) :
    Tendsto (slope f s z) atTop (𝓝 (s.p * len (f.see (s.proj z)))) := by
  let k (x : W A) := s.p * len (f.see (s.proj x))
  have hc : Continuous k :=
    (continuous_len.comp ((f.continuous _).comp s.proj_cont)).const_mul _
  refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
  have hcapped : ∃ᶠ x in 𝓝 z, Capped x :=
    mem_closure_iff_frequently.mp (bt_tight z)
  have he := Metric.tendsto_nhds.mp ((f.continuous _).tendsto z) _ (by positivity : 0 < ε/3)
  have hk := Metric.tendsto_nhds.mp (hc.tendsto z) _ (by positivity : 0 < ε/3)
  obtain ⟨x,hx,e,xk⟩ := (hcapped.and_eventually (he.and hk)).exists
  filter_upwards [Metric.tendsto_nhds.mp (f.slope_capped s hx) (ε/3) (by positivity),
    eventually_gt_atTop 0] with t ht tp
  rw [dist_comm] at e
  refine (dist_triangle4 _ (slope f s x t) (k x) (k z)).trans_lt ?_
  exact (add_lt_add (add_lt_add ((f.slope_dist s z x tp).trans_lt e) ht) xk).trans_eq (by ring)

private lemma axis_lim (z : W A) :
    Tendsto (fun t => (dist (f.see (pole s t)) (f.see z)^2 - s.p * (2*t)^2)/(4*t))
      atTop (𝓝 (s.p * len (f.see (s.proj z)))) := by
  rw [← add_zero (s.p * _)]
  refine ((f.slope_lim s z).add (tendsto_const_nhds.div_atTop
    (a := size (f.see z)^2 / 4) tendsto_id)).congr ?_
  intro t
  dsimp only [slope,id]
  rw [pair_eq, pole_size, dist_comm]
  ring

end Tilt

namespace Pairing

variable {X Y : F → Plate} {V : Web F} [Lat V] [AllTight V]
variable {D : ∀ A, Desk (X A) (Y A)} {t : Double X} {u : Double Y}
variable {pt : ∀ ⦃A⦄, X A → W A} {py : ∀ ⦃A⦄, Y A → V A}
variable (h : Pairing D t u pt py)
variable [DisplAPI.{1}] [RevalAPI.{1}] [ProductDisplAPI.{1}] [∀ A, (D A).Laws]
variable {f g : Tilt W} (e : f.Pair g)
include h e

private lemma proj_le (s : Split W A B C) (axis : Moment.Axis D pt s)
    {z : X A} (hz : (D A).Gen z) :
    len (f.see (s.proj (pt z))) ≤ len (s.proj (pt z)) := by
  obtain ⟨K,k⟩ := h.residual_bound e hz
  have q := ((Tilt.refl W).axis_lim s (pt z)).add
    (tendsto_const_nhds.div_atTop (a := K/4) tendsto_id)
  rw [add_zero] at q
  refine le_of_mul_le_mul_left (le_of_tendsto_of_tendsto (f.axis_lim s (pt z)) q ?_) s.pos
  filter_upwards [eventually_gt_atTop 0] with t tp
  obtain ⟨x,y,p,px⟩ := axis (-2*t)
  have b := k p
  change pt x = Tilt.pole s t at px
  rw [px] at b
  rw [Tilt.dist_refl, id_eq]
  linear_combination (1/(4*t)) * b

public theorem tilt_len (z : W A) : len (f.see z) = len z := by
  refine h.left.spanning (fun _ z => len (f.see z) = len z) ?_
    (fun _ _ hz => h.len_tilt e hz) ?_ ?_ A z
  · exact fun _ => isClosed_eq (continuous_len.comp (f.continuous _)) continuous_len
  · intro A B C s axis x hx
    have l := h.proj_le e s axis hx
    have r := h.proj_le e.symm s axis hx
    linarith only [l, r, e (s.proj (pt x))]
  · intro A B C s z hz hp
    have k := f.grade s z
    rw [hp, hz] at k
    have k' : len z = s.p * len (s.proj z) + (1-s.p) * len (s.ker z) :=
      (Tilt.refl W).grade s z
    exact mul_left_cancel₀ (sub_pos.mpr s.lt).ne' (add_left_cancel (k.symm.trans k'))

end Pairing
end OAI.NumberTheory.BSD.RADCOM.Moment
