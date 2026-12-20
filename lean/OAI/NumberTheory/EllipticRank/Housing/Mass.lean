module

public import OAI.NumberTheory.EllipticRank.Housing.Cell
public import OAI.NumberTheory.EllipticRank.Housing.Ratio

@[expose] public section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Housing

open OAI.NumberTheory.EllipticRank.Wind MeasureTheory Set

@[simp] theorem axis_card (d : ℕ) : Fintype.card (Axis d) = d+6 := by
  simp [Axis, Tag]

@[simp] theorem axis_dim (d : ℕ) : dim (Axis d) = d+7 := by
  simp [dim, Nat.add_assoc]

variable {e : Env} {x : Cell e.d} {p : Momentum e.d} {z : ℝ}

/-- Radius bound for momentum coarsely centered at a nominal ballast height. -/
theorem radius_abs (v : e.Valid) (hz : e.s ^ 50 * e.zmin ≤ z)
    (hb : ∀ i, |p (some (.inl i)) - z| ≤ e.s⁻¹ ^ 10)
    (ht : ∀ i, |p (some (.inr i))| ≤ e.s⁻¹ ^ 10)
    (hn : |p none| ≤ e.s⁻¹ ^ 10) :
    |radius p - Real.sqrt e.d * z| ≤ e.s ^ 500 * (Real.sqrt e.d * z) := by
  let c : Momentum e.d
    | none => 0
    | some (.inl _) => z
    | some (.inr _) => 0
  have hz0 : 0 < z := by housing v [hz]
  have he : radius c = Real.sqrt e.d * z := by
    have hs : radius c ^ 2 = e.d * z ^ 2 := by
      simp [radius_sq, Fintype.sum_option, Axis, Fintype.sum_sum_type, c]
    cash only [hs, radius_nonneg c, hz0]
  rw [←he]
  have h : |radius p - radius c| ≤ radius (p - c) :=
    abs_norm_sub_norm_le (WithLp.toLp 2 p) (WithLp.toLp 2 c)
  apply h.trans
  rw [he]
  have hsq : radius (p - c) ^ 2 ≤ (e.d+7) * (e.s⁻¹ ^ 10)^2 := by
    rw [radius_sq]
    calc
      _ ≤ ∑ _ : Option (Axis e.d), (e.s⁻¹ ^ 10)^2 := by
        apply Finset.sum_le_sum
        intro i _
        rw [←sq_abs]
        apply pow_le_pow_left₀ (abs_nonneg _)
        cases i with
        | none => simpa [c] using hn
        | some i =>
          cases i with
          | inl i => exact hb i
          | inr i => simpa [c] using ht i
      _ = _ := by simp [add_assoc]
  housing v [hz,hsq]

theorem GoodCell.radius (hx : GoodCell e x) (v : e.Valid)
    {q : Slope (Axis e.d)} (hq : q ∈ cellSector e x) :
    |Wind.radius (dir q) - Real.sqrt e.d * x.z| ≤ e.s ^ 500 * (Real.sqrt e.d * x.z) := by
  apply radius_abs v
  · housing v [hx.z_lo]
  · intro i; rw [dir_some]; housing v [hx.slope_ball v hq i]
  · intro i; rw [dir_some]; housing v [hx.slope_tag v hq i]
  · rw [dir_none]; housing v

/-- Common mass normalization. -/
def Env.factor (e : Env) : ℝ := dens (Axis e.d) (Real.sqrt e.d) * e.eps^6

theorem Env.Valid.factor_pos (v : e.Valid) : 0 < e.factor :=
  mul_pos (dens_pos _ (Real.sqrt_pos.mpr v.d_real_pos)) (pow_pos v.eps_pos _)
theorem factor_eq (e : Env) (z V : ℝ) :
    e.factor * (V / z ^ (e.d+8)) =
      dens (Axis e.d) (Real.sqrt e.d * z) * (V * e.eps^6) := by
  unfold Env.factor dens
  rw [axis_dim, mul_pow]
  simp only [Nat.add_assoc, div_eq_mul_inv, mul_inv_rev]
  ring

theorem dens_close (v : e.Valid) {r R : ℝ} (h : |r-R| ≤ e.s^500 * R) :
    Close (e.s^498) (dens (Axis e.d) r) (dens (Axis e.d) R) := by
  have hc : Close (e.s^499) r R := by
    apply Close.of_abs <;> housing v [h]
  unfold dens
  rw [axis_dim, div_eq_mul_inv, div_eq_mul_inv]
  exact ((hc.pow _).inv.mul_left (normalizer_nonneg _)).widen (by housing v)

private theorem mass_of_close {ι : Type} [Fintype ι] (K : Sector ι) {a M : ℝ}
    (h : ∀ q ∈ K,
      Close a (dens ι (radius (dir q)) * volume.real (K : Set (Slope ι))) M) :
    Close a K.mass M := by
  have hr : ContinuousOn (fun q => radius (dir q)) (K : Set (Slope ι)) :=
    (continuous_radius.comp continuous_dir).continuousOn
  have hp (q : Slope ι) := zero_lt_one.trans_le (one_le_radius_dir q)
  constructor
  · obtain ⟨q,hq,l⟩ := K.compact.exists_isMinOn K.nonempty hr
    exact (h q hq).up.of_left K.mass_pos.le (angular_upper K.compact.measurableSet
      K.compact.measure_lt_top.ne _ (hp q) (fun _ g => l g))
  · obtain ⟨q,hq,u⟩ := K.compact.exists_isMaxOn K.nonempty hr
    exact (h q hq).down.trans_le (angular_lower K.compact.measurableSet
      _ (hp q) (fun _ g => u g))

namespace GoodCell

variable (hx : GoodCell e x) (v : e.Valid)
include hx v

/-- Tight model mass approximation. -/
theorem mass_close : Close (e.s^498) (cellSector e x).mass (e.factor * x.payload) := by
  apply mass_of_close
  intro q hq
  rw [Cell.payload, factor_eq, (hx.solid v).volume v zero_lt_one, sub_zero, one_mul]
  exact (dens_close v (hx.radius v hq)).mul_right
    (mul_nonneg (hx.vol_pos v).le (pow_pos v.eps_pos _).le)

theorem mass :
    |(cellSector e x).mass - e.factor * x.payload| ≤ e.s^490 * (e.factor * x.payload) :=
  (hx.mass_close v).abs (pow_pos v.s_pos _).le (by housing v) (by housing v)
theorem core_mass {s t : ℝ} (hs : s ∈ Icc (0:ℝ) e.guard) (ht : t ∈ Icc (0:ℝ) e.guard) :
    (1 - e.s^3) * (cellSector e x).mass ≤ (cellSector e (x.core s) t).mass := by
  have hs' := hs.2.trans_lt v.guard_lt
  have ht' := ht.2.trans_lt v.guard_lt
  have hclose :
      Close (e.s ^ 4) (cellSector e (x.core s) t).mass (e.factor * x.payload) := by
    apply mass_of_close
    intro q hq
    have hc := dens_close v (hx.radius v
      ((hx.solid v).core_le v ⟨hs.1,hs'⟩ ⟨ht.1,ht'⟩ hq))
    have tr {t : ℝ} (h : t ∈ Icc (0:ℝ) e.guard) : Close (2 * e.guard) (1-t) 1 :=
      .of_unit (by housing v) (by cash only [h.1,h.2])
    rw [Cell.payload, factor_eq, ((hx.solid v).core hs').volume v ht']
    change Close _ (_ * ((x.box.core s).vol * _)) _
    rw [Rect.core_vol]
    have H := hc.mul ((((tr hs).pow e.d).mul_right (hx.vol_pos v).le).mul
      (((tr ht).mul_right v.eps_pos.le).pow 6))
    rw [one_pow, one_mul, one_mul] at H
    exact H.widen (by housing v)
  exact (((hx.mass_close v).up.trans hclose.down).widen (by housing v)).lower

theorem guard_mass : (1 - e.s^3) * (cellSector e x).mass ≤ (cellSector e x e.guard).mass := by
  simpa only [Cell.core_zero] using
    hx.core_mass v ⟨le_refl _, v.guard_pos.le⟩ ⟨v.guard_pos.le, le_refl _⟩

theorem mass_lower (h : e.M ^ (100000 * e.d) ≤ e.eps⁻¹) :
    e.eps^100 ≤ (cellSector e x).mass := by
  have powest {a : ℝ} {n : ℕ} (ha : 0 < a) (ham : a ≤ e.M) (hn : n ≤ 100000*e.d) :
      0 < a^n ∧ a^n ≤ e.eps⁻¹ :=
    ⟨pow_pos ha _, (pow_le_pow_left₀ ha.le ham _).trans
      ((pow_le_pow_right₀ (by housing v) hn).trans h)⟩
  have hplus : e.d+8 ≤ 100000*e.d := by cash [v.d_pos]
  have hz := powest (hx.z_pos v) hx.z_hi hplus
  have hw : e.eps ≤ x.box.vol := by
    have hprod : (e.M^e.d)⁻¹ ≤ x.box.vol := by
      rw [←inv_pow, ←one_div]
      simpa [Rect.vol] using
        Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => (one_div_pos.mpr v.M_pos).le)
          (fun i _ => hx.lo i)
    apply le_trans _ hprod
    mcash only [v.eps_pos, powest v.M_pos le_rfl (Nat.le_add_right e.d 8 |>.trans hplus)]
  have hp : e.eps^2 ≤ x.payload := by
    mcash only [hw,hz,v.eps_pos] unfold [Cell.payload]
  have hn : e.eps ≤ normalizer (e.d+7) := by
    apply le_trans _ (normalizer_lower _)
    rw [one_div, inv_pow]
    have hten := powest (a := 10) (by norm_num) (by housing v) hplus
    change e.eps ≤ (10^(e.d+8))⁻¹
    mcash only [hten,v.eps_pos]
  have hf : e.eps^8 ≤ e.factor := by
    have hr := powest (Real.sqrt_pos.mpr v.d_real_pos) (by housing v) hplus
    rw [Env.factor, dens, axis_dim]
    change e.eps^8 ≤ _ / _ ^ (e.d+8) * _
    mcash only [hn,hr,v.eps_pos]
  apply le_trans _ (hx.mass_close v).down.lower
  housing v [hf,hp]

end GoodCell
end OAI.NumberTheory.EllipticRank.Housing
