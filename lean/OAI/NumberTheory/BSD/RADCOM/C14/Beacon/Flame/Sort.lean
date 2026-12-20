module

public import OAI.NumberTheory.BSD.RADCOM.C14.Beacon.Level
public import OAI.NumberTheory.BSD.RADCOM.C14.NFlag.Tensor

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.NFlag
open OAI.NumberTheory.HeckeWeil.AR

variable {C : Sheet} [C.Length] [C.Complete] {x y z : C.NFlag}

protected theorem sup_le (hx : x ≤ z) (hy : y ≤ z) : x ⊔ y ≤ z := by
  have hx' := host_eq hx; have hy' := host_eq hy
  flag_at z.host at hx hy ⊢
  exact sup_le hx hy

protected theorem le_sup_left (_h : x.host = y.host) : x ≤ x ⊔ y := by
  flag_at x.host; exact le_sup_left

protected theorem le_sup_right (h : x.host = y.host) : y ≤ x ⊔ y := by
  flag_at x.host; exact le_sup_right

protected theorem le_inf (hy : x ≤ y) (hz : x ≤ z) : x ≤ y ⊓ z := by
  have hy' := (host_eq hy).symm; have hz' := (host_eq hz).symm
  flag_at x.host at hy hz ⊢
  exact le_inf hy hz

protected theorem inf_le_left (_h : x.host = y.host) : x ⊓ y ≤ x := by
  flag_at x.host; exact inf_le_left

protected theorem inf_le_right (h : x.host = y.host) : x ⊓ y ≤ y := by
  flag_at x.host; exact inf_le_right

theorem mean_sup (h : x.host = y.host) :
    (x ⊔ y).mean = (x.mean + y.mean + x.d₁ y) / 2 := by
  flag_at x.host
  rw [d1, gap_eq_sup, gap_eq_sup, sup_comm (y.valAt _)]
  ring

theorem mean_inf (h : x.host = y.host) :
    (x ⊓ y).mean = (x.mean + y.mean - x.d₁ y) / 2 := by
  flag_at x.host
  rw [d1, OAI.NumberTheory.HeckeWeil.AR.gap, OAI.NumberTheory.HeckeWeil.AR.gap, inf_comm (y.valAt _)]
  ring

theorem d₁_inf (hy : x.host = y.host) (hz : x.host = z.host) :
    (x ⊓ z).d₁ (y ⊓ z) ≤ x.d₁ y := by
  flag_at x.host
  exact (d1_inf_le ..).trans (by simp)

theorem d₁_sup (hy : x.host = y.host) (hz : x.host = z.host) :
    (x ⊔ z).d₁ (y ⊔ z) ≤ x.d₁ y := by
  flag_at x.host
  exact (d1_sup_le ..).trans (by simp)

/-- Displacement error estimate. -/
theorem d₁_disp {f : C.Arr} (h : f.src = f.tgt) (i : f.Iso)
    (hx : x.host = f.src) (hy : y.host = f.src) :
    x.d₁ (f.act x) ≤ y.d₁ (f.act y) + 2 * x.d₁ y := by
  refine (d₁_triangle (y := y) (by wt) (by wt)).trans ?_
  refine (add_le_add le_rfl (d₁_triangle (y := f.act y) (by wt) (by wt))).trans ?_
  rw [i.push.d₁ hy hx, d₁_comm (x := y) (y := x) (by wt)]
  exact le_of_eq (by ring)

/-- Displacement error estimate. -/
theorem d₂_disp {f : C.Arr} (h : f.src = f.tgt) (i : f.Iso)
    (hx : x.host = f.src) (hy : y.host = f.src) :
    x.d₂ (f.act x) ≤ y.d₂ (f.act y) + 2 * x.d₂ y := by
  refine (d₂_triangle (y := y) (by wt) (by wt)).trans ?_
  refine (add_le_add le_rfl (d₂_triangle (y := f.act y) (by wt) (by wt))).trans ?_
  rw [i.push.d₂ hy hx, d₂_comm (x := y) (y := x) (by wt)]
  exact le_of_eq (by ring)

variable [C.Tensor] [C.Rectangle] [C.PureRects] [C.ProductLength]

protected theorem mul_sup (hx : 0 < x.host.rk) (hy : 0 < y.host.rk)
    (h : y.host = z.host) : x * (y ⊔ z) = x*y ⊔ x*z := by
  symm
  refine eq_of_mean (NFlag.sup_le
    (tensor_mono le_rfl (NFlag.le_sup_left h))
    (tensor_mono le_rfl (NFlag.le_sup_right h))) ?_
  rw [mean_sup (by wt), d₁_mul_left hx h, mean_mul hx (show 0 < (y ⊔ z).host.rk from hy),
    mean_mul hx hy, mean_mul hx (h ▸ hy), mean_sup h]
  exact le_of_eq (by ring)

protected theorem mul_inf (hx : 0 < x.host.rk) (hy : 0 < y.host.rk)
    (h : y.host = z.host) : x * (y ⊓ z) = x*y ⊓ x*z := by
  refine eq_of_mean (NFlag.le_inf
    (tensor_mono le_rfl (NFlag.inf_le_left h))
    (tensor_mono le_rfl (NFlag.inf_le_right h))) ?_
  rw [mean_inf (by wt), d₁_mul_left hx h, mean_mul hx (show 0 < (y ⊓ z).host.rk from hy),
    mean_mul hx hy, mean_mul hx (h ▸ hy), mean_inf h]
  exact le_of_eq (by ring)

end OAI.NumberTheory.BSD.RADCOM.Sheet.NFlag

namespace OAI.NumberTheory.BSD.RADCOM.Sheet.NFlag
open OAI.NumberTheory.HeckeWeil.AR C14.Beacon

variable {C : Sheet} [C.Length] [C.Complete] {X : C.Ob}
  {x y : C.NFlag}

/-- Lift thin-level condition to normalized flags. -/
@[expose] def Thin (x : C.NFlag) (s c : ℝ) : Prop :=
  ∀ r, 0 ≤ r →
    len (x.cut (s-r)) / x.host.rk ≤ len (x.cut s) / x.host.rk + c * r

variable {s c d : ℝ}

theorem thin_iff : Thin x s c ↔ Level.Thin x.val s c := by
  unfold Thin Level.Thin
  simp only [← NC.len_eq, sub_le_iff_le_add', cut]

theorem Thin.soft (h : Thin x s c) (hx : x.host = X) (hd : 0 < d) :
    (X.indic (x.cut s)).d₁ ((d • x.shift (d⁻¹-s)).clip 0 1) ≤ c * d⁻¹ := by
  subst X
  flag_at x.host
  rw [nc_val, valAt_host]
  exact (thin_iff.mp h).soft hd

theorem select_thin {f : C.Arr} (h : f.src = f.tgt) (i : f.Iso)
    (hx : x.host = f.src) (rx : 0 < x.host.rk) (cap : x.InCap (-1) 1)
    (hc : 0 < c) (move : 6*c < x.d₁ (f.act x)) :
    ∃ s ∈ Set.Icc (-1) 1, Thin x s c⁻¹ ∧
      len (x.cut s) / x.host.rk + c ≤ len (x.cut s ⊔ f.map (x.cut s)) / x.host.rk := by
  have hg : 3*c < x.gap (f.act x) := by
    rw [d₁_eq (by wt), NFlag.gap_eq (by wt), NFlag.gap_eq (by wt),
      mean_inf (by wt), mean_inf (by wt), i.push.mean hx,
      d₁_comm (x := f.act x) (by wt)] at move
    rw [NFlag.gap_eq (by wt), mean_inf (by wt), i.push.mean hx]
    linarith only [move]
  have cap' := i.push.inCap hx cap
  rw [InCap_at x.host (by wt)] at cap'
  obtain ⟨s, hs, gap, thin⟩ := Level.select (NC.rate_one rx) cap cap' hc hg
  refine ⟨s,hs,thin_iff.mpr thin, ?_⟩
  have ey := (cut_at x.host (x := f.act x) (by wt) s).symm.trans (i.cut_act hx s)
  rw [gap_eq_sup, NC.len_eq, NC.len_eq, NC.val_sup, ey, i.mono.len_map (by wt)] at gap
  exact (le_sub_iff_add_le').mp gap

variable [C.Tensor] [C.Rectangle] [C.PureRects] [C.ProductLength]

theorem frac_ll (r : 0 < X.rk) (x : C.NFlag) (t : ℝ) :
    len ((x.ll X).cut t) / (x.ll X).host.rk = len (x.cut t) / x.host.rk := by
  rw [host_ll, Ob.rk_mul, cut_ll, Cut.len_mul le_rfl (cut_le ..)]
  exact mul_div_mul_left _ _ r.ne'

theorem thin_ll (r : 0 < X.rk) :
    Thin (x.ll X) s c ↔ Thin x s c := by
  unfold Thin; simp_rw [frac_ll r]

/-- Sensitivity of a cut plus an external score, by clipping about the level.
Only needs thinness on the left. -/
theorem Thin.displace (h : Thin x s c) (hd : 0 < d) (hx : x.host = X)
    {f : C.Arr} (hf : f.src = f.tgt) (i : f.Iso) (hsrc : f.src = y.host * X)
    (rx : 0 < X.rk) (ry : 0 < y.host.rk) (fix : f.act (y.rr X) = y.rr X) :
    let z := (d • y) * X.indic (x.cut s)
    z.d₁ (f.act z) ≤ d * (y*x).d₁ (f.act (y*x)) + 2 * (c * d⁻¹) := by
  have ht := hf.symm.trans hsrc
  let a := d⁻¹-s
  let u := d • x.shift a
  let v := d • y
  have hv : v.host = y.host := host_smul ..
  have hu : u.host = X := (host_smul ..).trans ((host_shift ..).trans hx)
  have rv : 0 < v.host.rk := hv.symm ▸ ry
  have ru : 0 < u.host.rk := hu.symm ▸ rx
  dsimp only
  refine (d₁_disp (y := v * u.clip 0 1) hf i (by wt) (by wt)).trans ?_
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  · have fixed (t : ℝ) : f.act (v * X.anchor t) = v * X.anchor t := by
      have he : v.rr X = d • (y.rr X) := (push_rr ..).smul rfl d
      rwₒ [mul_anchor, he, i.push.shift, i.push.smul, fix]
    rwₒ [clip_eq hu, NFlag.mul_sup rv (y := u ⊓ _) ru, NFlag.mul_inf rv ru,
      i.push.sup, i.push.inf, fixed, fixed]
    refine (d₁_sup (by wt) (by wt)).trans ((d₁_inf (by wt) (by wt)).trans ?_)
    have he : v * u = d • (y*x).shift a := by
      rw [← zero_add a, ← shift_mul_shift, NFlag.shift_zero, NFlag.smul_mul]
    rwₒ [he, i.push.smul, d₁_smul _ hd.le, i.push.shift, d₁_shift]
  · rwₒ [d₁_mul_left rv]
    exact h.soft hx hd

end OAI.NumberTheory.BSD.RADCOM.Sheet.NFlag
