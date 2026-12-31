module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.CalChart

/-!
# Latitude

The cap in Cartesian X is just latitude ≥ threshold in (0,1); i.e., a
round solid cone. `cut b` converts to the chamber-radius parameter b in the
range of interest.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl

set_option autoImplicit false

@[expose] public section
noncomputable section

open Real Filter Set World
open scoped ContDiff Topology

def lat (p : V 4) : ℝ := p 0 / rad p

/-- Latitude cutoff at (sufficiently large) chamber radius b. -/
def cut (b : ℝ) : ℝ := 1 / √(1 + (b * exp (-(100 * log (8 * b))))^2)

variable {n : ℕ} {p u : V 4} {a b : ℝ}

theorem rad_tx (t : ℝ) (x : V n) :
    rad (tx t x) = √(t^2 + rad x^2) := by
  rw [rad_sq, rad, dotProduct, Fin.sum_univ_succ]
  simp [dotProduct, sq]

theorem contDiffAt_lat {k : ℕ∞ω} (hp : p ≠ 0) : ContDiffAt ℝ k lat p :=
  (contDiff_apply ℝ ℝ _).contDiffAt.div (contDiffAt_rad hp) (rad_eq_zero.not.mpr hp)

theorem lat_smul (ha : 0 < a) (p : V 4) : lat (a • p) = lat p := by
  rw [lat, lat, Pi.smul_apply, smul_eq_mul, rad_smul, abs_of_pos ha,
    mul_div_mul_left _ _ ha.ne']

@[simp] theorem lat_dy (k : ℤ) (p : V 4) : lat (dy k p) = lat p :=
  lat_smul (by positivity) _

theorem contDiffAt_cut {k : ℕ∞ω} (hb : 0 < b) : ContDiffAt ℝ k cut b :=
  let hc : ContDiffAt ℝ k (fun s => log (8 * s)) b :=
    (contDiffAt_const.mul contDiffAt_id).log (show 8 * b ≠ 0 by positivity)
  let he := (contDiffAt_const (c := (100 : ℝ))).mul hc
  let ht := contDiffAt_id.mul he.neg.exp
  contDiffAt_const.div
    ((contDiffAt_const.add (ht.pow 2)).sqrt (by positivity)) (by positivity)

theorem deriv_cut_pos (hb : 0 < b) : 0 < deriv cut b := by
  let t (s : ℝ) := s * exp (-(100 * log (8 * s)))
  have he : HasDerivAt t (-99 * exp (-(100 * log (8 * b)))) b := by
    have hc : HasDerivAt (fun s => log (8 * s)) (1 / b) b := by
      convert ((hasDerivAt_id' b).const_mul 8).log (show 8 * b ≠ 0 by positivity) using 1
      field_simp
    convert! (hasDerivAt_id' b).mul (hc.const_mul 100).neg.exp using 1
    dsimp
    field_simp
    ring
  have h2 := ((he.pow 2).const_add 1).sqrt (by change 1 + t b ^ 2 ≠ 0; positivity)
  have hd := (hasDerivAt_const b (1 : ℝ)).div h2 (by change √(1 + t b ^ 2) ≠ 0; positivity)
  change HasDerivAt cut _ _ at hd
  rw [hd.deriv]
  dsimp
  simp only [zero_mul, one_mul, zero_sub]
  have ht : 0 < t b := mul_pos hb (exp_pos _)
  simp only [neg_mul, mul_neg, neg_div, neg_neg]
  positivity

theorem cut_lt_one (hb : 0 < b) : cut b < 1 := by
  rw [cut, div_lt_one (by positivity), Real.lt_sqrt (by norm_num), one_pow,
    lt_add_iff_pos_right]
  positivity

theorem cut_strictMonoOn : StrictMonoOn cut (Ioi 0) :=
  strictMonoOn_of_deriv_pos (convex_Ioi _)
    (fun _ hb => (contDiffAt_cut (k := ∞) hb).continuousAt.continuousWithinAt)
    (fun _ hb => deriv_cut_pos (interior_subset hb))

theorem lat_strictMono (y : V 3) (hy : y ≠ 0) : StrictMono (fun s => lat (tx s y)) := by
  have h : 0 < rad y := rad_pos_iff.mpr hy
  simp only [lat, tx_zero, rad_tx]
  apply strictMono_of_deriv_pos
  intro s
  have h' : s^2 + rad y^2 ≠ 0 := by positivity
  have d := (hasDerivAt_id' s).div
    ((((hasDerivAt_id' s).pow 2).add_const (rad y ^ 2)).sqrt h')
    (show √(s^2 + rad y^2) ≠ 0 by positivity)
  change HasDerivAt (fun s => s / √(s^2 + rad y^2)) _ s at d
  rw [d.deriv]
  norm_num
  field_simp
  nlinarith only [Real.sq_sqrt (show 0 ≤ s^2 + rad y^2 by positivity), sq_pos_of_pos h]

theorem cut_pos (b : ℝ) : 0 < cut b := by unfold cut; positivity

private theorem lat_offaxis (u : V 4) (h : sp u ≠ 0) :
    lat (ofI u) = lat (tx (qD (rI (sp u))) (toDisk (sp u))) := by
  set x := sp u
  conv_lhs =>
    rw [← tx_sp u, ofI_eq_ofD _ h, ofD_tx _ (toDisk_eq_zero.not.mpr h), lat_smul (exp_pos _),
      rD_toDisk h]

private theorem cut_disk (x : V 3) :
    cut (rad x) = lat (tx 1 (toDisk x)) := by
  rw [lat, rad_tx, tx_zero, one_pow, toDisk, rad_smul, abs_of_pos (exp_pos _), cut, rI,
    mul_comm (rad x)]

theorem lat_ofI_eq (h : radiusAt (1 / 2) ≤ rad (sp u)) :
    lat (ofI u) = cut (rad (sp u)) := by
  have hx := rad_pos_iff.mp ((radiusAt_pos _).trans_le h)
  rw [lat_offaxis _ hx, qD_right ((le_rI_iff hx).mpr h), cut_disk]

private theorem lat_ofI_bound (hb : 0 < b) (h : rad (sp u) < b) :
    lat (ofI u) < cut b := by
  by_cases hx : sp u = 0
  · apply lt_trans _ (cut_pos b)
    rw [lat]
    refine div_neg_of_neg_of_pos ?_ (rad_pos_iff.mpr (ofI_ne _))
    rw [← tx_sp u, hx, ofI_axis, tx_zero]
    exact neg_lt_zero.mpr (exp_pos _)
  apply lt_of_le_of_lt _ (cut_strictMonoOn (show rad (sp u) ∈ Ioi 0 from rad_pos_iff.mpr hx) hb h)
  rw [lat_offaxis _ hx, cut_disk]
  apply (lat_strictMono _ (toDisk_eq_zero.not.mpr hx)).monotone
  rw [qD]
  exact (sub_le_self _ (mul_nonneg (sub_nonneg.mpr (blend_le_one _)) (exp_pos _).le)).trans
    (blend_le_one _)

theorem lat_ofI_le (hb : radiusAt (1 / 2) ≤ b) :
    lat (ofI u) ≤ cut b ↔ rad (sp u) ≤ b := by
  have hb0 := (radiusAt_pos _).trans_le hb
  rcases lt_or_ge (rad (sp u)) b with h|h
  · exact iff_of_true (lat_ofI_bound hb0 h).le h.le
  rw [lat_ofI_eq (hb.trans h)]
  exact cut_strictMonoOn.le_iff_le (hb0.trans_le h) hb0

theorem le_lat_ofI (hb : radiusAt (1 / 2) ≤ b) :
    cut b ≤ lat (ofI u) ↔ b ≤ rad (sp u) := by
  have hb0 := (radiusAt_pos _).trans_le hb
  rcases lt_or_ge (rad (sp u)) b with h|h
  · exact iff_of_false (lat_ofI_bound hb0 h).not_ge h.not_ge
  rw [lat_ofI_eq (hb.trans h)]
  exact cut_strictMonoOn.le_iff_le hb0 (hb0.trans_le h)

theorem lat_ofE_le (hb : radiusAt (1 / 2) ≤ b) :
    lat (ofE u) ≤ cut b ↔ rad (sp u) ≤ b := by
  rw [ofE, lat_ofI_le hb, sp_switch]

theorem le_lat_ofE (hb : radiusAt (1 / 2) ≤ b) :
    cut b ≤ lat (ofE u) ↔ b ≤ rad (sp u) := by
  rw [ofE, le_lat_ofI hb, sp_switch]

theorem lat_axis_pos {q : ℝ} (hq : 0 < q) : lat (tx q 0) = 1 := by
  rw [lat, rad_tx]
  simp [Real.sqrt_sq hq.le, hq.ne']

theorem mem_domI_of_lat (hp : p ≠ 0) (h : lat p < 1) : p ∈ domI := by
  rcases dom_cover hp with m|m
  · exact m
  by_cases hs : sp p ≠ 0
  · exact Or.inl hs
  exfalso
  rw [← tx_sp p, not_not.mp hs, lat_axis_pos (m.resolve_left hs)] at h
  exact lt_irrefl _ h

theorem pos_of_lat_pos (h : 0 < lat p) : 0 < p 0 :=
  lt_of_not_ge fun hn => h.not_ge (div_nonpos_of_nonpos_of_nonneg hn (rad_nonneg _))

theorem closure_lt_lat (ha : 0 < a) (ha1 : a < 1) (h : lat p = a) :
    p ∈ closure {q | q ≠ 0 ∧ lat q < a} ∩ closure {q | q ≠ 0 ∧ a < lat q} := by
  have hp := pos_of_lat_pos (h.symm ▸ ha)
  have hs : sp p ≠ 0 := by
    intro eq
    rw [← tx_sp p, eq, lat_axis_pos hp] at h
    exact ha1.ne' h
  let f : ℝ → V 4 := fun q => tx q (sp p)
  have hn (q : ℝ) : f q ≠ 0 := by
    intro eq
    exact hs ((sp_tx q _).symm.trans ((congrArg sp eq).trans rfl))
  have hf : Tendsto f (𝓝 (p 0)) (𝓝 p) := by
    have c : Continuous f :=
      (txCLE 3).continuous.comp (continuous_id.prodMk continuous_const)
    simpa [f] using c.tendsto (p 0)
  constructor
  · refine mem_closure_of_tendsto (hf.mono_left (nhdsWithin_le_nhds (s := Iio (p 0)))) ?_
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact ⟨hn q, by simpa [h] using lat_strictMono _ hs (show q < p 0 from hq)⟩
  · refine mem_closure_of_tendsto (hf.mono_left (nhdsWithin_le_nhds (s := Ioi (p 0)))) ?_
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact ⟨hn q, by simpa [h] using lat_strictMono _ hs (show p 0 < q from hq)⟩

theorem radiusAt_upper : radiusAt 10 < 0.14 := by
  unfold radiusAt rim
  linarith only [Real.exp_bound_div_one_sub_of_interval (x := 10 / 100) (by norm_num) (by norm_num)]

theorem radiusAt_lower : 0.112 < radiusAt (-10) := by
  unfold radiusAt rim
  linarith only [Real.add_one_le_exp (-10 / 100)]

theorem ofE_time (h : radiusAt (1 / 2) ≤ rad (sp u)) : ofE u 0 = exp (u 0) := by
  rw [ofE, ofI, Pi.smul_apply, tx_zero, sp_switch, qI,
    blend_right ((le_radClock_iff (by norm_num)).mpr h), smul_eq_mul,
    one_mul, sub_self, sub_zero, ← exp_add]
  simp [switch]

theorem radiusAt_half : radiusAt (1 / 2) < 0.126 := by
  unfold radiusAt rim
  linarith only [Real.exp_bound_div_one_sub_of_interval (x := 1 / 2 / 100) (by norm_num) (by norm_num)]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl
