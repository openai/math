module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Zones.Terrain
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.ExteriorEllAxialKAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Geometry of poses: untwisting

Decompose anisotropic probes in a breeze (`untwist`) using the
axial/polar dictionary.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Heel

set_option autoImplicit false

public section
noncomputable section

open ZoomCalc Room Room.Zones AxK

variable [Zoom] [AxK.Theory]

private theorem polar_align {q : KV 4} (hq : q ∈ polarDom) :
    rot (-(q 1)) (polar q) = vec4 (polar q 0) (cylrad (polar q)) 0 (polar q 3) := by
  rw [← polar_shiftZ, cylrad_polar hq, polar_eq, polar_eq]
  simp [AxK.shiftZ]

private theorem align {x : KV 4} {z : K} (hx : x ∈ polarTarget z) :
    rot (-longitude z x) x = vec4 (x 0) (cylrad x) 0 (x 3) := by
  have h := polar_align (polarInv_maps hx).1
  rw [polar_polarInv hx] at h
  simpa [polarInv] using h

private theorem rot_high {x y : KV 4} {q : ℝ} (z : K) (h : High q (x-y)) :
    High q (rot z x - rot z y) := by
  rw [← rotM_mulVec, ← rotM_mulVec, ← Matrix.mulVec_sub, rotM_mulVec]
  obtain ⟨_, hq, h⟩ := h
  exact ⟨_, hq, price_rot z h⟩

variable [ArcTheory]

/-- Re-centre horizontal coordinates at longitude zero along an arc. -/
private theorem aligned {q : ℝ} (hq : 0 ≤ q)
    {a : K → KV 4} (ha : Arc a) {x : KV 4} (hl : Low 0 (cylrad x))
    (h : ∀ t ∈ delta, High q (a t - x)) :
    ∃ z : K, ∃ φ : K → K, Arc φ ∧
      rot (-z) x = vec4 (x 0) (cylrad x) 0 (x 3) ∧
      ∀ t ∈ delta, High q (φ t - z) ∧
        rot (-φ t) (a t) = vec4 (a t 0) (cylrad (a t)) 0 (a t 3) ∧
        (a t = x → φ t = z) := by
  have hp := lt_of_le_of_ne (cylrad_nonneg x) hl.ne_zero.symm
  obtain ⟨c, hc, he⟩ := exists_polar hp
  let u := c 1
  have e : rot (-u) x 1 = cylrad x := by
    have h := polar_align hc
    rw [he] at h
    dsimp only [u]
    rw [h]
    simp
  have hh := hol_longitude (e.symm ▸ hl)
  have target (y) (hy : y ∈ disc 0 x) : y ∈ polarTarget u := by
    have h := (rot_high (-u) hy).apply 1
    rw [Pi.sub_apply, e] at h
    have gap := h.abs_lt hl
    rw [abs_of_pos hp] at gap
    have hh := (abs_lt.mp gap).1
    change 0 < rot (-u) y 1
    simpa using neg_lt_sub_iff_lt_add.mp hh
  have price (y) (hy : y ∈ disc 0 x) : Price 0 (longitude u y - u) := by
    have e : |longitude u y - u| < K.pi / 2 := by
      simpa [polarInv] using (polarInv_maps (target y hy)).2
    exact Price.of_abs_le (show Price 0 (K.pi / 2) from by zprice []) (e.le.trans (le_abs_self _))
  have ma (t) (ht : t ∈ delta) : a t ∈ disc 0 x := (h t ht).mono hq
  refine ⟨_, _, hh.arc ha (fun t => ma t), align (target x mem_disc_self), ?_⟩
  intro t ht
  refine ⟨?_, align (target _ (ma t ht)), congrArg _⟩
  have gap := (hh.sub (.const u)).high_sub_disc price (ma t ht) mem_disc_self (h t ht)
  simpa only [zero_add, sub_zero, sub_sub_sub_cancel_right] using gap

section
omit [ArcTheory]

omit [AxK.Theory] in
theorem ray_dr (x : KV 4) : ray x = dr x := by
  change (srad x)⁻¹ • ktx 0 (ksp x) = _
  rw [← ktx_smul, mul_zero]
  rfl

theorem ray_ksp (x : KV 4) : radius x • ksp (ray x) = ksp x := by
  by_cases hx : srad x = 0
  · have zp (p : ℝ) : Price p (srad x) := hx ▸ Price.zero
    have zx := zero_of_price (fun p => price_srad_iff.mp (zp p))
    change srad x • _ = _
    rw [hx, zx, zero_smul]
  rw [ray_dr, dr, ksp_ktx]
  exact smul_inv_smul₀ hx _

theorem ray_expand (x : KV 4) : x 3 = radius x * ray x 3 :=
  (congrFun (ray_ksp x) 2).symm

variable {F : Frame} {b : Breeze} {x y : Pin}

omit [AxK.Theory] in
theorem stride_high {q : ℝ} {σ : K} (hp : Price 0 σ) (hz : σ ≠ 0)
    (h : High q (stride σ x y)) : High q (radius y.2 - radius x.2) := by
  unfold stride at h
  simpa only [add_zero, div_mul_cancel₀ _ hz] using h.mul_price hp

theorem wind_spatial (hp : Price 0 F.σ) (hz : F.σ ≠ 0)
    (h : b.wind F x y) (hx : Price 0 (radius x.2)) :
    High b.J (ksp y.2 - ksp x.2) := by
  have hr := (stride_high hp hz h.2.2.2.2).mono (le_max_right ..)
  have ny : Price 0 (ray y.2) := ray_dr y.2 ▸ price_dr y.2
  have hy := hr.smul_price ny.ksp
  have hx' := hx.smul_high h.2.2.1.ksp
  rw [add_zero, sub_smul, ray_ksp] at hy
  rw [zero_add, ksp_sub, smul_sub, ray_ksp] at hx'
  exact hy.sub_trans hx'

theorem wind_third (hp : Price 0 F.σ) (hz : F.σ ≠ 0)
    (h : b.wind F x y) (hx : Price 0 (radius x.2)) :
    High (max F.T b.J) (y.2 3 - x.2 3) := by
  have ny : Price 0 (ray y.2) := ray_dr y.2 ▸ price_dr y.2
  have hy := (stride_high hp hz h.2.2.2.2).mul_price (ny.apply 3)
  have hx' := hx.mul_high h.2.2.2.1
  rw [add_zero, sub_mul, ← ray_expand] at hy
  rw [zero_add, mul_sub, ← ray_expand] at hx'
  exact hy.sub_trans hx'

omit [AxK.Theory] in
private theorem sq_diff {q : ℝ} (hq : 0 ≤ q) {a c : K} (h : Price 0 a)
    (d : High q (c-a)) : High q (c^2-a^2) := by
  have hc : Price 0 c := by simpa using (d.price.mono hq).add h
  simpa only [zero_add, ← sq_sub_sq] using (hc.add h).mul_high d

theorem wind_cyl (hp : Price 0 F.σ) (hz : F.σ ≠ 0) (hj : 0 ≤ b.J)
    (h : b.wind F x y) (hx : Price 0 (radius x.2)) (hl : Low 0 (cylrad x.2)) :
    High (max F.T b.J) (cylrad y.2 - cylrad x.2) := by
  have pz : Price 0 (x.2 3) := (price_srad_iff.mp hx).apply 2
  have hm := hj.trans (le_max_right F.T _)
  have hz' := sq_diff hm pz (wind_third hp hz h hx)
  have hr : High (max F.T b.J) (srad y.2^2 - srad x.2^2) :=
    sq_diff hm hx (stride_high hp hz h.2.2.2.2)
  rw [srad_sq', srad_sq', add_sub_add_comm] at hr
  have gd := hr.sub hz'
  rw [add_sub_cancel_right, sq_sub_sq] at gd
  have gl : Low 0 (cylrad y.2 + cylrad x.2) := hl.of_abs_le (by
    rw [abs_of_nonneg (cylrad_nonneg _)]
    exact (le_add_of_nonneg_left (cylrad_nonneg _)).trans (le_abs_self _))
  simpa only [sub_zero, mul_div_cancel_left₀ _ gl.ne_zero] using gd.div gl

end

/-- Decompose motion under a breeze, away from the axis, as a rotation and
a time translation applied to a much smaller motion. -/
theorem untwist {F : Frame} {b : Breeze} (hp : Price 0 F.σ) (hz : F.σ ≠ 0) (hj : 0 ≤ b.J)
    {x : Pin} (hx : Price 0 (radius x.2)) (hl : Low 0 (cylrad x.2))
    {a : K → Pin} (ha : Arc a) (h : ∀ t ∈ delta, b.wind F x (a t)) :
    ∃ φ θ : K → K, ∃ X : K → KV 4, Arc φ ∧ Arc θ ∧ Arc X ∧
      ∀ t ∈ delta, (a t).2 = AxK.shiftT (θ t) (rot (φ t) (X t)) ∧
        High b.J (φ t) ∧ High b.J (b.μ * θ t) ∧
        High (max F.T b.J) (X t - x.2) ∧
        (X t) 0 = x.2 0 ∧ ((a t).2 = x.2 → φ t = 0 ∧ θ t = 0 ∧ X t = x.2) := by
  let y (t) := ktx (x.2 0) (ksp (a t).2)
  let θ (t) := (a t).2 0 - x.2 0
  have ya : Arc y := (Arc.const _).ktx ha.snd.ksp
  have yA (t) : AxK.shiftT (θ t) (y t) = (a t).2 := by simp [θ, y, AxK.shiftT]
  have yx (t) (ht : t ∈ delta) : High b.J (y t - x.2) := by
    rw [← ktx_ksp x.2]
    dsimp only [y]
    rw [← ktx_sub, sub_self]
    exact High.zero.ktx (wind_spatial hp hz (h t ht) hx)
  obtain ⟨z, u, ua, ex, uu⟩ := aligned hj ya hl yx
  let φ (t) := u t - z
  let X (t) := rot (-φ t) (y t)
  have fa : Arc φ := ua.sub (.const _)
  have Xa : Arc X := by
    refine (hol_rot 0).arc (c := fun t => (-φ t, y t)) (fa.neg.pair ya) ?_
    intro t ht
    refine ⟨?_, Set.mem_univ _⟩
    change High 0 (-φ t - 0)
    rw [sub_zero]
    exact ((uu t ht).1.mono hj).neg
  refine ⟨φ, θ, X, fa, (ha.snd.apply 0).sub (.const _), Xa, ?_⟩
  intro t ht
  obtain ⟨uf, uy, ux⟩ := uu t ht
  refine ⟨by simp only [X, rot_rot_neg, yA], uf, (h t ht).2.1, ?_, ?_, ?_⟩
  · have g := wind_cyl hp hz hj (h t ht) hx hl
    have z' := wind_third hp hz (h t ht) hx
    rw [← yA t, cylrad_shiftT] at g
    rw [← yA t] at z'
    have z3 : AxK.shiftT (θ t) (y t) 3 = y t 3 := congrFun (ksp_shiftT ..) 2
    rw [z3] at z'
    have D : High (max F.T b.J) (rot (-u t) (y t) - rot (-z) x.2) := by
      rw [uy, ex, high_pi_iff]
      intro i
      fin_cases i
      · simp [y, High.zero]
      · simpa using g
      · simp [High.zero]
      · simpa using z'
    simpa [X, φ, ← rot_add, rot_zero, sub_eq_add_neg] using rot_high z D
  · rfl
  · intro e
    have ey : y t = x.2 := by simp [y, e]
    simp [φ, θ, X, ux ey, ey, e, rot_zero]

omit [ArcTheory] in
theorem low_cyl {x : KV 4} (hr : 2 ≤ radius x) (hl : |ray x 3| ≤ 0.9) :
    Low 0 (cylrad x) := by
  have e : radius x ^ 2 = cylrad x ^ 2 + radius x ^ 2 * (ray x 3)^2 := by
    rw [← mul_pow, ← ray_expand]
    exact srad_sq' x
  have hp : (ray x 3)^2 ≤ 0.9^2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) hl 2
  have a := mul_le_mul_of_nonneg_left hp (sq_nonneg (radius x))
  have b := pow_le_pow_left₀ (by norm_num) hr 2
  have c : 0.5 ^ 2 ≤ cylrad x ^ 2 := by linarith only [e, a, b]
  exact (show Low 0 (0.5 : K) by zprice []).of_abs_le (sq_le_sq.mp c)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Heel
