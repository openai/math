module

import OAI.Analysis.NormEstimates.ProductBound.FiniteProduct
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexWinding.Clasp.Packing


open OAI.Analysis.Calculus.Gevrey OAI.Analysis.IncompressibleFlow.AmbientExtension
open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.VortexWinding.Clasp

open Set Filter
open scoped Real Topology

open Ambient

/-! ## A page translation -/

section

/-!
Slice perpendicular to the axis at height `-0.05 σ r`. The clasp point in
this slice has plane coordinates `σ (tu,tv)`. We'll translate a neighborhood
of this point, sending it back to its unclasped position on the unit circle.
The half plane near the other side of the circle needn't move at all.
-/

variable {r σ : ℝ} {p q : R3}

def tu (m : ℕ) (r : ℝ) := scale r * cs (bend m r)
def tv (m : ℕ) (r : ℝ) := scale r * sn (bend m r)

/-- Translation vector in positive pages. -/
def bu (m : ℕ) (r : ℝ) := if r ∈ collar then cs (angle r) - tu m r else 0
def bv (m : ℕ) (r : ℝ) := if r ∈ collar then r - tv m r else 0

theorem bu_zero (h : r ∉ strip) (m) : bu m r = 0 := by
  unfold bu
  split
  · rename_i hr
    have he := (bend_off_active hr (fun hx => h (active_strip hx)) m).cos
    rw [tu, scale_one h, he]; ring
  · rfl

theorem bv_zero (h : r ∉ strip) (m) : bv m r = 0 := by
  unfold bv
  split
  · rename_i hr
    have he := (bend_off_active hr (fun hx => h (active_strip hx)) m).sin
    rw [tv, scale_one h, ← he, sn_angle hr]; ring
  · rfl

theorem gAt_tv (hr : r ∈ collar) (m) : GevreyAt (tv m) r :=
  gAt_scale.mul ((gAt_bend hr m).post gAt_sn)

@[fun_prop] theorem gAt_bu (m) : GevreyAt (bu m) r := by
  by_cases h : r ∈ strip
  · have hr := strip_collar h
    exact (((gAt_angle (collar_abs_lt hr)).post gAt_cs).sub
      (gAt_scale.mul ((gAt_bend hr m).post gAt_cs))).congr
        ((isOpen_Ioo.eventually_mem hr).mono fun _ hx => ite_eq_left hx)
  exact gevreyAt_const.congr
    ((isClosed_Icc.isOpen_compl.eventually_mem h).mono fun _ hx => bu_zero hx m)

@[fun_prop] theorem gAt_bv (m) : GevreyAt (bv m) r := by
  by_cases h : r ∈ strip
  · have hr := strip_collar h
    exact (gevreyAt_id.sub (gAt_tv hr m)).congr
      ((isOpen_Ioo.eventually_mem hr).mono fun _ hx => ite_eq_left hx)
  exact gevreyAt_const.congr
    ((isClosed_Icc.isOpen_compl.eventually_mem h).mono fun _ hx => bv_zero hx m)

theorem tu_mem (hr : r ∈ collar) (m) : tu m r ∈ Icc (-0.1) (cs (angle r)) := by
  by_cases h : r ∈ active
  · have ha : |tu m r| ≤ 0.1 := by
      rw [tu, abs_mul, abs_of_nonneg (by linarith [(scale_mem r).1])]
      exact (mul_le_mul (scale_small h) (abs_cs _) (abs_nonneg _) (by norm_num)).trans (by norm_num)
    exact ⟨(abs_le.mp ha).1, (abs_le.mp ha).2.trans (by linarith [cs_angle_ge hr])⟩
  rw [tu, ← (bend_off_active hr h m).cos]
  have hr' : 0 ≤ scale r := by linarith [(scale_mem r).1]
  exact ⟨le_trans (by norm_num) (mul_nonneg hr' cs_angle_nonneg),
    mul_le_of_le_one_left cs_angle_nonneg (scale_mem r).2⟩

theorem bu_mem (m r) : bu m r ∈ Icc 0 2 := by
  unfold bu
  split
  · rename_i hr
    exact ⟨sub_nonneg.mpr (tu_mem hr m).2,
      by linarith [(tu_mem hr m).1, (abs_le.mp (abs_cs (angle r))).2]⟩
  · norm_num

theorem abs_bv (m r) : |bv m r| ≤ 2 := by
  unfold bv
  split
  · rename_i hr
    have h : |tv m r| ≤ 1 := by
      rw [tv, abs_mul, abs_of_nonneg (by linarith [(scale_mem r).1])]
      exact ProductBound.le_one (scale_mem r).2 (abs_nonneg _) (abs_sn _)
    exact (abs_sub ..).trans (by linarith [abs_of_mem_collar hr])
  · norm_num

def rampU (u : ℝ) := step (-0.6) (-0.2) u

theorem rampU_one {u : ℝ} (h : -0.2 ≤ u) : rampU u = 1 := step_one (by norm_num) h
theorem rampU_zero {u : ℝ} (h : u ≤ -0.6) : rampU u = 0 := step_zero (by norm_num) h
theorem rampU_mono : Monotone rampU := step_mono (by norm_num)

/-- Displacement for the pair of clasps. -/
def shift (b : ℝ → ℝ) (x u : ℝ) :=
  rampU u * b (-20 * x) - rampU (-u) * b (-(-20 * x))

theorem shift_sign (b : ℝ → ℝ) (h : |σ| = 1) {x : ℝ} (hr : σ * (-20 * x) = r) (u) :
    shift b x u = σ * (rampU (σ * u) * b r - rampU (-(σ * u)) * b (-r)) := by
  subst r
  rcases sign_cases h with rfl | rfl <;> simp [shift]

theorem abs_shift (b : ℝ → ℝ) (h : ∀ r, |b r| ≤ 2) (hz : ∀ r, r ∉ strip → b r = 0)
    (x u : ℝ) : |shift b x u| ≤ 2 := by
  have hb (u r : ℝ) : |rampU u * b r| ≤ 2 := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ rampU u from step_mem.1)]
    exact (mul_le_of_le_one_left (abs_nonneg _) step_mem.2).trans (h r)
  rw [shift]
  by_cases hx : -20 * x ∈ strip
  · rw [hz (-(-20 * x)) (fun hy => by linarith [hx.1, hy.1]), mul_zero, sub_zero]
    exact hb ..
  rw [hz _ hx, mul_zero, zero_sub, abs_neg]
  exact hb ..

def shiftU (m : ℕ) := shift (bu m)
def shiftV (m : ℕ) := shift (bv m)

theorem abs_shiftU (m x u) : |shiftU m x u| ≤ 2 :=
  abs_shift _ (fun r => by rw [abs_of_nonneg (bu_mem m r).1]; exact (bu_mem ..).2)
    (fun _ h => bu_zero h m) x u

theorem abs_shiftV (m x u) : |shiftV m x u| ≤ 2 :=
  abs_shift _ (abs_bv m) (fun _ h => bv_zero h m) x u

theorem mono_shiftU (m x) : Monotone (shiftU m x) :=
  fun _ _ h => sub_le_sub
    (mul_le_mul_of_nonneg_right (rampU_mono h) (bu_mem ..).1)
    (mul_le_mul_of_nonneg_right (rampU_mono (neg_le_neg h)) (bu_mem ..).1)

theorem shift_collar (h : |σ| = 1) {x} (hx : σ * (-20 * x) = r) (hr : r ∈ collar) (m u) :
    shiftU m x u = σ * (rampU (σ * u) * bu m r) ∧
    shiftV m x u = σ * (rampU (σ * u) * bv m r) := by
  have hn : -r ∉ strip := fun h => by linarith [hr.1, h.1]
  rw [shiftU, shiftV, shift_sign _ h hx, shift_sign (bv m) h hx, bu_zero hn, bv_zero hn]
  simp

def sheave (a b : ℝ → ℝ → ℝ) (p : R3) : R3 :=
  vec (p 0) (p 1 + a (p 0) (p 1)) (p 2 + b (p 0) (p 1))

def page (m : ℕ) := sheave (shiftU m) (shiftV m)

@[simp] theorem page_x (m p) : page m p 0 = p 0 := rfl

theorem page_quiet (m) (h : |σ| = 1)
    (h₁ : σ * (-20 * p 0) ∉ strip ∨ σ * p 1 ≤ -0.6)
    (h₂ : -(σ * (-20 * p 0)) ∉ strip ∨ -(σ * p 1) ≤ -0.6) :
    page m p = p := by
  have hs (b : ℝ → ℝ) (hb : ∀ r, r ∉ strip → b r = 0) : shift b (p 0) (p 1) = 0 := by
    have hz {r u : ℝ} (g : r ∉ strip ∨ u ≤ -0.6) : rampU u * b r = 0 :=
      g.elim (fun hr => by rw [hb _ hr, mul_zero]) (fun hu => by rw [rampU_zero hu, zero_mul])
    rw [shift_sign b h rfl, hz h₁, hz h₂, sub_self, mul_zero]
  rw [page, sheave, shiftU, shiftV, hs (bu m) (fun _ hr => bu_zero hr m),
    hs (bv m) (fun _ hr => bv_zero hr m), add_zero, add_zero, vec_eta]

def base (z : ℝ) := height z • ax + v z

def clasp (m : ℕ) (z : ℝ) := height z • ax + radial z • v (phase m z)

@[simp] theorem base_x (z) : base z 0 = height z := by simp [base, ax, v]
@[simp] theorem base_u (z) : base z 1 = cs z := by simp [base, ax, v]
@[simp] theorem base_v (z) : base z 2 = sn z := by simp [base, ax, v]
@[simp] theorem clasp_x (m z) : clasp m z 0 = height z := by simp [clasp, ax, v]
theorem clasp_u (m z) : clasp m z 1 = radial z * cs (phase m z) := by simp [clasp, ax, v]
theorem clasp_v (m z) : clasp m z 2 = radial z * sn (phase m z) := by simp [clasp, ax, v]

variable {z : ℝ}

theorem clasp_off (hz : coord z ∉ strip) (m) : clasp m z = base z := by
  rw [clasp, base, radial_one hz, one_smul, ← (off_active m (fun h => hz (active_strip h))).1.v_eq]

/-- Away from both clasp arcs the page correction is the identity. -/
theorem page_off (hz : coord z ∉ strip) (m) : page m =ᶠ[𝓝 (base z)] id := by
  obtain ⟨σ, h⟩ := branch z
  let p := base z
  have e : σ * (-20 * p 0) = coord z := by simp only [p, base_x, height, h.coord_eq]; ring
  have hc : ContinuousAt (fun q : R3 => σ * (-20 * q 0)) p := by fun_prop
  have h₁ : ∀ᶠ q in 𝓝 p, σ * (-20 * q 0) ∉ strip :=
    hc.eventually (isClosed_Icc.isOpen_compl.eventually_mem
      (show σ * (-20 * p 0) ∉ strip by rwa [e]))
  by_cases h₂ : -(σ * (-20 * p 0)) ∈ strip
  · rw [e] at h₂
    have hu : 0.6 < σ * p 1 := by
      have ha := abs_of_mem_collar (strip_collar h₂)
      rw [abs_neg] at ha
      rw [base_u]
      linarith [h.cs_ge ha]
    filter_upwards [h₁, continuousAt_const.eventually_lt
      (by fun_prop : ContinuousAt (fun q : R3 => σ * q 1) p) hu]
      with q hx hg
    exact page_quiet m h.sign (.inl hx) (.inr (neg_le_neg hg.le))
  filter_upwards [h₁, hc.neg.eventually (isClosed_Icc.isOpen_compl.eventually_mem h₂)]
    with q hx hg using page_quiet m h.sign (.inl hx) (.inl hg)

/-- At the clasp, the map is a pure translation in the page. -/
theorem page_translate (hz : coord z ∈ collar) (m)
    (hx : q 0 = 0) (hu : |q 1| ≤ 0.1) :
    page m (clasp m z + q) = base z + q := by
  obtain ⟨σ, h⟩ := branch z
  let r := coord z
  obtain ⟨hc, hs⟩ := h.phase_bend hz m
  have h₁ : clasp m z 1 = σ * tu m r := by rw [clasp_u, hc, radial, tu]; unfold r; ring
  have h₂ : clasp m z 2 = σ * tv m r := by rw [clasp_v, hs, radial, tv]; unfold r; ring
  have he : σ * (-20 * height z) = r := by rw [height]; unfold r; rw [h.coord_eq]; ring
  have hr : -0.2 ≤ σ * (clasp m z 1 + q 1) := by
    have hq : |σ * q 1| ≤ 0.1 := by rwa [abs_mul, h.sign, one_mul]
    rw [h₁, mul_add, ← mul_assoc, ← sq, sign_sq h.sign, one_mul]
    linarith only [(tu_mem hz m).1, (abs_le.mp hq).1]
  obtain ⟨eu, ev⟩ := shift_collar h.sign he hz m (clasp m z 1 + q 1)
  rw [rampU_one hr, one_mul] at eu ev
  apply vec_ext
  · simp
  · change _ + shiftU m _ _ = _
    simp [hx, eu]
    rw [h₁, bu, ite_eq_left hz]
    change _ + σ * (cs (angle (coord z)) - _) = _
    rw [h.cs_angle hz]
    linear_combination cs z * sign_sq h.sign
  · change _ + shiftV m _ _ = _
    simp [hx, ev]
    rw [h₂, bv, ite_eq_left hz, h.sn_eq]
    unfold r; ring

theorem page_clasp (m z) : page m (clasp m z) = base z := by
  by_cases hz : coord z ∈ strip
  · simpa using (page_translate (q := 0) (strip_collar hz) m rfl (by norm_num))
  rw [clasp_off hz]
  exact (page_off hz m).self_of_nhds

theorem sheave_diff {a b : ℝ → ℝ → ℝ} (ha : LocallyGevrey (Function.uncurry a))
    (hb : LocallyGevrey (Function.uncurry b)) (hm : ∀ x, Monotone (a x)) : IsDiff (sheave a b) := by
  let f x u := u + a x u
  have hm x : UniformRise 1 (f x) := UniformRise.add_id (hm x)
  have hg x : LocallyGevrey (f x) := fun _ => gevreyAt_id.add
    ((gevreyAt_const.prodMk gevreyAt_id).post (ha _))
  have hs : LocallyGevrey (sheave a b) := by
    intro p
    have ht : GevreyAt (fun q : R3 => (q 0, q 1)) p := by fun_prop
    exact gAt_vec (by fun_prop)
      (GevreyAt.add (by fun_prop) (ht.post (ha _))) (GevreyAt.add (by fun_prop) (ht.post (hb _)))
  refine ⟨hs, ?_, ?_, ?_⟩
  · intro p
    have hx d : fderiv ℝ (sheave a b) p d 0 = d 0 := entry_eq (hs _) (hasDerivAt_proj ..)
    have hv : fderiv ℝ (sheave a b) p (vec 0 0 1) = vec 0 0 1 := by
      apply along_affine (hs _) (.of_forall fun t => ?_)
      apply vec_ext <;> simp [sheave]
      exact add_right_comm ..
    let hd := (hg (p 0) (p 1)).differentiableAt.hasDerivAt
    have hu : fderiv ℝ (sheave a b) p (vec 0 1 0) 1 = deriv (f (p 0)) (p 1) := by
      apply entry_eq (hs _)
      simpa [sheave, Function.comp_def, f] using hd.comp_of_eq 0
        ((hasDerivAt_id' _).const_add (p 1)) (by simp)
    rw [detD, det_cols, hv, vol, hu]
    simpa [hx, ax] using one_pos.trans_le ((hm _).le hd)
  · intro p q h
    have e (i) := congrArg (fun r : R3 => r i) h
    have hx : p 0 = q 0 := e 0
    have hu : p 1 = q 1 := (hm (q 0)).strictMono.injective (by
      simpa [sheave, f, hx] using e 1)
    exact vec_ext hx hu (by simpa [sheave, hx, hu] using e 2)
  · intro q
    obtain ⟨u, hu⟩ := (hm _).surj (hg (q 0)).continuous (q 1)
    refine ⟨vec (q 0) u (q 2 - b (q 0) u), ?_⟩
    simp [sheave, show u + a (q 0) u = q 1 from hu]

theorem page_diff (m) : IsDiff (page m) :=
  sheave_diff
    (by intro p; unfold Function.uncurry shiftU shift rampU; fun_prop)
    (by intro p; unfold Function.uncurry shiftV shift rampU; fun_prop)
    (mono_shiftU m)

def brim (b : ℝ → ℝ) (x u : ℝ) := step 0.999 1 u * b (-20 * x)

/-- A companion page map, agreeing with the page map on the access line
but moving points only very near the planar pole or further out. -/
def guardMap (m : ℕ) := sheave (brim (bu m)) (brim (bv m))

theorem guard_diff (m) : IsDiff (guardMap m) := by
  apply sheave_diff
  · intro x; unfold Function.uncurry brim; fun_prop
  · intro x; unfold Function.uncurry brim; fun_prop
  · exact fun _ _ _ h => mul_le_mul_of_nonneg_right
      (step_mono (by norm_num) h) (bu_mem ..).1

theorem guard_pole (m x) : guardMap m (pole x) = page m (pole x) := by
  simp [guardMap, page, sheave, pole, shiftU, shiftV, shift, brim,
    rampU_one (by norm_num : (-0.2 : ℝ) ≤ 1), rampU_zero (by norm_num : (-1 : ℝ) ≤ -0.6),
    step_one (by norm_num : (0.999 : ℝ) < 1) le_rfl]

def quiet (p : R3) : Prop := (p 1) ^ 2 + (-20 * p 0) ^ 2 < 1.01

section

theorem ball_quiet (h : quiet p) : ∀ᶠ q in 𝓝 p, quiet q :=
  (isOpen_lt (by fun_prop : Continuous (fun p : R3 => (p 1) ^ 2 + (-20 * p 0) ^ 2))
    continuous_const).eventually_mem h

theorem quiet_base (z) : quiet (base z) := by
  rw [quiet, base_u, base_x, height]
  unfold cs sn
  linarith [Real.sin_sq_add_cos_sq (2 * π * z)]

theorem guard_quiet (m) (h : quiet p) : guardMap m p = p := by
  by_cases hx : -20 * p 0 ∈ strip
  · have hu : p 1 ≤ 0.999 := by
      unfold quiet at h
      by_contra! hc
      nlinarith [hx.1]
    simp [guardMap, sheave, brim, step_zero (by norm_num : (0.999 : ℝ) < 1) hu]
  simp [guardMap, sheave, brim, bu_zero hx, bv_zero hx, -neg_mul]
end

/-- Undo the page map on the clasp region while fixing the access line. -/
def unpage (m : ℕ) := Function.invFun (page m) ∘ guardMap m

theorem page_unpage (m p) : page m (unpage m p) = guardMap m p := (page_diff m).right _

theorem unpage_eq (m) (h : quiet p) (he : page m q = p) : unpage m p = q :=
  (page_diff m).bij.injective (by rw [page_unpage, guard_quiet m h, he])

theorem unpage_pole (m x) : unpage m (pole x) = pole x :=
  (page_diff m).bij.injective (by rw [page_unpage, guard_pole])

theorem unpage_good (m) : Good (unpage m) := by
  apply Good.fixed ((page_diff m).inv.comp (guard_diff m))
  intro p hp
  rw [eq_pole hp]
  exact unpage_pole ..

@[simp] theorem unpage_x (m p) : unpage m p 0 = p 0 := by
  rw [← page_x m (unpage m p), page_unpage]
  rfl

theorem unpage_plane (m) (h : quiet p) :
    unpage m p 1 = p 1 - shiftU m (p 0) (unpage m p 1) ∧
    unpage m p 2 = p 2 - shiftV m (p 0) (unpage m p 1) := by
  have e (i) := congrArg (fun p : R3 => p i) ((page_unpage m p).trans (guard_quiet m h))
  simpa [page, sheave, eq_sub_iff_add_eq] using And.intro (e 1) (e 2)

theorem unpage_base (m z) : unpage m (base z) = clasp m z :=
  unpage_eq m (quiet_base z) (page_clasp m z)

theorem shift_near_axis {u : ℝ} (hu : |u| ≤ 0.2) (b x) : shift b x u = shift b x 0 := by
  rw [shift, shift, rampU_one (abs_le.mp hu).1, rampU_one (neg_le_neg (abs_le.mp hu).2),
    neg_zero, rampU_one (by norm_num)]

end

/-! ## A clasp disk -/

def shear (p : R3) := vec (p 0 - 0.05 * p 2) (p 1) (p 2)

/-- The initial clasp disk (defined here as an ambient map).
First shear in order to put the active arcs in distinct pages,
then insert clasps by plane diffeomorphisms within those pages. -/
def skeleton (m : ℕ) := unpage m ∘ shear

variable {p q : R3}

theorem shear_v (z) : shear (v z) = base z := by
  apply vec_ext <;> simp [shear, v, height]

@[fun_prop] theorem gAt_shear : GevreyAt shear p := by unfold shear; fun_prop

theorem shear_good : Good shear := by
  apply Good.fixed
  · refine ⟨fun _ => gAt_shear, fun p => ?_, ?_⟩
    · have hc (d) : fderiv ℝ shear p d = shear d := by
        apply along_affine gAt_shear (.of_forall fun t => ?_)
        apply vec_ext <;> simp [shear]; ring
      rw [detD, det_cols, hc, hc, hc]
      simp [shear, vol, ax]
    · let inv := fun p : R3 => vec (p 0 + 0.05 * p 2) (p 1) (p 2)
      have hl : Function.LeftInverse inv shear := by intro p; simp [inv, shear]
      have hr : Function.RightInverse inv shear := by intro p; simp [inv, shear]
      exact ⟨hl.injective, hr.surjective⟩
  intro p hp
  apply vec_ext <;> simp [shear, hp.2]

/-- Near a crossing with the axis, a point of the spanning disk in the
slice `v=r` maps to the point with plane coordinates
`(u-left m r, up m r)`. -/
def left (m : ℕ) (r : ℝ) := shiftU m (-0.05 * r) 0
def up (m : ℕ) (r : ℝ) := r - shiftV m (-0.05 * r) 0

variable {m : ℕ} {σ r : ℝ}

def Cross (m : ℕ) (r : ℝ) : Prop := up m r = 0 ∧ left m r ^ 2 + r ^ 2 ≤ 1

theorem slice_off (h : |r| ∉ strip) (m) : left m r = 0 ∧ up m r = r := by
  have hx : r ∉ strip := fun hr => h (by rwa [abs_of_nonneg (by linarith [hr.1])])
  have hy : -r ∉ strip := fun hr => h (by rwa [abs_of_nonpos (by linarith [hr.1])])
  simp only [left, up, shiftU, shiftV, shift, show -20 * (-0.05 * r) = r by ring,
    bu_zero hx, bu_zero hy, bv_zero hx, bv_zero hy]
  simp

theorem slice_collar (h : |σ| = 1) (hr : σ * r ∈ collar) (m) :
    left m r = σ * (cs (angle (σ * r)) - tu m (σ * r)) ∧
    up m r = σ * tv m (σ * r) := by
  obtain ⟨hu, hv⟩ := shift_collar h (x := -0.05 * r) (by ring) hr m 0
  rw [left, up, hu, hv, mul_zero, rampU_one (by norm_num), one_mul, one_mul,
    bu, bv, ite_eq_left hr, ite_eq_left hr]
  refine ⟨rfl, ?_⟩
  linear_combination -r * sign_sq h

theorem slice_norm (h : |σ| = 1) (hr : σ * r ∈ collar) (m) :
    left m r ^ 2 + r ^ 2 =
      1 - tu m (σ * r) * (2 * cs (angle (σ * r)) - tu m (σ * r)) := by
  rw [(slice_collar h hr m).1, mul_pow, sign_sq h]
  have e := unit (angle (σ * r))
  rw [sn_angle hr, mul_pow, sign_sq h] at e
  linear_combination e

theorem Cross.direction (hc : Cross m r) (h : |σ| = 1) (hr : σ * r ∈ collar) :
    cs (bend m (σ * r)) = 1 ∧ sn (bend m (σ * r)) = 0 := by
  obtain ⟨hx, hy⟩ := hc
  rw [(slice_collar h hr m).2, tv] at hx
  rw [slice_norm h hr] at hy
  have hu : 0 ≤ tu m (σ * r) := by
    have hp : 0 < 2 * cs (angle (σ * r)) - tu m (σ * r) := by
      linarith only [(tu_mem hr m).2, cs_angle_ge hr]
    exact nonneg_of_mul_nonneg_left (by linarith only [hy]) hp
  have hs : 0 < scale (σ * r) := lt_of_lt_of_le (by norm_num) (scale_mem _).1
  have hz : σ ≠ 0 := abs_pos.mp (by rw [h]; norm_num)
  have hv := (mul_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hz)).resolve_left hs.ne'
  have hn : 0 ≤ cs (bend m (σ * r)) := nonneg_of_mul_nonneg_right hu hs
  refine ⟨(sq_eq_sq₀ hn zero_le_one).mp ?_, hv⟩
  simpa [hv] using unit (bend m (σ * r))

private theorem drop_bound {s c : ℝ} (hs : s ∈ Icc 0.05 1) (hc : 0.9 ≤ c) :
    1 - s * (2 * c - s) ≤ 0.97 ^ 2 := by
  obtain ⟨hl, hu⟩ := hs
  have hs' : 0 ≤ s := by linarith
  linear_combination (2 * s) * hc + 0.75 * hl +
    mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)

theorem choose_sign (r : ℝ) : ∃ σ, |σ| = 1 ∧ σ * r = |r| := by
  rcases le_total 0 r with hr | hr
  · exact ⟨1, by simp, by rw [one_mul, abs_of_nonneg hr]⟩
  · exact ⟨-1, by simp, by rw [neg_one_mul, abs_of_nonpos hr]⟩

theorem Cross.inside (hc : Cross m r) : left m r ^ 2 + r ^ 2 ≤ 0.97 ^ 2 := by
  by_cases hr : |r| ∈ strip
  · obtain ⟨σ, h, e⟩ := choose_sign r
    have ha : σ * r ∈ collar := e.symm ▸ strip_collar hr
    rw [slice_norm h ha, tu, (hc.direction h ha).1, mul_one]
    exact drop_bound (scale_mem _) (cs_angle_ge ha)
  obtain ⟨hx, hy⟩ := slice_off hr m
  rw [hx, ← hy, hc.1]
  norm_num

theorem Cross.eq_or_big (hc : Cross m r) : r = 0 ∨ |r| ∈ strip :=
  or_iff_not_imp_right.mpr fun hr => (slice_off hr m).2.symm.trans hc.1

theorem turns_ge (m) : (1 : ℝ) ≤ turns m := by
  exact_mod_cast (show 1 ≤ turns m from Nat.succ_pos _)

theorem Cross.unique {t D} (hc : Cross m r) (ht : Cross m t) (hD : Spacing D)
    (h : turns m * |r - t| < D) : r = t := by
  have hsmall : |r - t| < 0.01 :=
    lt_of_le_of_lt (le_mul_of_one_le_left (abs_nonneg _) (turns_ge m))
      (h.trans_le hD.small)
  rcases hc.eq_or_big with rfl | hr'
  · simpa using (ht.eq_or_big.resolve_right (fun hg => by
      rw [zero_sub, abs_neg] at hsmall; linarith [hg.1])).symm
  obtain ⟨σ, hs, e⟩ := choose_sign r
  have ha : σ * r ∈ strip := e.symm ▸ hr'
  have hd : |σ * r - σ * t| = |r - t| := by rw [← mul_sub, abs_mul, hs, one_mul]
  have hp : 0 < σ * t := by
    rw [← hd] at hsmall; linarith [ha.1, (abs_lt.mp hsmall).2]
  have hb : σ * t ∈ strip := by
    rw [← abs_of_pos hp, abs_mul, hs, one_mul]
    exact ht.eq_or_big.resolve_left (right_ne_zero_of_mul hp.ne')
  obtain ⟨ca, sa⟩ := hc.direction hs (strip_collar ha)
  obtain ⟨cb, sb⟩ := ht.direction hs (strip_collar hb)
  apply mul_left_cancel₀ (left_ne_zero_of_mul hp.ne')
  exact hD.sep ha hb (Same.of_trig (ca.trans cb.symm) (sa.trans sb.symm)) (by rwa [hd])

theorem deriv_tv_pos {r} (hr : r ∈ collar)
    (hc : cs (bend m r) = 1) (hs : sn (bend m r) = 0) :
    0 < deriv (tv m) r := by
  have hd := gAt_scale.differentiableAt.hasDerivAt.fun_mul
    ((hasDerivAt_sn _).comp r (gAt_bend hr m).differentiableAt.hasDerivAt)
  unfold tv
  rw [show (fun u => scale u * sn (bend m u)) = (fun u => scale u * (sn ∘ bend m) u) from rfl,
    hd.deriv, Function.comp_apply, hs, hc, mul_zero, zero_add, mul_one]
  exact mul_pos (by linarith [(scale_mem r).1])
    (mul_pos (by positivity) (deriv_bend_pos hr m))

theorem gAt_up : GevreyAt (up m) r := by unfold up shiftV shift rampU; fun_prop

theorem Cross.deriv_pos (hc : Cross m r) : 0 < deriv (up m) r := by
  by_cases hr : |r| ∈ strip
  · obtain ⟨σ, h, e⟩ := choose_sign r
    have ha : σ * r ∈ collar := e.symm ▸ strip_collar hr
    have he : up m =ᶠ[𝓝 r] fun t => σ * tv m (σ * t) := by
      filter_upwards [(continuousAt_const.mul continuousAt_id).eventually
        (isOpen_Ioo.eventually_mem ha)] with t ht using (slice_collar h ht m).2
    obtain ⟨hc', hs'⟩ := hc.direction h ha
    have hd : HasDerivAt (fun t => σ * tv m (σ * t))
        (deriv (tv m) (σ * r)) r := by
      have hd := (((gAt_tv ha m).differentiableAt.hasDerivAt.comp r
        ((hasDerivAt_id' r).const_mul σ)).const_mul σ)
      rw [mul_one, mul_left_comm σ _ σ, ← sq, sign_sq h, mul_one] at hd
      exact hd
    rw [he.deriv_eq, hd.deriv]
    exact deriv_tv_pos ha hc' hs'
  have he : up m =ᶠ[𝓝 r] id := by
    filter_upwards [continuousAt_id.abs.eventually
      (isClosed_Icc.isOpen_compl.eventually_mem hr)] with t ht using (slice_off ht m).2
  rw [he.deriv_eq, deriv_id]
  exact zero_lt_one

theorem skeleton_good (m) : Good (skeleton m) := (unpage_good m).comp shear_good

@[simp] theorem skeleton_x (m p) : skeleton m p 0 = p 0 - 0.05 * p 2 := unpage_x ..

theorem skeleton_v (m z) : skeleton m (v z) = clasp m z := by
  rw [skeleton, Function.comp_apply, shear_v, unpage_base]

theorem quiet_flat (hp : p ∈ flat) : quiet (shear p) := by
  rw [quiet, shear, vec_y, vec_x, hp.1]
  have : (p 1) ^ 2 + (p 2) ^ 2 ≤ 1 := hp.2
  linarith

theorem skeleton_slice (hq : quiet (shear p)) (hx : p 0 = 0) (hu : |skeleton m p 1| ≤ 0.2) :
    skeleton m p 1 = p 1 - left m (p 2) ∧ skeleton m p 2 = up m (p 2) := by
  have e : shear p 0 = -0.05 * p 2 := by simp [shear, hx]
  change |unpage m (shear p) 1| ≤ _ at hu
  rw [skeleton, Function.comp_apply, (unpage_plane m hq).2, shiftV, shift_near_axis hu,
    (unpage_plane m hq).1, shiftU, shift_near_axis hu, e]
  exact ⟨rfl, rfl⟩

theorem hit_cross (hp : p ∈ hits (skeleton m)) :
    p 1 = left m (p 2) ∧ Cross m (p 2) := by
  obtain ⟨hu, hv⟩ := mem_axis.mp hp.2
  obtain ⟨he, hf⟩ := skeleton_slice (quiet_flat hp.1) hp.1.1 (by rw [hu]; norm_num)
  have el : p 1 = left m (p 2) := sub_eq_zero.mp (he.symm.trans hu)
  exact ⟨el, hf.symm.trans hv, by rw [← el]; exact hp.1.2⟩

theorem skeleton_transverse (m) : Transverse (skeleton m) := by
  intro p hp
  have hu := (mem_axis.mp hp.2).1
  have hg := (skeleton_good m).gev p
  have E (d : R3) (hd : d 0 = 0) :
      ∀ᶠ t in 𝓝 (0 : ℝ),
        skeleton m (p + t • d) 1 = p 1 + t * d 1 - left m (p 2 + t * d 2) ∧
        skeleton m (p + t • d) 2 = up m (p 2 + t * d 2) := by
    have gc : Continuous (skeleton m) := (skeleton_good m).gev.continuous
    have c : Continuous (fun t : ℝ => |skeleton m (p + t • d) 1|) := by fun_prop
    have ht : Tendsto (fun t : ℝ => shear (p + t • d)) (𝓝 0) (𝓝 (shear p)) := by
      have c : Continuous (fun t : ℝ => shear (p + t • d)) := by unfold shear; fun_prop
      simpa using c.tendsto 0
    filter_upwards [ht.eventually (ball_quiet (quiet_flat hp.1)),
      c.continuousAt.eventually_lt continuousAt_const
      (show |skeleton m (p + (0 : ℝ) • d) 1| < 0.2 by norm_num [hu])]
      with t hq ht
    exact skeleton_slice hq (by simp [hp.1.1, hd]) ht.le
  have e₁ := E (vec 0 1 0) rfl
  have e₂ := E (vec 0 0 1) rfl
  simp only [vec_y, vec_z, mul_one, mul_zero, add_zero] at e₁ e₂
  constructor
  · rw [entry_eq hg ((((hasDerivAt_id' (0 : ℝ)).const_add (p 1)).sub_const
      (left m (p 2))).congr_of_eventuallyEq (e₁.mono fun _ h => h.1))]
    exact zero_lt_one
  · have hd := gAt_up (m := m) (r := p 2)
    have hd' := hd.differentiableAt.hasDerivAt.comp_of_eq (0 : ℝ)
      ((hasDerivAt_id' _).const_add (p 2)) (add_zero _).symm
    rw [entry_eq hg (hd'.congr_of_eventuallyEq (e₂.mono fun _ h => h.2)), mul_one]
    exact (hit_cross hp).2.deriv_pos
  · exact entry_eq hg ((hasDerivAt_const (0 : ℝ) (up m (p 2))).congr_of_eventuallyEq
      (e₁.mono fun _ h => h.2))

theorem rho_clasp (m z) : rho (clasp m z) = radial z ^ 2 := by
  rw [rho, clasp_u, clasp_v, mul_pow, mul_pow, ← mul_add, unit, mul_one]

theorem skeleton_bounds (m) (hp : p ∈ flat) :
    |skeleton m p 0| < 1 / 2 ∧ rho (skeleton m p) < 25 := by
  obtain ⟨hu, hv⟩ := coord_le_of_rho zero_le_one (by simpa using hp.2)
  constructor
  · rw [skeleton_x, hp.1, zero_sub, abs_neg, abs_mul, abs_of_pos (by norm_num)]
    linarith only [hv]
  · rw [skeleton, Function.comp_apply]
    apply lt_of_le_of_lt (rho_le_of_coord (a := 3) (b := 3) _ _) (by norm_num)
    · rw [(unpage_plane m (quiet_flat hp)).1]
      exact (abs_sub ..).trans ((add_le_add hu (abs_shiftU ..)).trans (by norm_num))
    · rw [(unpage_plane m (quiet_flat hp)).2]
      exact (abs_sub ..).trans ((add_le_add hv (abs_shiftV ..)).trans (by norm_num))

theorem skeleton_span {D} (hD : Spacing D) (m) :
    Span (skeleton m) (0.05 * (D / turns m)) where
  toGood := skeleton_good m
  core_away z := by
    rw [skeleton_v, rho_clasp]
    exact pow_le_pow_left₀ (by norm_num) (radial_mem z).1 _
  bounds _ := skeleton_bounds m
  inside p hp := by
    obtain ⟨he, hc⟩ := hit_cross hp
    rw [rho, he]
    exact hc.inside
  δ_pos := mul_pos (by norm_num) (div_pos hD.pos (lt_of_lt_of_le zero_lt_one (turns_ge m)))
  sep := by
    intro p hp q hq hn
    obtain ⟨ep, cp⟩ := hit_cross hp
    obtain ⟨eq, cq⟩ := hit_cross hq
    have h : D / turns m ≤ |p 2 - q 2| := by
      rw [div_le_iff₀ (lt_of_lt_of_le zero_lt_one (turns_ge m)), mul_comm]
      by_contra! hg
      have he := cp.unique cq hD hg
      exact hn (vec_ext (hp.1.1.trans hq.1.1.symm) (by rw [ep, eq, he]) he)
    constructor
    · linarith only [h, abs_nonneg (p 2 - q 2)]
    · rw [skeleton_x, skeleton_x, hp.1.1, hq.1.1]
      rw [show (_ - _) - _ = -(0.05 * (p 2 - q 2)) by ring, abs_neg, abs_mul,
        abs_of_pos (by norm_num)]
      exact mul_le_mul_of_nonneg_left h (by norm_num)

end VorticityPreparation.VortexWinding.Clasp

end

end OAI.MathematicalPhysics.NavierStokes
