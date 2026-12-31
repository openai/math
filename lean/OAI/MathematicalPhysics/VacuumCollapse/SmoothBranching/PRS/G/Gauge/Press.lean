module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Gauge.Step
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Gauge.Tools

/-!
# Radial compression onto the diamond

After `Morse`, we have local coordinates giving the correct shape near
the two extreme times. Here we adjust them in the middle to obtain
the correct shape everywhere, using the radial sign.

For simplicity of Jacobian computations, we *divide* the spatial
coordinate by √H, where H is a suitable positive function.

PRS VI.A.1.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Gauge.Press

set_option autoImplicit false

noncomputable section

section
open SmoothBranching.Extensions

open _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
local notation "π" => Real.pi

open TopologicalSpace Cabinet CapWing
open scoped FastInstances FastInstances.Normed

/-! ### Criterion for scaling the spatial coordinate

Write (t,y) for the existing coordinates. After replacing y by k y,
both local invertibility and the radial sign follow if

```
 k > 0,   k + d₍rad₎ k > 0,
```

where the subscript means the derivative in the direction v
corresponding to (0,y) in the existing coordinates.
-/

section

variable {L : V 4 → V 4} {Ω k : V 4 → ℝ} {p v : V 4}

def scale (L : V 4 → V 4) (k : V 4 → ℝ) (p : V 4) :=
  tx (L p 0) (k p • sp (L p))

lemma line {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : V 4 → E}
    (diff : DifferentiableAt ℝ g p) (h : V 4) :
    HasDerivAt (fun t : ℝ => g (p + t • h)) (fderiv ℝ g p h) 0 := by
  have d : HasDerivAt (fun t : ℝ => p + t • h) h 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const h).const_add p
  exact HasFDerivAt.comp_hasDerivAt (l := g) _
    (by simpa using diff.hasFDerivAt) d

lemma criterion
    (dL : DifferentiableAt ℝ L p)
    (inj : Function.Injective (fderiv ℝ L p))
    (hv : fderiv ℝ L p v = tx 0 (sp (L p)))
    (dk : DifferentiableAt ℝ k p)
    (ds : DifferentiableAt ℝ (scale L k) p)
    (pos : 0 < k p) (radial : 0 < k p + fderiv ℝ k p v) :
    Function.Injective (fderiv ℝ (scale L k) p) ∧
    (Radial Ω L p → Radial Ω (scale L k) p) := by
  have test (h : V 4) (c : ℝ)
      (he : fderiv ℝ (scale L k) p h = tx 0 (c • sp (L p))) :
      ∃ a : ℝ, k p • h = a • v ∧ a * (k p + fderiv ℝ k p v) = c * k p := by
    have e := (line ds h).unique
      ((hasDerivAt_pi.mp (line dL h) 0).tx ((line dk h).smul (line dL h).sp))
    simp only [zero_smul, add_zero, he] at e
    have et := congrFun e.symm 0
    have ey := congrArg sp e.symm
    rw [tx_zero, tx_zero] at et
    rw [sp_tx, sp_tx] at ey
    have h₁ : k p • h = (c - fderiv ℝ k p h) • v := by
      apply inj
      rw [map_smul, map_smul, hv, ← tx_sp (fderiv ℝ L p h), ← tx_smul, ← tx_smul,
        et, mul_zero, mul_zero, sub_smul, ← ey, add_sub_cancel_right]
    refine ⟨_, h₁, ?_⟩
    have h₂ := congrArg (fderiv ℝ k p) h₁
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h₂
    linarith only [h₂]
  constructor
  · rw [injective_iff_map_eq_zero]
    intro h he
    obtain ⟨a, h₁, h₂⟩ := test h 0 (by rw [he, zero_smul, tx_zero_zero])
    rw [zero_mul, mul_eq_zero] at h₂
    rw [h₂.resolve_right radial.ne', zero_smul, smul_eq_zero] at h₁
    exact h₁.resolve_left pos.ne'
  · intro hr h he
    obtain ⟨a, h₁, h₂⟩ := test h (k p) (he.trans <| by rw [scale, sp_tx])
    have apos : 0 < a :=
      pos_of_mul_pos_left ((mul_pos pos pos).trans_eq h₂.symm) radial.le
    have e := congrArg (fderiv ℝ Ω p) h₁
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul] at e
    exact neg_of_mul_neg_right (e.trans_lt (mul_neg_of_pos_of_neg apos (hr _ hv))) pos.le

end

/-! ### Formula

Write (t,y) for the preliminary coordinates, ω for the cap scale,
T = π − t for remaining time. The new spatial coordinate is k y
with the following choice of k, using a time cutoff B and small
constant δ > 0:

```
  k = H^(-1/2)
  H = (1−B) + (B/T²) (|y|² + ω/(ω+δ))
```

(The coefficient B/T² is just zero where B is zero.)
This blends well:

```
  T² H − |y|² = (1−B) (T² − |y|²) + B ω/(ω+δ).
```

So if B ≠ 1 implies the old coordinates have the right shape,
these new coordinates automatically have the right shape everywhere.
We take B = 1 away from the time endpoints, B = 0 very near them.

For the Jacobian criterion we need

```
  0 < 2 H − d₍rad₎ H = 2 (1−B) + (B/T²) (2 q − d₍rad₎ q),
  q = ω/(ω+δ).
```

On any middle compact time interval we can select δ small to
make 2 q − d₍rad₎ q positive: this follows from the strict sign
d₍rad₎ ω < 0 at ω = 0 and compactness. Thus we can get the shape
and satisfy the criterion simultaneously.
-/

def ramp (s t : ℝ) : ℝ := Real.smoothTransition (t / s - 1)
def B (s t : ℝ) : ℝ := ramp s t * ramp s (π - t)
def W (s t : ℝ) : ℝ := B s t / (π - t)^2
def q (δ u : ℝ) : ℝ := u / (u + δ)

def H (s δ : ℝ) (z : V 4 × ℝ) : ℝ :=
  1 - B s (z.1 0) + W s (z.1 0) * (rad (sp z.1)^2 + q δ z.2)

def k (s δ : ℝ) (z : V 4 × ℝ) : ℝ := (√(H s δ z))⁻¹

def update (s δ : ℝ) (z : V 4 × ℝ) : V 4 :=
  tx (z.1 0) (k s δ z • sp z.1)

variable {s t δ : ℝ}

lemma B_mem (s t) : B s t ∈ Icc (0 : ℝ) 1 :=
  have hr x : ramp s x ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  ⟨mul_nonneg (hr _).1 (hr _).1, (mul_le_of_le_one_left (hr _).1 (hr _).2).trans (hr _).2⟩

lemma B_zero (hs : 0 < s) (h : t ≤ s ∨ π - t ≤ s) : B s t = 0 := by
  have hz (x) (hx : x ≤ s) : ramp s x = 0 :=
    Real.smoothTransition.zero_of_nonpos
      (sub_nonpos.mpr ((div_le_one hs).mpr hx))
  exact mul_eq_zero.mpr (h.imp (hz _) (hz _))

lemma B_one (hs : 0 < s) (h : 2*s ≤ t) (h' : 2*s ≤ π - t) : B s t = 1 := by
  have ho (x) (hx : 2*s ≤ x) : ramp s x = 1 :=
    Real.smoothTransition.one_of_one_le
      (le_sub_iff_add_le.mpr ((le_div_iff₀ hs).mpr (by rwa [one_add_one_eq_two])))
  rw [B, ho _ h, ho _ h', one_mul]

lemma B_middle (hs : 0 < s) (h : B s t ≠ 0) : t ∈ Ioo s (π - s) :=
  ⟨lt_of_not_ge fun e => h (B_zero hs (.inl e)),
    lt_of_not_ge fun e => h (B_zero hs (.inr (by linarith only [e])))⟩

lemma B_cd (s) : ContDiff ℝ ∞ (B s) :=
  have hr : ContDiff ℝ ∞ (ramp s) :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.div_const s).sub contDiff_const)
  hr.mul (hr.comp (contDiff_const.sub contDiff_id))

lemma W_cd (hs : 0 < s) : ContDiff ℝ ∞ (W s) := by
  refine contDiff_iff_contDiffAt.mpr fun t => ?_
  by_cases e : π = t
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [le_mem_nhds (show π - s < t from e ▸ sub_lt_self _ hs)] with x hx
    rw [W, B_zero hs (.inr (by linarith only [hx])), zero_div]
  · exact (B_cd s).contDiffAt.div
      ((contDiffAt_const.sub contDiffAt_id).pow 2) (pow_ne_zero _ (sub_ne_zero.mpr e))

lemma W_pos (hs : 0 < s) (h : B s t ≠ 0) : 0 < W s t := by
  have ht := (B_middle hs h).2.trans (sub_lt_self _ hs)
  exact div_pos ((B_mem _ _).1.lt_of_ne' h) (pow_pos (sub_pos.mpr ht) _)

lemma same {z} (h : B s (z.1 0) = 0) : update s δ z = z.1 := by
  simp [update, k, H, W, h]

lemma fit {L : V 4 → V 4} {Ω : V 4 → ℝ} {p : V 4}
    (hs : 0 < s) (hδ : 0 < δ)
    (hold : B s (L p 0) ≠ 1 → Fits Ω p (L p))
    (ho : 0 ≤ Ω p)
    (hp : 0 < H s δ (L p, Ω p)) :
    Fits Ω p (update s δ (L p, Ω p)) := by
  let t := L p 0
  let y := sp (L p)
  let z := (L p, Ω p)
  let y' := k s δ z • y
  by_cases h : B s t = 0
  · change Fits Ω p (update s δ z)
    rw [same (z := z) h]
    exact hold (h.trans_ne zero_ne_one)
  change Fits Ω p (tx t y')
  have hb := ((B_mem _ _).1.lt_of_ne' h)
  have hb' := sub_nonneg.mpr (B_mem s t).2
  have ht := B_middle hs h
  have ht₁ := hs.trans ht.1
  have ht₂ := sub_pos.mpr (ht.2.trans (sub_lt_self _ hs))

  -- Compare radius squared.
  have key :
      H s δ z * ((π - t)^2 - rad y'^2) =
        (1 - B s t) * ((π - t)^2 - rad y^2) + B s t * q δ (Ω p) := by
    have e : H s δ z * rad y'^2 = rad y^2 := by
      rw [rad_smul, k, mul_pow, sq_abs, inv_pow, Real.sq_sqrt hp.le, ← mul_assoc,
        mul_inv_cancel₀ hp.ne', one_mul]
    rw [mul_sub, e]
    change (1 - B s t + (B s t / (π - t)^2) * (rad y^2 + q δ (Ω p))) * _ - _ = _
    rw [add_mul, mul_right_comm (_ / _), div_mul_cancel₀ _ (pow_ne_zero _ ht₂.ne')]
    ring

  simp only [Fits, half, mem_ofPred, tx_zero, sp_tx]
  rcases ho.eq_or_lt with hz | hz
  · have edge : (1 - B s t) * ((π - t)^2 - rad y^2) = 0 := by
      by_cases e : B s t = 1
      · rw [e, sub_self, zero_mul]
      have he : t + rad y = π := (hold e).2.mpr hz.symm
      rw [← he, add_sub_cancel_left, sub_self, mul_zero]
    have qz : q δ (Ω p) = 0 := by rw [← hz, q, zero_div]
    rw [edge, qz, mul_zero, add_zero, mul_eq_zero, sub_eq_zero] at key
    have he := (sq_eq_sq₀ ht₂.le (rad_nonneg y')).mp (key.resolve_left hp.ne')
    rw [← he, add_sub_cancel, ← hz]
    exact ⟨⟨ht₁.le, le_rfl, sub_lt_self _ ht₁⟩, iff_of_true rfl rfl⟩
  · have edge : 0 ≤ (1 - B s t) * ((π - t)^2 - rad y^2) := by
      by_cases e : B s t = 1
      · rw [e, sub_self, zero_mul]
      have hrad : rad y ≤ π - t := le_sub_iff_add_le'.mpr (hold e).1.2.1
      exact mul_nonneg hb' (sub_nonneg.mpr (pow_le_pow_left₀ (rad_nonneg _) hrad _))
    have qp : 0 < q δ (Ω p) := div_pos hz (add_pos hz hδ)
    have pos := pos_of_mul_pos_right
      ((add_pos_of_nonneg_of_pos edge (mul_pos hb qp)).trans_eq key.symm) hp.le
    have lt := (sq_lt_sq₀ (rad_nonneg _) ht₂.le).mp (sub_pos.mp pos)
    have lt' := lt_sub_iff_add_lt'.mp lt
    exact ⟨⟨ht₁.le, lt'.le, lt.trans (sub_lt_self _ ht₁)⟩, iff_of_false lt'.ne hz.ne'⟩

/-! ### Regularity and radial derivative -/

lemma H_cd {z : V 4 × ℝ} (hs : 0 < s) (h : z.2 + δ ≠ 0) :
    ContDiffAt ℝ ∞ (H s δ) z := by
  have time : ContDiff ℝ ∞ (fun z : V 4 × ℝ => z.1 0) := t_cd.comp contDiff_fst
  exact (contDiffAt_const.sub ((B_cd s).comp time).contDiffAt).add
    (((W_cd hs).comp time).contDiffAt.mul
      ((contDiff_sq_rad.comp (contDiff_sp.comp contDiff_fst)).contDiffAt.add
        (contDiffAt_snd.div (contDiffAt_snd.add contDiffAt_const) h)))

lemma k_cd {z : V 4 × ℝ} (hs : 0 < s) (h : z.2 + δ ≠ 0) (hp : 0 < H s δ z) :
    ContDiffAt ℝ ∞ (k s δ) z :=
  ((H_cd hs h).sqrt hp.ne').inv (Real.sqrt_pos.mpr hp).ne'

lemma regular {z : V 4 × ℝ} (hs : 0 < s) (h : z.2 + δ ≠ 0) (hp : 0 < H s δ z) :
    ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ (update s δ) w := by
  filter_upwards [(continuous_snd.add continuous_const).continuousAt.eventually_ne h,
    (H_cd hs h).continuousAt.eventually (lt_mem_nhds hp)] with _ hw hp'
  exact (t_cd.comp contDiff_fst).contDiffAt.tx
    ((k_cd hs hw hp').smul (contDiff_sp.comp contDiff_fst).contDiffAt)

/-- Derivative of q at u applied to b. -/
def dq (δ u b : ℝ) := δ * b / (u + δ)^2

lemma q_line {u : ℝ → ℝ} {b} (du : HasDerivAt u b 0) (h : u 0 + δ ≠ 0) :
    HasDerivAt (fun t => q δ (u t)) (dq δ (u 0) b) 0 := by
  rw [dq, show δ * b = b * (u 0 + δ) - u 0 * b by ring]
  exact du.div (du.add_const _) h

lemma H_line {C : ℝ → V 4} {u : ℝ → ℝ} {b}
    (hs : 0 < s)
    (dc : HasDerivAt C (tx 0 (sp (C 0))) 0)
    (du : HasDerivAt u b 0) (h : u 0 + δ ≠ 0) :
    HasDerivAt (fun t => H s δ (C t, u t))
      (W s (C 0 0) * (2 * rad (sp (C 0))^2 + dq δ (u 0) b)) 0 := by
  have dt := hasDerivAt_pi.mp dc 0
  rw [tx_zero] at dt
  have time {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
      HasDerivAt (fun t => f (C t 0)) 0 0 := by
    have e := (hf.differentiable (by simp) _).hasDerivAt.comp 0 dt
    rw [mul_zero] at e
    exact e
  have dy := dc.sp
  rw [sp_tx] at dy
  have dr := ((contDiff_sq_rad (k := ∞)).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt
    0 dy
  rw [fderiv_sq_rad, ← rad_sq] at dr
  have e := ((time (B_cd s)).const_sub 1).add
    ((time (W_cd hs)).mul (dr.add (q_line du h)))
  rw [zero_mul, neg_zero, zero_add, zero_add] at e
  exact e

lemma inv_sqrt_line {f : ℝ → ℝ} {a b}
    (hf : HasDerivAt f a 0)
    (hb : HasDerivAt (fun t => (√(f t))⁻¹) b 0)
    (hp : 0 < f 0)
    (ha : 0 < 2 * f 0 - a) :
    0 < (√(f 0))⁻¹ + b := by
  have hs := Real.sqrt_pos.mpr hp
  rw [hb.unique ((hf.sqrt hp.ne').inv hs.ne')]
  field_simp
  rw [zero_mul, zero_mul, Real.sq_sqrt hp.le, mul_comm (f 0)]
  exact ha

lemma slope {L : V 4 → V 4} {Ω : V 4 → ℝ} {p v : V 4}
    (hs : 0 < s) (h : Ω p + δ ≠ 0)
    (dL : DifferentiableAt ℝ L p)
    (dΩ : DifferentiableAt ℝ Ω p)
    (dk : DifferentiableAt ℝ (fun x => k s δ (L x, Ω x)) p)
    (hv : fderiv ℝ L p v = tx 0 (sp (L p)))
    (hp : 0 < H s δ (L p, Ω p))
    (positive : B s (L p 0) ≠ 0 →
      0 < 2 * q δ (Ω p) - dq δ (Ω p) (fderiv ℝ Ω p v)) :
    0 < k s δ (L p, Ω p) + fderiv ℝ (fun x => k s δ (L x, Ω x)) p v := by
  have dc : HasDerivAt (fun t : ℝ => L (p + t • v))
      (tx 0 (sp (L (p + (0 : ℝ) • v)))) 0 := by
    rw [zero_smul, add_zero, ← hv]
    exact line dL v
  have dh := H_line hs dc (line dΩ v) (by simpa using h)
  have step := inv_sqrt_line dh (line dk v)
  simp only [zero_smul, add_zero] at step
  apply step hp
  simp only [H]
  by_cases e : B s (L p 0) = 0
  · simp [W, e]
  linarith only [(B_mem s (L p 0)).2, mul_pos (W_pos hs e) (positive e)]

/-! ### Choice of δ

For 2 q − d₍rad₎ q we can check positivity by clearing the denominator.
-/

lemma q_test {u b : ℝ} (h : 0 < u + δ) (pos : 0 < 2 * u^2 + δ * (2 * u - b)) :
    0 < 2 * q δ u - dq δ u b := by
  unfold q dq
  field_simp
  linarith only [pos]

lemma small_good {X : Type} [TopologicalSpace X] {K : Set X} (hc : IsCompact K)
    {u b : X → ℝ}
    (co : ∀ x ∈ K, ContinuousAt u x)
    (cb : ∀ x ∈ K, ContinuousAt b x)
    (strict : ∀ x ∈ K, u x = 0 → b x < 0) :
    ∀ᶠ δ in 𝓝[>] 0, ∀ x ∈ K, 0 < 2 * u x^2 + δ * (2 * u x - b x) := by
  have tube : ∀ᶠ δ in 𝓝 0, ∀ x ∈ K, 0 < δ → 0 < 2 * u x^2 + δ * (2 * u x - b x) := by
    refine hc.eventually_forall_of_forall_eventually fun x hx => ?_
    have c : ContinuousAt (fun z : ℝ × X => u z.2) (0, x) :=
      (co x hx).comp continuous_snd.continuousAt
    have c₂ : ContinuousAt (fun z : ℝ × X => 2 * u z.2 - b z.2) (0, x) :=
      (continuousAt_const.mul c).sub ((cb x hx).comp continuous_snd.continuousAt)
    by_cases e : u x = 0
    · have h : 0 < 2 * u x - b x := by simpa [e] using strict x hx e
      filter_upwards [c₂.eventually (lt_mem_nhds h)] with z hz hp
      exact add_pos_of_nonneg_of_pos (by positivity) (mul_pos hp hz)
    · have c₃ : ContinuousAt
          (fun z : ℝ × X => 2 * u z.2 ^ 2 + z.1 * (2 * u z.2 - b z.2)) (0, x) :=
        (continuousAt_const.mul (c.pow 2)).add (continuous_fst.continuousAt.mul c₂)
      have h : 0 < 2 * u x ^ 2 + 0 * (2 * u x - b x) := by
        rw [zero_mul, add_zero]
        positivity
      exact (c₃.eventually (lt_mem_nhds h)).mono fun _ hz _ => hz
  filter_upwards [tube.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with δ h hp
  exact fun x hx => h x hx hp

variable {X : Type} [TopologicalSpace X] {a : Car X} {L : Charts X}
  {r : Raw X}

def v (L : V 4 → V 4) (p : V 4) :=
  (fderiv ℝ L p).inverse (tx 0 (sp (L p)))

lemma invertible (sk : Sketch a L)
    {b x p} (hp : p ∈ (a.cap b x).area a.R) :
    (fderiv ℝ (L b x) p).IsInvertible := by
  let f := fderiv ℝ (L b x) p
  have hi : Function.Injective f.toLinearMap := sk.inj b _ _ hp
  exact ⟨ContinuousLinearEquiv.ofBijective f (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hi)), rfl⟩

lemma v_maps (sk : Sketch a L) {b x p} (hp : p ∈ (a.cap b x).area a.R) :
    fderiv ℝ (L b x) p (v (L b x) p) = tx 0 (sp (L b x p)) :=
  (invertible sk hp).self_apply_inverse _

lemma derivative_cont {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : X → V 4 → F} {x p} (h : Through f x p) :
    ContinuousAt (fun z => fderiv ℝ (f z.1) z.2) (x,p) := by
  rw [ContinuousAt, nhds_prod_eq]
  exact (h.tends.fderiv_right (m := 0) (by simp)).tendsto

lemma v_cont (sk : Sketch a L) {b x p} (hp : p ∈ (a.cap b x).area a.R) :
    ContinuousAt (fun z => v (L b z.1) z.2) (x,p) := by
  have hs := sk.smooth _ _ _ hp
  have hc : ContinuousAt (fun z => L b z.1 z.2) (x,p) := hs.ten
  have inv : ContinuousAt (fun z => (fderiv ℝ (L b z.1) z.2).inverse) (x,p) :=
    (((invertible sk hp).contDiffAt_map_inverse (n := 1)).continuousAt.comp
      (g := ContinuousLinearMap.inverse)
      (f := fun z : X × V 4 => fderiv ℝ (L b z.1) z.2) (derivative_cont hs))
  unfold v
  exact inv.clm_apply (continuousAt_const.tx hc.sp)

lemma choose_gain [Static.API] [CompactSpace X] [T2Space X]
    (ha : Prepared a r) (sk : Sketch a L) (hs : 0 < s) :
    ∃ δ > 0, ∀ b x p, p ∈ (a.cap b x).area a.R → B s (L b x p 0) ≠ 0 →
      0 < 2 * q δ ((a.cap b x).c.Ω p) -
        dq δ ((a.cap b x).c.Ω p) (fderiv ℝ (a.cap b x).c.Ω p (v (L b x) p)) := by
  refine Eventually.exists (f := 𝓝[>] (0 : ℝ))
    (eventually_and.mpr ⟨self_mem_nhdsWithin, eventually_all.mpr fun b => ?_⟩)
  let K := {z : X × V 4 |
    (z.2 ∈ (a.cap b z.1).area a.R ∧ s ≤ L b z.1 z.2 0) ∧ L b z.1 z.2 0 ≤ π - s}
  have hc : IsCompact K := by
    have band := sk.band ha b hs
    refine band.of_isClosed_subset (band.isClosed.isClosed_le
      (fun z hz => ContinuousAt.continuousWithinAt ?_) continuousOn_const) (fun _ => And.left)
    exact tendsto_pi_nhds.mp (sk.smooth _ _ _ hz.1).ten 0
  let U x := (a.cap b x).c.Ω
  have gain := small_good hc (u := fun z => U z.1 z.2)
    (b := fun z => fderiv ℝ (U z.1) z.2 (v (L b z.1) z.2))
    (fun _ hz => ((ha.ready.sweep b).scale _ _ hz.1.1).ten)
    (fun _ hz => (derivative_cont ((ha.ready.sweep b).scale _ _ hz.1.1)).clm_apply
      (v_cont sk hz.1.1))
    (fun z hz h => by
      have nv := (sk.time _ _ _ hz.1.1).2.2.not.mp
        (hz.2.trans_lt (sub_lt_self _ hs)).ne
      exact sk.radial _ _ _ ⟨hz.1.1, h⟩ nv _ (v_maps sk hz.1.1))
  filter_upwards [gain, self_mem_nhdsWithin] with δ hg hd x p hp hb
  obtain ⟨ht,ht'⟩ := B_middle hs hb
  exact q_test (add_pos_of_nonneg_of_pos ((ha.sound b x).Ω_nonneg hp) hd)
    (hg (x,p) ⟨⟨hp, ht.le⟩, ht'.le⟩)

/-! ### Assemble -/

lemma H_pos (sk : Sketch a L) {b x p} (hp : p ∈ (a.cap b x).area a.R)
    (ho : 0 ≤ (a.cap b x).c.Ω p)
    (hs : 0 < s) (hδ : 0 < δ) :
    0 < H s δ (L b x p, (a.cap b x).c.Ω p) := by
  by_cases e : B s (L b x p 0) = 0
  · simp [H, W, e]
  refine add_pos_of_nonneg_of_pos (sub_nonneg.mpr (B_mem _ _).2)
    (mul_pos (W_pos hs e) ?_)
  rcases ho.eq_or_lt with hz | hz
  · have nv := (sk.time _ _ _ hp).2.2.not.mp
      ((B_middle hs e).2.trans (sub_lt_self _ hs)).ne
    have hr : sp (L b x p) ≠ 0 := by
      intro h
      have ht := sk.radial _ _ _ ⟨hp, hz.symm⟩ nv 0 (by rw [map_zero, h, tx_zero_zero])
      rw [map_zero] at ht
      exact lt_irrefl _ ht
    exact add_pos_of_pos_of_nonneg (pow_pos (rad_pos_iff.mpr hr) _)
      (div_nonneg ho (add_nonneg ho hδ.le))
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (div_pos hz (add_pos hz hδ))

variable (a L) in
def press (s δ : ℝ) : Charts X := fun b x p =>
  update s δ (L b x p, (a.cap b x).c.Ω p)

lemma step (sk : Sketch a L) (ha : Prepared a r) {b x p} (hp : p ∈ (a.cap b x).area a.R)
    (hs : 0 < s) (hδ : 0 < δ)
    (positive : B s (L b x p 0) ≠ 0 →
      0 < 2 * q δ ((a.cap b x).c.Ω p) -
        dq δ ((a.cap b x).c.Ω p) (fderiv ℝ (a.cap b x).c.Ω p (v (L b x) p))) :
    let P := press a L s δ
    let Ω := (a.cap b x).c.Ω
    Through (P b) x p ∧ Function.Injective (fderiv ℝ (P b x) p) ∧
      (Radial Ω (L b x) p → Radial Ω (P b x) p) := by
  intro P Ω
  have hL := sk.smooth _ _ _ hp
  have hΩ := (ha.ready.sweep b).scale _ _ hp
  have pair : Through (fun i q => (L b i q, (a.cap b i).c.Ω q)) x p :=
    (Filter.Eventually.and hL hΩ).mono fun _ h => h.1.prodMk h.2
  have ho := (ha.sound b x).Ω_nonneg hp
  have h := (add_pos_of_nonneg_of_pos ho hδ).ne'
  have pos := H_pos sk hp ho hs hδ
  have smooth : Through (P b) x p :=
    pair.andThen (Through.const (regular hs h pos))

  have dL := hL.cd.differentiableAt (by simp)
  have kc := k_cd (z := (L b x p, (a.cap b x).c.Ω p)) hs h pos
  have dk := (kc.comp (f := fun z => (L b x z, (a.cap b x).c.Ω z)) p pair.cd)
    |>.differentiableAt (by simp)
  have hv := v_maps sk hp
  exact ⟨smooth, criterion dL (sk.inj _ _ _ hp) hv dk
    (smooth.cd.differentiableAt (by simp))
    (inv_pos.mpr (Real.sqrt_pos.mpr pos))
    (slope hs h dL (hΩ.cd.differentiableAt (by simp)) dk hv pos positive)⟩

lemma build [Static.API] [CompactSpace X] [T2Space X]
    (ha : Prepared a r) (sk : Sketch a L) (pt : Pointed a L) :
    ∃ P, Sketch a P ∧ Pointed a P ∧ Full a P := by
  obtain ⟨ε₀, h₀, low⟩ := sk.low
  obtain ⟨ε₁, h₁, high⟩ := pt.high
  let s := min ε₀ ε₁ / 2
  have hs : 0 < s := half_pos (lt_min h₀ h₁)
  obtain ⟨δ, hδ, gain⟩ := choose_gain ha sk hs
  let P := press a L s δ
  have full : Full a P := by
    intro b x p hp
    have ho := (ha.sound b x).Ω_nonneg hp
    refine fit hs hδ (fun ne => ?_) ho (H_pos sk hp ho hs hδ)
    rcases lt_or_ge (L b x p 0) ε₀ with lt | ge
    · exact low _ _ _ hp lt
    apply high _ _ _ hp
    by_contra! h
    have e : 2 * s = min ε₀ ε₁ := mul_div_cancel₀ _ (by norm_num)
    exact ne (B_one hs
      (e.trans_le ((min_le_left _ _).trans ge))
      (e.trans_le ((min_le_right _ _).trans (by linarith only [h]))))

  have st b x p hp := step sk ha hp hs hδ (gain b x p hp)
  refine ⟨P, sk.change ha (fun b x p hp => (st _ _ _ hp).1)
    (fun b x p hp => (st _ _ _ hp).2.1)
    (fun b x p hp nv => (st _ _ _ hp.1).2.2 (sk.radial _ _ _ hp nv))
    (fun _ _ _ => by simp [P, press, update]) ⟨s, hs, ?_⟩,
    ⟨⟨s, hs, fun _ _ _ hp _ => full _ _ _ hp⟩, ?_⟩, full⟩
  · intro b x p hp ht
    filter_upwards [(tendsto_pi_nhds.mp (sk.smooth b _ _ hp).ten 0).eventually
      (ge_mem_nhds ht)] with z hz
    exact same (B_zero hs (.inl hz))
  · intro b x
    obtain ⟨h, hc, hp, he⟩ := pt.ratio b x
    refine ⟨h, hc, hp, ?_⟩
    have hv : _ ∈ (a.cap b x).area a.R :=
      Or.inl (ha.sound b x).shape.vertex
    have ht := tendsto_pi_nhds.mp (sk.smooth b _ _ hv).ten 0
    rw [(sk.time _ _ _ hv).2.2.mpr rfl] at ht
    filter_upwards [he, ht.eventually (le_mem_nhds (sub_lt_self π hs))] with z e hz
    have pf : P b z.1 z.2 = L b z.1 z.2 :=
      same (B_zero hs (.inr (by linarith only [hz])))
    rw [pf]
    exact e

public theorem makeAPI [Static.API] : PressAPI where
  build _ ha sk pt := build ha sk pt

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.G.Gauge.Press.makeAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Gauge.Press
