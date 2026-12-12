import OAI.Geometry.Manifold.CylinderOrientations

/-!
Increasing diffeomorphisms of the real line can be spliced while preserving specified germs.
-/

/-! Increasing smooth profiles of one real variable. -/

namespace OAI.Geometry.Manifold.Collars

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing TangentOrientation Cutting
open Set Function Filter
open scoped _root_.Manifold ContDiff _root_.Topology

/-- A smooth increasing diffeomorphism of the line. -/
structure IncreasingDiffeo where
  fn : ℝ → ℝ
  smooth : ContDiff ℝ ∞ fn
  speed : ∀ x, 0 < deriv fn x
  onto : Surjective fn

instance : CoeFun IncreasingDiffeo fun _ => ℝ → ℝ := ⟨IncreasingDiffeo.fn⟩

namespace IncreasingDiffeo

variable (p q : IncreasingDiffeo)

lemma strict : StrictMono p := strictMono_of_deriv_pos p.speed

lemma mono : Monotone p := p.strict.monotone

lemma inj : Injective p := p.strict.injective

lemma continuous : Continuous p := p.smooth.continuous

lemma diff : Differentiable ℝ p := p.smooth.differentiable (by decide)

def iso : ℝ ≃o ℝ := p.strict.orderIsoOfSurjective _ p.onto

lemma top : Tendsto p atTop atTop := p.iso.tendsto_atTop

lemma bot : Tendsto p atBot atBot := p.iso.tendsto_atBot

lemma positive :
    Orientation.PreservesOrientation Orientation.realOrientation Orientation.realOrientation p :=
  Orientation.positive_real p.smooth p.speed

def symm : IncreasingDiffeo where
  fn := p.iso.symm
  smooth := (p.positive.inverse p.iso.left_inv p.onto).regular.contMDiff.contDiff
  speed _ := (Orientation.emitsReal_iff _).mp ((p.positive.inverse p.iso.left_inv p.onto).preserves _)
  onto := p.iso.symm.surjective

lemma right (x) : p (p.symm x) = x := p.iso.right_inv x

lemma left (x) : p.symm (p x) = x := p.iso.left_inv x

def trans : IncreasingDiffeo where
  fn := q ∘ p
  smooth := q.smooth.comp p.smooth
  speed _ := (Orientation.emitsReal_iff _).mp ((p.positive.comp q.positive).preserves _)
  onto := q.onto.comp p.onto

def refl : IncreasingDiffeo where
  fn := id
  smooth := contDiff_id
  speed := by simp
  onto := surjective_id

def affine (a b : ℝ) (ha : 0 < a) : IncreasingDiffeo where
  fn x := a * x + b
  smooth := by fun_prop
  speed := by simp [ha]
  onto y := ⟨(y-b)/a, by dsimp; field_simp; ring⟩

def translate (b : ℝ) : IncreasingDiffeo where
  fn x := x+b
  smooth := by fun_prop
  speed := by simp
  onto y := ⟨y-b, by simp⟩

lemma maps_Ioo {a b c d : ℝ} (ha : p a = c) (hb : p b = d) (x) :
    p x ∈ Ioo c d ↔ x ∈ Ioo a b := by
  rw [← ha, ← hb, mem_Ioo, p.strict.lt_iff_lt, p.strict.lt_iff_lt]

  rfl

variable {a b c d : ℝ}

def restr (ha : p a = c) (hb : p b = d) : (intervalAtlas a b).Diffeo (intervalAtlas c d) where
  toFun x := ⟨p x, (p.maps_Ioo ha hb _).mpr x.prop⟩
  invFun x := ⟨p.symm x, (p.maps_Ioo ha hb _).mp (by rw [p.right]; exact x.prop)⟩
  left_inv x := Subtype.ext (p.left x)
  right_inv x := Subtype.ext (p.right x)
  contMDiff_toFun := (localDiffeo_interval _ _ ((localDiffeo_val a b).comp p.positive.regular)).contMDiff
  contMDiff_invFun := (localDiffeo_interval _ _ ((localDiffeo_val c d).comp p.symm.positive.regular)).contMDiff

def band (ha : p (-1) = -1) (hb : p 1 = 1) : bandAtlas.Diffeo bandAtlas :=
  p.restr ha hb

lemma positive_band (ha hb) :
    Orientation.PreservesOrientation Orientation.bandOrientation Orientation.bandOrientation
      (p.band ha hb) :=
  Orientation.positive_band_val.of_comp_left Subtype.val_injective
    (Orientation.positive_band_val.comp p.positive)

def pos (ha : p 0 = 0) (hb : p 1 = 1) : unitIntervalAtlas.Diffeo unitIntervalAtlas :=
  p.restr ha hb

lemma positive_pos (ha hb) :
    Orientation.PreservesOrientation Orientation.openIntervalOrientation
      Orientation.openIntervalOrientation (p.pos ha hb) :=
  Orientation.positive_pos_val.of_comp_left Subtype.val_injective
    (Orientation.positive_pos_val.comp p.positive)

/-- Smooth convex interpolation formula with speed test. -/
lemma blend_speed (t : ℝ → ℝ) (ht : Differentiable ℝ t) (x)
    (h : t x ∈ Icc (0 : ℝ) 1)
    (k : 0 ≤ deriv t x * (q x - p x)) :
    0 < deriv (fun x => (1-t x) * p x + t x * q x) x := by
  change 0 < deriv (((fun x => 1) - t) * p.fn + t * q.fn) x
  rw [((((hasDerivAt_const x 1).sub (ht x).hasDerivAt).mul
    (p.diff x).hasDerivAt).add ((ht x).hasDerivAt.mul (q.diff x).hasDerivAt)).deriv]
  dsimp only [Pi.sub_apply]
  rcases h.1.eq_or_lt with hx|hx
  · rw [← hx]; linarith [p.speed x]
  · linarith [mul_nonneg (sub_nonneg.mpr h.2) (p.speed x).le, mul_pos hx (q.speed x)]

/-- Fixed convex interpolation is a profile. -/
def blend (t : ℝ) (h : t ∈ Icc (0 : ℝ) 1) : IncreasingDiffeo := by
  let f x := (1-t) * p x + t * q x
  have sm : ContDiff ℝ ∞ f :=
    (contDiff_const.mul p.smooth).add (contDiff_const.mul q.smooth)
  refine ⟨f, sm, fun x => blend_speed p q (fun _ => t) (by fun_prop) x h (by simp),
    sm.continuous.surjective ?_ ?_⟩
  · refine tendsto_atTop.2 fun y => ?_
    filter_upwards [p.top (eventually_ge_atTop y), q.top (eventually_ge_atTop y)] with x hp hq
    change y ≤ (1-t) * p x + t * q x
    linarith [mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr h.2),
              mul_le_mul_of_nonneg_left hq h.1]
  · refine tendsto_atBot.2 fun y => ?_
    filter_upwards [p.bot (eventually_le_atBot y), q.bot (eventually_le_atBot y)] with x hp hq
    change (1-t) * p x + t * q x ≤ y
    linarith [mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr h.2),
              mul_le_mul_of_nonneg_left hq h.1]

private lemma paste (hab : a < b) (h : p b < q a) :
    ∃ r : IncreasingDiffeo, (∀ x, x ≤ a → r x = p x) ∧ (∀ x, b ≤ x → r x = q x) := by
  have hba : 0 < b - a := by linarith
  let t x := Real.smoothTransition ((x-a)/(b-a))
  have sm : ContDiff ℝ ∞ t :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  have tl : ∀ x, x ≤ a → t x = 0 :=
    fun x hx => Real.smoothTransition.zero_of_nonpos ((div_le_iff₀ hba).mpr (by linarith))
  have tr : ∀ x, b ≤ x → t x = 1 :=
    fun x hx => Real.smoothTransition.one_of_one_le ((le_div_iff₀ hba).mpr (by linarith))
  have tm : Monotone t :=
    fun _ _ hx => Real.smoothTransition.monotone
      (div_le_div_of_nonneg_right (by linarith) hba.le)
  let f x := (1 - t x) * p x + t x * q x
  have fs : ContDiff ℝ ∞ f :=
    ((contDiff_const.sub sm).mul p.smooth).add (sm.mul q.smooth)
  have fl : ∀ x, x ≤ a → f x = p x := by intro x hx; simp [f, tl x hx]
  have fr : ∀ x, b ≤ x → f x = q x := by intro x hx; simp [f, tr x hx]
  refine ⟨⟨f, fs, ?_, ?_⟩, fl, fr⟩
  · intro x
    rcases lt_or_ge x a with hx|hx
    · have e : f =ᶠ[𝓝 x] p.fn :=
        (eventually_lt_nhds hx).mono fun y hy => fl y hy.le
      rw [e.deriv_eq]; exact p.speed x
    rcases lt_or_ge b x with hy|hy
    · have e : f =ᶠ[𝓝 x] q.fn :=
        (eventually_gt_nhds hy).mono fun y h => fr y h.le
      rw [e.deriv_eq]; exact q.speed x
    refine blend_speed p q t (sm.differentiable (by decide)) x
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩ ?_
    exact mul_nonneg tm.deriv_nonneg
      (sub_nonneg.mpr (le_trans (p.mono hy) (le_trans h.le (q.mono hx))))
  · apply fs.continuous.surjective
    · exact q.top.congr' ((eventually_ge_atTop b).mono fun x hx => (fr x hx).symm)
    · exact p.bot.congr' ((eventually_le_atBot a).mono fun x hx => (fl x hx).symm)

lemma through (hab : a < b) (hcd : c < d) :
    ∃ p : IncreasingDiffeo, p a = c ∧ p b = d := by
  let k := (d-c)/(b-a)
  refine ⟨IncreasingDiffeo.affine k (c-k*a) (div_pos (by linarith) (by linarith)), ?_, ?_⟩
  · change k*a+(c-k*a) = c; ring
  · change k*b+(c-k*a) = d
    linarith [show k * (b-a) = (d-c) from div_mul_cancel₀ _ (by linarith)]

/-- Splice two profiles, keeping their entire end rays plus germs. -/
lemma splice (hab : a < b) (h : p a < q b) :
    ∃ r : IncreasingDiffeo, ∃ l u, a < l ∧ u < b ∧
      (∀ x, x ≤ l → r x = p x) ∧ (∀ x, u ≤ x → r x = q x) := by
  obtain ⟨c, hc, hc'⟩ := exists_between h
  obtain ⟨d, hd, hd'⟩ := exists_between hc'
  let i := p.symm c
  let j := q.symm d
  have hi : a < i := p.strict.lt_iff_lt.mp (by rw [p.right]; exact hc)
  have hj : j < b := q.strict.lt_iff_lt.mp (by rw [q.right]; exact hd')
  obtain ⟨k, hk, hk'⟩ := exists_between (lt_min hi hab)
  obtain ⟨k', hk0, hk1⟩ := exists_between (max_lt (lt_of_lt_of_le hk' (min_le_right ..)) hj)
  obtain ⟨l, hl, hl'⟩ := exists_between hk
  obtain ⟨u, hu, hu'⟩ := exists_between hk1
  obtain ⟨hkk', hjk'⟩ := max_lt_iff.mp hk0
  obtain ⟨m, ml, mu⟩ := through (show l < u by linarith) hd
  have first : p k < m l := by
    rw [ml, ← p.right c]
    exact p.strict (lt_min_iff.mp hk').1
  obtain ⟨r,rl,rk⟩ := paste p m hl' first
  have next : r u < q k' := by
    rw [rk u (by linarith), mu, ← q.right d]
    exact q.strict hjk'
  obtain ⟨s, sl, su⟩ := paste r q hu next
  exact ⟨s, l, u, hl, hu', fun x hx => (sl x (by linarith)).trans (rl x hx), su⟩

lemma splice' (hab : a < b) (h : p a < q b) :
    ∃ r : IncreasingDiffeo, (∀ x, x ≤ a → r x = p x) ∧ (∀ x, b ≤ x → r x = q x) := by
  obtain ⟨r, _, _, hl, hu, L, U⟩ := p.splice q hab h
  exact ⟨r, fun x hx => L x (hx.trans hl.le), fun x hx => U x (le_trans hu.le hx)⟩

end IncreasingDiffeo

end

end OAI.Geometry.Manifold.Collars

namespace OAI.Geometry.Manifold.Collars.IncreasingDiffeo

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Function Filter _root_.Topology Skein.FramedFamily
open scoped ContDiff

variable {f : ℝ → ℝ} {x : ℝ}

private lemma blend_germ {f g t : ℝ → ℝ} (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x)
    (pf : 0 < deriv f x) (pg : 0 < deriv g x)
    (s : ContDiff ℝ ∞ t) (m : Monotone t) (T : t x ∈ Icc (0 : ℝ) 1)
    (k : f x ≤ g x) :
    ContDiffAt ℝ ∞ (fun y => (1-t y)*f y + t y*g y) x ∧
    0 < deriv (fun y => (1-t y)*f y + t y*g y) x := by
  refine ⟨by fun_prop, ?_⟩
  have d := (s.differentiable (by simp) x).hasDerivAt
  change 0 < deriv (((fun _ => 1)-t)*f + t*g) x
  rw [((((hasDerivAt_const x 1).sub d).mul (hf.differentiableAt (by simp)).hasDerivAt).add
      (d.mul (hg.differentiableAt (by simp)).hasDerivAt)).deriv]
  dsimp
  rcases T.1.eq_or_lt with hx|hx
  · rw [← hx]; linarith [mul_nonneg (m.deriv_nonneg (x := x)) (sub_nonneg.mpr k)]
  · linarith [mul_nonneg (m.deriv_nonneg (x := x)) (sub_nonneg.mpr k),
      mul_nonneg (sub_nonneg.mpr T.2) pf.le, mul_pos hx pg]

private lemma step {a b : ℝ} (h : a < b) :
    ∃ t : ℝ → ℝ, ContDiff ℝ ∞ t ∧ Monotone t ∧ (∀ y, t y ∈ Icc (0 : ℝ) 1) ∧
      (∀ y ≤ a, t y = 0) ∧ ∀ y, b ≤ y → t y = 1 := by
  have hb := sub_pos.mpr h
  exact ⟨fun y => Real.smoothTransition ((y-a)/(b-a)),
    Real.smoothTransition.contDiff.comp (by fun_prop),
    fun _ _ hy => Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) hb.le),
    fun _ => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    fun _ hy => Real.smoothTransition.zero_of_nonpos ((div_le_iff₀ hb).mpr (by linarith)),
    fun _ hy => Real.smoothTransition.one_of_one_le ((le_div_iff₀ hb).mpr (by linarith))⟩

lemma extend_germ (s : SmoothAt R R f x) (d : 0 < deriv f x) :
    ∃ p : IncreasingDiffeo, f =ᶠ[𝓝 x] p := by
  let p := translate (f x - x - 1)
  let q := translate (f x - x + 1)
  have dcts : ContinuousAt (deriv f) x :=
    ((contMDiffAt_iff_contDiffAt.mp s.atPoint).continuousAt_fderiv (by simp)).clm_apply
      (continuousAt_const (y := (1 : ℝ)))
  have ctf : ContinuousAt f x := s.continuous
  have event : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y ∧ 0 < deriv f y ∧ p y < f y ∧ f y < q y :=
    ((smoothAt_self_iff ..).mp s).and ((dcts.eventually (eventually_gt_nhds d)).and
      ((p.continuous.continuousAt.eventually_lt s.continuous (by dsimp [p, translate]; linarith)).and
      (ctf.eventually_lt q.continuous.continuousAt (by dsimp [q,translate]; linarith))))
  obtain ⟨a, e, ⟨ha, he⟩, k⟩ := mem_nhds_iff_exists_Ioo_subset.mp event
  obtain ⟨b, ab, bx⟩ := exists_between ha
  obtain ⟨c, bc, cx⟩ := exists_between bx
  obtain ⟨i, xi, ie⟩ := exists_between he
  obtain ⟨j, ij, je⟩ := exists_between ie
  obtain ⟨t, st, mt, T, tl, tr⟩ := step bc
  obtain ⟨u, su, mu, U, ul, ur⟩ := step ij
  let g y := (1-t y)*p y + t y*f y
  let h y := (1-u y)*g y + u y*q y
  have hx : f =ᶠ[𝓝 x] h := by
    filter_upwards [Ioo_mem_nhds cx xi] with y hy
    simp [g, h, tr y hy.1.le, ul y hy.2.le]
  have hl y (hy : y ≤ b) : h y = p y := by simp [g,h,tl y hy,ul y (by linarith)]
  have hr y (hy : j ≤ y) : h y = q y := by simp [h,ur y hy]
  have hh y : ContDiffAt ℝ ∞ h y ∧ 0 < deriv h y := by
    rcases lt_or_ge y b with hy|hy
    · have e : h =ᶠ[𝓝 y] p := (eventually_lt_nhds hy).mono fun z hz => hl z hz.le
      exact ⟨p.smooth.contDiffAt.congr_of_eventuallyEq e, e.deriv_eq.symm ▸ p.speed _⟩
    rcases lt_or_ge j y with jy|jy
    · have e : h =ᶠ[𝓝 y] q := (eventually_gt_nhds jy).mono fun z hz => hr z hz.le
      exact ⟨q.smooth.contDiffAt.congr_of_eventuallyEq e, e.deriv_eq.symm ▸ q.speed _⟩
    obtain ⟨fy, dy, py, qy⟩ := k (show y ∈ Ioo a e from ⟨ab.trans_le hy, jy.trans_lt je⟩)
    obtain ⟨gy, dg⟩ := blend_germ p.smooth.contDiffAt fy (p.speed y) dy st mt (T y) py.le
    exact blend_germ gy q.smooth.contDiffAt dg (q.speed y) su mu (U y)
      (by linarith [mul_nonneg (sub_nonneg.mpr (T y).2) (sub_nonneg.mpr py.le)])
  have sh := contDiff_iff_contDiffAt.mpr (fun y => (hh y).1)
  exact ⟨⟨h, sh, fun y => (hh y).2, sh.continuous.surjective
    (q.top.congr' ((eventually_ge_atTop j).mono fun y hy => (hr y hy).symm))
    (p.bot.congr' ((eventually_le_atBot b).mono fun y hy => (hl y hy).symm))⟩, hx⟩

lemma localDiffeoAt (p : IncreasingDiffeo) (x) : LocalDiffeoAt R R p x := p.positive.regular x

lemma map_ray {s t : Set ℝ} (h : LocalDiffeoAt R R f x) (e : f ⁻¹' t = s) :
    map f (𝓝[s] x) = 𝓝[t] (f x) := by
  have m : map f (𝓝 x) = 𝓝 (f x) := h.map
  rw [← e, nhdsWithin, map_inf_principal_preimage, m]
  rfl

lemma map_GE (p : IncreasingDiffeo) (x) : map p (𝓝[≥] x) = 𝓝[≥] (p x) :=
  map_ray (p.localDiffeoAt x) (Set.ext fun _ => p.strict.le_iff_le)

lemma map_LE (p : IncreasingDiffeo) (x) : map p (𝓝[≤] x) = 𝓝[≤] (p x) :=
  map_ray (p.localDiffeoAt x) (Set.ext fun _ => p.strict.le_iff_le)

lemma here_neg (x : ℝ) : LocalDiffeoAt R R (fun y : ℝ => -y) x :=
  localDiffeoAt_diffeo (A := R) (B := R) ((ContinuousLinearEquiv.neg ℝ (M := ℝ)).toDiffeomorph) x

lemma neg_GE (x : ℝ) : map Neg.neg (𝓝[≥] x) = 𝓝[≤] (-x) :=
  map_ray (here_neg x) (Set.ext fun _ => by simp)

lemma neg_LE (x : ℝ) : map Neg.neg (𝓝[≤] x) = 𝓝[≥] (-x) :=
  map_ray (here_neg x) (Set.ext fun _ => by simp)

lemma germ_cases (h : LocalDiffeoAt R R f x) :
    ∃ p : IncreasingDiffeo, (f =ᶠ[𝓝 x] p) ∨ (f =ᶠ[𝓝 x] Neg.neg ∘ p) := by
  have inj : Injective (fderiv ℝ f x) := by
    have eq : derivAt R R f x = fderiv ℝ f x := d_self ..
    rw [← eq]
    exact h.bij.1
  have d : deriv f x ≠ 0 := (map_eq_zero_iff _ inj).not.mpr one_ne_zero
  rcases lt_or_gt_of_ne d with d|d
  · obtain ⟨p, e⟩ := extend_germ ((here_neg _).smoothAt.comp h.smoothAt)
      (show 0 < deriv (-f) x by simpa using d)
    exact ⟨p, Or.inr (e.mono fun _ a => neg_eq_iff_eq_neg.mp a)⟩
  · exact (extend_germ h.smoothAt d).imp fun _ => Or.inl

lemma splice_germs {x y : ℝ} (p q : IncreasingDiffeo) (h : x < y) (le : p x < q y) :
    ∃ r : IncreasingDiffeo, (r =ᶠ[𝓝 x] p) ∧ (r =ᶠ[𝓝 y] q) :=
  let ⟨r, _, _, a, b, L, R⟩ := p.splice q h le
  ⟨r, (eventually_lt_nhds a).mono fun z hz => L z hz.le,
    (eventually_gt_nhds b).mono fun z hz => R z hz.le⟩

end

end OAI.Geometry.Manifold.Collars.IncreasingDiffeo
