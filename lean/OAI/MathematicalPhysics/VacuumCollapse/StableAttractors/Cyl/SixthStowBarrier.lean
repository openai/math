module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthSlab
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeCert
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EnergyNoTop
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SecondEPeriodCompact

-- internal

/-!
# Radial propagation barriers

Purely geometric argument, using `Wave.Descends` to formulate local
necessity of incoming failure from the past. For a certificate on either
cylinder we prove finite-time propagation using the linear margin in
the radial inequality. In particular, on the exterior an ancient bad
set cannot persist on the strict pre side (assuming descent there).

Also an elementary periodic height argument, e.g. to propagate high
regularity across an annulus.

Used in V E3, E4; Course.4; Stow.2–4.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl

set_option autoImplicit false
public section
noncomputable section

open Set Filter
open scoped Topology
open Wave (Descends ClockAt NoTop)

variable {g : GField} {B : Set (X 4)} {f : X 4 → ℝ}

/-- First failure argument. If f is temporal at the interface f=0 and
earlier witnesses are required on {f≤0}, failure there is impossible. -/
lemma barrier (hB : IsCompact B) (hf : ContinuousOn f B)
    (ht : ∀ x ∈ B, f x = 0 → ClockAt (g x) f x)
    (hd : ∀ x ∈ B, f x ≤ 0 → Descends (g x) B x) :
    ∀ x ∈ B, 0 < f x := by
  intro p hp
  by_contra! hp'
  have hc : IsCompact (B ∩ f ⁻¹' Iic 0) :=
    hB.of_isClosed_subset (hf.preimage_isClosed_of_isClosed hB.isClosed isClosed_Iic)
      inter_subset_left
  obtain ⟨x, ⟨hx, hx'⟩, hmin⟩ := hc.exists_isMinOn
    ⟨p, hp, hp'⟩ (continuous_apply 0).continuousOn
  rcases lt_or_eq_of_le (show f x ≤ 0 from hx') with hlt | heq
  · apply hd x hx hx' ∅ (by simp)
    filter_upwards [self_mem_nhdsWithin, hf x hx (gt_mem_nhds hlt)]
      with y hy (hy' : f y < 0) h
    exact (hmin ⟨hy, hy'.le⟩).not_gt h.1
  · apply hd x hx hx' {f} (by simpa using ht x hx heq)
    filter_upwards [self_mem_nhdsWithin] with y hy h
    have hy' : f y < 0 := heq ▸ h.2 _ (Finset.mem_singleton_self f)
    exact (hmin ⟨hy, hy'.le⟩).not_gt h.1

private lemma clock {x : X 4} (hg : Temporal (g x)) (hf : CAt 1 f x)
    (h : ∀ v : X 4, v 0 = 1 → Future (g x) dtCov v → 0 < fderiv ℝ f x v) :
    ClockAt (g x) f x := /-impl-/ by
  refine ⟨hf, hg.isTime_iff.mpr (fun v hv hne => ?_)⟩
  have hv0 : 0 < v 0 := by simpa [dtCov] using hg.dot_pos hv hne
  have hw := h ((v 0)⁻¹ • v)
    (by rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hv0.ne'])
    (hv.smul (inv_pos_of_pos hv0).le)
  rw [map_smul, smul_eq_mul] at hw
  have h' := pos_of_mul_pos_right hw (inv_pos_of_pos hv0).le
  rw [fderiv_eq_sum] at h'
  rw [dotProduct_comm]
  exact h'

/-- The threshold on `f−0.25`, value `R` at time `a`; grows in the
interior, decreases in the exterior. -/
@[expose] def propLevel (s : Side) (c a R t : ℝ) : ℝ :=
  R * Real.exp ((-s.sign * (c / 2)) * (t - a))

variable {s : Side} {I : Set ℝ} {h : Horizon} {c R : ℝ}

lemma propLevel_pos (s : Side) (c a t : ℝ) (hR : 0 < R) : 0 < propLevel s c a R t :=
  mul_pos hR (Real.exp_pos _)

lemma propLevel_self (s : Side) (c a R : ℝ) : propLevel s c a R a = R := by
  rw [propLevel, sub_self, mul_zero, Real.exp_zero, mul_one]

private lemma propLevel_reg (s : Side) (c a R : ℝ) (x : X 4) :
    CAt 1 (fun y => propLevel s c a R (y 0)) x :=
  (CAt.const _).mul (((CAt.const _).mul
    ((contDiff_apply ℝ ℝ 0).contDiffAt.sub (CAt.const _))).exp)

private lemma propLevel_der (s : Side) (c a R : ℝ) (x v : X 4) (hv : v 0 = 1) :
    fderiv ℝ (fun y => propLevel s c a R (y 0)) x v =
      propLevel s c a R (x 0) * (-s.sign * (c / 2)) := by
  have ht := hasFDerivAt_apply (𝕜 := ℝ) 0 x
  unfold propLevel
  rw [((((ht.sub_const a).const_mul _).exp).const_mul R).fderiv]
  simp only [smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, hv, mul_one, mul_assoc]

variable {k : ℕ∞}

private lemma propLevel_arith (s : Side) (r d : ℝ) (hc : 0 < c) (hr : 0 < r)
    (h : c * r ≤ -s.sign * d) :
    0 < s.sign * (r * (-s.sign * (c / 2))) - s.sign * d := by
  cases s <;> simp only [Side.sign] at * <;> linarith only [h, mul_pos hc hr]

/-- Finite-slab barrier. Require descent only in failure region; thus the bottom
or a forcing support can be excluded there by a strict gap inequality. -/
theorem Cert.propagate (hc : Cert k s g I h f c) (hk : 1 ≤ k)
    (a : ℝ) (hR : 0 < R)
    (hB : IsCompact B) (hsub : B ⊆ slab I)
    (hg : ∀ x ∈ B, Temporal (g x))
    (hd : ∀ x ∈ B, s.sign * propLevel s c a R (x 0) ≤ s.sign * (f x - 0.25) →
      Descends (g x) B x) :
    ∀ x ∈ B, s.sign * (f x - 0.25) < s.sign * propLevel s c a R (x 0) := by
  let F y := s.sign * propLevel s c a R (y 0) - s.sign * (f y - 0.25)
  have hf (x) (hx : x ∈ B) := (hc.reg x (hsub hx).2 (hsub hx).1).lower hk
  have hF x (hx : x ∈ B) : CAt 1 F x :=
    ((CAt.const _).mul (propLevel_reg s c a R x)).sub
      ((CAt.const _).mul ((hf x hx).sub (CAt.const _)))
  refine fun x hx => sub_pos.mp (barrier hB
    (fun y hy => (hF y hy).continuousAt.continuousWithinAt) ?_
    (fun y hy h => hd y hy (sub_nonpos.mp h)) x hx)
  intro y hy heq
  have hne : s.sign ≠ 0 := by cases s <;> norm_num [Side.sign]
  have hr : f y - 0.25 = propLevel s c a R (y 0) :=
    mul_left_cancel₀ hne (sub_eq_zero.mp heq).symm
  have hp := propLevel_pos s c a (y 0) hR
  have hgap : 0 ≤ gap h y :=
    le_of_not_gt fun hh =>
      (sub_pos.mp (hr.symm ▸ hp)).not_gt ((hc.lt y (hsub hy).2 (hsub hy).1).mpr hh)
  refine clock (hg y hy) (hF y hy) (fun v hv hv' => ?_)
  have hs := hc.speed y (hsub hy).2 (hsub hy).1 hgap v hv hv'
  rw [hr] at hs
  have hl := (propLevel_reg s c a R y).diff1.hasFDerivAt
  have hf' := (hf y hy).diff1.hasFDerivAt
  have hFF : HasFDerivAt F _ y :=
    (hl.const_mul s.sign).sub ((hf'.sub_const 0.25).const_mul s.sign)
  rw [hFF.fderiv,
    sub_apply, smul_apply, smul_apply, propLevel_der _ _ _ _ _ _ hv]
  exact propLevel_arith _ _ _ hc.pos hp hs

lemma Cert.propagate_inner (hc : Cert k .inner g I h f c) (hk : 1 ≤ k)
    (a : ℝ) (hR : 0 < R)
    (hB : IsCompact B) (hsub : B ⊆ slab I)
    (hg : ∀ x ∈ B, Temporal (g x))
    (hd : ∀ x ∈ B, f x - 0.25 ≤ propLevel .inner c a R (x 0) → Descends (g x) B x) :
    ∀ x ∈ B, propLevel .inner c a R (x 0) < f x - 0.25 := by
  have h := hc.propagate hk a hR hB hsub hg
  simp only [Side.sign, neg_one_mul, neg_le_neg_iff, neg_lt_neg_iff] at h
  exact h hd

lemma Cert.propagate_outer (hc : Cert k .outer g I h f c) (hk : 1 ≤ k)
    (a : ℝ) (hR : 0 < R)
    (hB : IsCompact B) (hsub : B ⊆ slab I)
    (hg : ∀ x ∈ B, Temporal (g x))
    (hd : ∀ x ∈ B, propLevel .outer c a R (x 0) ≤ f x - 0.25 → Descends (g x) B x) :
    ∀ x ∈ B, f x - 0.25 < propLevel .outer c a R (x 0) := by
  have h := hc.propagate hk a hR hB hsub hg
  simp only [Side.sign, one_mul] at h
  exact h hd

private lemma descends_window {M : Mat 4} {a b : ℝ} {x : X 4}
    (hd : Descends M B x) (ha : a < x 0) (hb : x 0 ≤ b) :
    Descends M (B ∩ {y | y 0 ∈ Icc a b}) x := by
  intro F hF
  rw [frequently_nhdsWithin_iff]
  have ht : ∀ᶠ y in 𝓝 x, a < y 0 := (continuous_apply 0).continuousAt.eventually
    (lt_mem_nhds ha)
  exact ((frequently_nhdsWithin_iff.mp (hd F hF)).and_eventually ht).mono fun y h =>
    ⟨h.1.1, h.1.2, h.2.le, h.1.1.1.le.trans hb⟩

private lemma propLevel_outer_large (t : ℝ) (hc : 0 < c) (hR : 0 < R) :
    ∃ a ≤ t, 1 ≤ propLevel .outer c t R a := by
  have hx := (tendsto_atBot_add_const_right _ (-t) tendsto_id).const_mul_atBot_of_neg
    (show -(Side.outer.sign) * (c / 2) < 0 from mul_neg_of_neg_of_pos
      (neg_lt_zero.mpr zero_lt_one) (half_pos hc))
  have he : Tendsto (propLevel .outer c t R) atBot atTop :=
    (Real.tendsto_exp_atTop.comp hx).const_mul_atTop hR
  exact ((eventually_le_atBot t).and (he.eventually (eventually_ge_atTop 1))).exists

/-- If bad points on the strict pre side must come locally from the past,
there are none. The slab need not be bounded above. -/
theorem Cert.propagate_ancient (hc : Cert k .outer g I h f c) (hk : 1 ≤ k)
    (hB : ∀ a b : ℝ, IsCompact (B ∩ {x | x 0 ∈ Icc a b}))
    (hsub : B ⊆ slab I) (hf : ∀ x ∈ B, f x ≤ 1)
    (hg : ∀ x ∈ B, Temporal (g x))
    (hd : ∀ x ∈ B, 0 < gap h x → Descends (g x) B x) :
    ∀ x ∈ B, gap h x ≤ 0 := by
  have he (x : X 4) (hx : x ∈ B) : 0 < gap h x ↔ 0 < f x - 0.25 := by
    rw [sub_pos, ← not_le, ← not_le, le_iff_lt_or_eq, le_iff_lt_or_eq,
      hc.eq x (hsub hx).2 (hsub hx).1, hc.lt x (hsub hx).2 (hsub hx).1]
  intro x hx
  by_contra! hx'
  have hp := (he x hx).mp hx'
  obtain ⟨a, ha, ha'⟩ := propLevel_outer_large (x 0) hc.pos hp
  have hl := hc.propagate_outer hk (x 0) hp (hB a (x 0)) (inter_subset_left.trans hsub)
    (fun y hy => hg y hy.1) (fun y hy hy' => by
      have hp' := (propLevel_pos _ _ _ _ hp).trans_le hy'
      refine descends_window (hd y hy.1 ((he y hy.1).mpr hp')) ?_ hy.2.2
      refine lt_of_le_of_ne hy.2.1 fun heq => ?_
      rw [heq] at ha'
      have : f y - 0.25 < 1 := (sub_lt_self _ (by norm_num)).trans_le (hf y hy.1)
      exact this.not_ge (ha'.trans hy')) x ⟨hx, ha, le_rfl⟩
  rw [propLevel_self] at hl
  exact lt_irrefl _ hl

/-! ## Periodic height argument -/

variable {L : ℝ}

/-- On a single slab, failure can't start, even at a seam whose failure
requires failure of the corresponding terminal point. -/
lemma empty_of_seam (hL : 0 < L) (hB : IsCompact B) (hp : Periodic f L)
    (hf : ∀ x ∈ B, ClockAt (g x) f x)
    (hd : ∀ x ∈ B, x 0 ≠ 0 → NoTop (g x) B x)
    (hs : ∀ x ∈ B, x 0 = 0 → x + X.cons L 0 ∈ B) :
    B = ∅ := by
  apply not_nonempty_iff_eq_empty.mp
  intro h
  obtain ⟨x, hx, hm⟩ := hB.exists_isMinOn h
    (fun x hx => (hf x hx).1.continuousAt.continuousWithinAt)
  have bad (y) (hy : y ∈ B) (hy' : f y = f x) : y 0 = 0 := by
    by_contra hn
    exact hd y hy hn f (hf y hy).1 (hf y hy).2
      (Eventually.mono self_mem_nhdsWithin fun _ hz => hy'.trans_le (hm hz))
  have h0 := bad x hx rfl
  have h1 := bad _ (hs x hx h0) (hp x)
  change x 0 + L = _ at h1
  rw [h0, zero_add] at h1
  exact hL.ne' h1

/-- Periodic failure sets must be empty if there is a periodic height
temporal at each bad point. -/
lemma empty_of_height (hL : 0 < L)
    (hB : IsCompact (B ∩ {x | x 0 ∈ Icc 0 L}))
    (hBp : Periodic (fun x => x ∈ B) L) (hp : Periodic f L)
    (hf : ∀ x ∈ B, ClockAt (g x) f x)
    (hd : ∀ x ∈ B, NoTop (g x) B x) :
    B = ∅ := /-impl-/ by
  have compact : PeriodCompact L B := ⟨hL, hBp, hB⟩
  apply not_nonempty_iff_eq_empty.mp
  intro h
  obtain ⟨x, hx, hm⟩ := compact.exists_isMinOn h hp
    (fun x hx => (hf x hx).1.continuousAt.continuousWithinAt)
  exact hd x hx f (hf x hx).1 (hf x hx).2 hm.isLocalMinOn

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl
