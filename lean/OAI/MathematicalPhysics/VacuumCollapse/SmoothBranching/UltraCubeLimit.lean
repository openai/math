module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.CubeRegularity
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Interpolation and limits with cube bounds

A direct derivative interpolation inequality and a smooth convergence principle with
uniform affine difference bounds.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped RealArith

open Filter Set Metric Topology
open scoped FastInstances FastInstances.Normed

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {s : Set E} {f g : E → F} {x : E} {h A L : ℝ} {k : ℕ}

/-! ## Interpolation -/

/-- Interior interpolation in constant-target form. The proof tests centered differences
on a ball. Each difference lowers the order by one, approximating the corresponding
derivative of the next lower order by the mean value theorem. -/
theorem interpolate_constant (hh : 0 < h)
    (hc : ∀ y ∈ closedBall x (k*h), ContDiffAt ℝ k f y)
    (ha : ∀ y ∈ closedBall x (k*h), ‖f y‖ ≤ A)
    (T : E [×k]→L[ℝ] F)
    (hb : ∀ y ∈ closedBall x (k*h), ‖iteratedFDeriv ℝ k f y - T‖ ≤ L) :
    ‖T‖ ≤ A / h^k + L := by
  induction k generalizing f A L with
  | zero =>
    have hx : x ∈ closedBall x ((0 : ℕ)*h) := mem_closedBall_self (by simp)
    rw [pow_zero, div_one]
    apply (norm_le_norm_add_norm_sub (iteratedFDeriv ℝ 0 f x) T).trans
    rw [norm_iteratedFDeriv_zero]
    exact add_le_add (ha x hx) (hb x hx)
  | succ k ih =>
    have hx : x ∈ closedBall x ((k+1 : ℕ)*h) := mem_closedBall_self (by positivity)
    have A0 := (norm_nonneg _).trans (ha x hx)
    have L0 := (norm_nonneg _).trans (hb x hx)
    let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => E) F
    rw [← e.norm_map]
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) ?_
    intro v hv
    let w := h • v
    have hw : ‖w‖ = h := by
      rw [show w = h • v from rfl, norm_smul_of_nonneg hh.le, hv, mul_one]
    have hwn : ‖-w‖ = h := by rwa [norm_neg]
    have mem y (hy : y ∈ closedBall x (k*h)) {u} (hu : ‖u‖ = h) :
        y+u ∈ closedBall x ((k+1 : ℕ)*h) := by
      rw [mem_closedBall, dist_eq_norm] at hy ⊢
      rw [add_sub_right_comm, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      exact (norm_add_le ..).trans (add_le_add hy hu.le)
    have lt : (k : WithTop ℕ∞) < ((k+1 : ℕ) : WithTop ℕ∞) :=
      Nat.cast_lt.mpr (Nat.lt_succ_self _)
    let g := fun y => f (y+w) - f (y + -w)
    have cg y (hy : y ∈ closedBall x (k*h)) {u} (hu : ‖u‖ = h) :
        ContDiffAt ℝ k (fun z => f (z+u)) y :=
      ((hc _ (mem _ hy hu)).of_le lt.le).comp y (contDiffAt_id.add contDiffAt_const)
    have cg' y (hy : y ∈ closedBall x (k*h)) : ContDiffAt ℝ k g y :=
      (cg y hy hw).sub (cg y hy hwn)
    have ag y (hy : y ∈ closedBall x (k*h)) : ‖g y‖ ≤ A+A :=
      (norm_sub_le ..).trans (add_le_add (ha _ (mem _ hy hw)) (ha _ (mem _ hy hwn)))
    have hp : 0 < 2*h := by rarith [hh]
    have bg y (hy : y ∈ closedBall x (k*h)) :
        ‖iteratedFDeriv ℝ k g y - (2*h) • (e T v)‖ ≤ L * (2*h) := by
      have df z (hz : z ∈ closedBall x ((k+1 : ℕ)*h)) : ‖fderiv ℝ (iteratedFDeriv ℝ k f) z - e T‖ ≤ L := by
        rw [fderiv_iteratedFDeriv, Function.comp_apply]
        change ‖e _ - e T‖ ≤ _
        rw [← map_sub, e.norm_map]
        exact hb z hz
      have mv := (convex_closedBall ..).norm_image_sub_le_of_norm_fderiv_le'
        (fun z hz => (hc z hz).differentiableAt_iteratedFDeriv lt) df
        (mem _ hy hwn) (mem _ hy hw)
      rw [add_sub_add_left_eq_sub, sub_neg_eq_add, show w+w = (2*h) • v by
        rw [two_mul, add_smul], map_smul,
        norm_smul_of_nonneg hp.le, hv, mul_one] at mv
      change ‖iteratedFDeriv ℝ k ((fun z => f (z+w)) - (fun z => f (z + -w))) y - _‖ ≤ _
      rwa [iteratedFDeriv_sub_apply (cg y hy hw) (cg y hy hwn),
        iteratedFDeriv_comp_add_right, iteratedFDeriv_comp_add_right]
    have b := ih cg' ag _ bg
    rw [norm_smul_of_nonneg hp.le] at b
    refine (mul_le_mul_iff_right₀ hp).mp (b.trans_eq ?_)
    rw [pow_succ, ← div_div, mul_add, mul_assoc, mul_div_cancel₀ _ hh.ne', add_div]
    rarith

theorem interpolate_lip (hh : 0 < h)
    (hc : ∀ y ∈ closedBall x (k*h), ContDiffAt ℝ k f y)
    (ha : ∀ y ∈ closedBall x (k*h), ‖f y‖ ≤ A)
    (hL : 0 ≤ L)
    (hb : ∀ y ∈ closedBall x (k*h),
      ‖iteratedFDeriv ℝ k f y - iteratedFDeriv ℝ k f x‖ ≤ L * dist y x) :
    ‖iteratedFDeriv ℝ k f x‖ ≤ A / h^k + L * (k*h) :=
  interpolate_constant hh hc ha _ fun y hy =>
    (hb y hy).trans (mul_le_mul_of_nonneg_left hy hL)

/-- Interpolate the kth derivative at a point from values and (k+1)st derivatives on
the closed ball of radius k·h. -/
theorem interpolate_jet (hh : 0 < h)
    (hc : ∀ y ∈ closedBall x (k*h), ContDiffAt ℝ (k+1 : ℕ) f y)
    (ha : ∀ y ∈ closedBall x (k*h), ‖f y‖ ≤ A)
    (hb : ∀ y ∈ closedBall x (k*h), ‖iteratedFDeriv ℝ (k+1) f y‖ ≤ L) :
    ‖iteratedFDeriv ℝ k f x‖ ≤ A / h^k + L * (k*h) := by
  have lt : (k : WithTop ℕ∞) < ((k+1 : ℕ) : WithTop ℕ∞) :=
    Nat.cast_lt.mpr (Nat.lt_succ_self _)
  have hx : x ∈ closedBall x (k*h) := mem_closedBall_self (by positivity)
  refine interpolate_lip hh (fun y hy => (hc y hy).of_le lt.le) ha
    ((norm_nonneg _).trans (hb _ hx)) (fun y hy => ?_)
  rw [dist_eq_norm]
  refine (convex_closedBall ..).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hc z hz).differentiableAt_iteratedFDeriv lt)
    (fun z hz => ?_) hx hy
  rw [fderiv_iteratedFDeriv, Function.comp_apply, LinearIsometryEquiv.norm_map]
  exact hb z hz

namespace Ultra

variable {ι : Type*} {l : Filter ι} {fs : ι → E → F} {n : ℕ} {r η : ℝ} {M : ℕ → ℝ}

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- Passage to the limit in affine cube bounds. -/
theorem axBound_limit [l.NeBot] (hb : ∀ᶠ i in l, AxBound n s r η M (fs i))
    (hf : ∀ x ∈ s, Tendsto (fun i => fs i x) l (𝓝 (f x))) :
    AxBound n s r η M f := by
  intro b hd hm z hz zs
  refine le_of_tendsto (tendsto_cdif (x := fun i => fs i z)
    (fun _ hj => hf _ (zs hj))).norm ?_
  exact hb.mono fun _ h => h b hd hm z hz zs

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem AxBound.plus {N : ℕ → ℝ} (hf : AxBound n s r η M f) (hg : AxBound n s r η N g) :
    AxBound n s r η (fun k => M k + N k) (f + g) := by
  intro b hd hm z hz zs
  change ‖cdif b.axes (f z + g z)‖ ≤ _
  rw [cdif_add, add_mul]
  exact (norm_add_le ..).trans (add_le_add (hf b hd hm z hz zs) (hg b hd hm z hz zs))

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem AxBound.minus {N : ℕ → ℝ} (hf : AxBound n s r η M f) (hg : AxBound n s r η N g) :
    AxBound n s r η (fun k => M k + N k) (f - g) := by
  intro b hd hm z hz zs
  change ‖cdif b.axes (f z - g z)‖ ≤ _
  rw [cdif_sub, add_mul]
  exact (_root_.norm_sub_le ..).trans (add_le_add (hf b hd hm z hz zs) (hg b hd hm z hz zs))

section Interpolate

variable [CompleteSpace F]

theorem AxBound.iter_open (hf : AxBound n s r η M f)
    (hr : 0 < r) (hη : 0 < η) (hs : IsOpen s) (hk : k < n) :
    AxBound (n-k) s r η (fun d => M (d+k) / r^k) (iteratedFDeriv ℝ k f) :=
  (hf.iter hr hη (Or.inl hs) hk).congr (iteratedFDerivWithin_of_isOpen _ hs)

theorem AxBound.cdAt (hf : AxBound n s r η M f)
    (hr : 0 < r) (hη : 0 < η) (hs : IsOpen s) (hk : k < n) (hx : x ∈ s) :
    ContDiffAt ℝ k f x :=
  (hf.contDiffOn hr hη (Or.inl hs) hk).contDiffAt (hs.mem_nhds hx)

theorem AxBound.interpolate (hf : AxBound n s r η M f)
    (hr : 0 < r) (hη : 0 < η) (hs : IsOpen s) (hk : k < n)
    (hh : 0 < h) (hx : closedBall x (k*h) ⊆ s)
    (ha : ∀ y ∈ closedBall x (k*h), ‖f y‖ ≤ A) :
    ‖iteratedFDeriv ℝ k f x‖ ≤ A / h^k + max 0 (M (k+1) / r^(k+1)) * (k*h) := by
  refine interpolate_lip hh (fun y hy => hf.cdAt hr hη hs hk (hx hy))
    ha (le_max_left ..) (fun y hy => ?_)
  rw [dist_eq_norm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _))
  rw [pow_succ, ← div_div, Nat.add_comm k 1]
  exact ((hf.iter_open hr hη hs hk).mono hx).norm_sub_le_convex hr hη
    (convex_closedBall ..) (by omega) hy (mem_closedBall_self (by positivity))

end Interpolate

/-! ## Limit theorem -/

section Null

variable (hr : 0 < r) (hη : 0 < η) (hb : ∀ᶠ i in l, AxBound n s r η M (fs i))
include hr hη hb

omit [NormedSpace ℝ F] in
private theorem uniform_null {K : Set E} (hc : IsCompact K) (hv : Convex ℝ K) (hs : K ⊆ s)
    (hf : ∀ x ∈ K, Tendsto (fun i => fs i x) l (𝓝 0)) (hn : 1 ≤ n) {A : ℝ} (ha : 0 < A) :
    ∀ᶠ i in l, ∀ y ∈ K, ‖fs i y‖ ≤ A := by
  let B := max 1 (M 1 / r)
  have hp : 0 < B := one_pos.trans_le (le_max_left ..)
  obtain ⟨t, ht, hfin, hcov⟩ := hc.finite_cover_balls (div_pos (half_pos ha) hp)
  have hft : ∀ᶠ i in l, ∀ x ∈ t, dist (fs i x) 0 < A/2 :=
    (eventually_all_finite hfin).mpr fun x hx => Metric.tendsto_nhds.mp (hf x (ht hx)) _ (half_pos ha)
  filter_upwards [hb, hft] with i bi hi y hy
  obtain ⟨x, hx, d⟩ := mem_iUnion₂.mp (hcov hy)
  rw [mem_ball, dist_eq_norm, lt_div_iff₀' hp] at d
  have b := hi x hx
  rw [dist_zero_right] at b
  refine (norm_le_norm_add_norm_sub (fs i x) (fs i y)).trans ?_
  rw [norm_sub_rev]
  have a := (bi.mono hs).norm_sub_le_convex hr hη hv hn hy (ht hx)
  have lB : M 1 / r ≤ B := le_max_right ..
  rarith [a, b, d, lB * norm_nonneg (y-x)]

variable [ProperSpace E] [CompleteSpace F]

private theorem jet_null (hs : IsOpen s)
    (hf : ∀ x ∈ s, Tendsto (fun i => fs i x) l (𝓝 0)) (hk : k < n) (hx : x ∈ s) :
    Tendsto (fun z => iteratedFDeriv ℝ k (fs z.1) z.2) (l ×ˢ 𝓝 x) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨R,hR,hRs⟩ := nhds_basis_closedBall.mem_iff.mp (hs.mem_nhds hx)
  let L := max 0 (M (k+1) / r^(k+1))
  have ht : Tendsto (fun t : ℝ => k*t) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero] using h0.const_mul (k:ℝ)
  have ht' := ht.const_mul L
  rw [mul_zero] at ht'
  obtain ⟨h,hh,hkR,hkL⟩ := ((eventually_mem_nhdsWithin :
    ∀ᶠ h : ℝ in 𝓝[>] 0, h ∈ Ioi 0).and
      ((ht.eventually (ge_mem_nhds (half_pos hR))).and
        (ht'.eventually (gt_mem_nhds (half_pos hε))))).exists
  change 0 < h at hh
  have u := uniform_null hr hη hb (isCompact_closedBall x R) (convex_closedBall ..)
    hRs (fun y hy => hf y (hRs hy)) (by omega) (mul_pos (half_pos hε) (pow_pos hh k))
  filter_upwards [tendsto_fst.eventually (hb.and u),
    tendsto_snd.eventually (closedBall_mem_nhds x (half_pos hR))] with z hu hz
  have ht : closedBall z.2 (k*h) ⊆ closedBall x R := by
    intro y hy
    rw [mem_closedBall] at hy ⊢
    exact (dist_triangle ..).trans ((add_le_add (hy.trans hkR) hz).trans_eq (add_halves R))
  have i := hu.1.interpolate hr hη hs hk hh (ht.trans hRs) (fun y hy => hu.2 y (ht hy))
  rw [mul_div_cancel_right₀ _ (pow_pos hh k).ne'] at i
  rw [dist_zero_right]
  exact i.trans_lt ((add_lt_add_right hkL _).trans_eq (add_halves ε))

end Null

/-- Uniform affine difference bounds through order `n`, plus pointwise convergence, imply
smooth convergence to any order `k < n`. -/
theorem tendsCOn_of_axBound [ProperSpace E] [CompleteSpace F] [l.NeBot]
    (hr : 0 < r) (hη : 0 < η) (hs : IsOpen s)
    (hb : ∀ᶠ i in l, AxBound n s r η M (fs i))
    (hf : ∀ x ∈ s, Tendsto (fun i => fs i x) l (𝓝 (f x))) (hk : k < n) :
    TendsCOn k l fs f s := by
  have b := axBound_limit hb hf
  have c x hx := b.cdAt hr hη hs hk (x := x) hx
  have ht x (hx : x ∈ s) : Tendsto (fun i => (fs i - f) x) l (𝓝 0) := by
    simpa only [Pi.sub_apply, sub_self] using (hf x hx).sub_const (f x)
  intro x hx
  have e : ∀ᶠ z in l ×ˢ 𝓝 x, ContDiffAt ℝ k (fs z.1) z.2 := by
    filter_upwards [tendsto_fst.eventually hb, tendsto_snd.eventually (hs.mem_nhds hx)]
      with z h hz using h.cdAt hr hη hs hk hz
  refine ⟨c x hx, fun hj _ => e.mono (fun _ h => h.of_le hj), ?_⟩
  intro j hj
  have hd := jet_null hr hη (hb.mono fun _ h => h.minus b) hs ht
    ((Nat.cast_le.mp hj).trans_lt hk) hx
  have h := hd.add (((c x hx).continuousAt_iteratedFDeriv hj).tendsto.comp tendsto_snd)
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [e, tendsto_snd.eventually (hs.mem_nhds hx)] with z h hz
  rw [iteratedFDeriv_sub_apply (h.of_le hj) ((c _ hz).of_le hj)]
  exact sub_add_cancel ..

end Ultra

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
