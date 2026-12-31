module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Optics.Model
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Toll.SphereCap
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# An optical palette with two neutral poles

Start from the product-zone construction in SB with very narrow caps.
Replace both polar caps, keeping outside both a smooth product exterior:

* Let limiting surface gravity vanish to high order at the poles,
  strictly positive elsewhere.
* Flatten the angular field to exact high-degree radial form
  in cap coordinates.

A height monotonicity remains strict between poles, while
the linearization at both poles is neutral.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Reed

set_option autoImplicit false
noncomputable section

open SmoothBranching

open Set Filter SmoothBranching.Sphere.Optics SmoothBranching.Geometry SmoothBranching.Geometry.Neck Toll
open scoped Topology ContDiff

namespace Surgery

def cost (n : ℕ) (x : V 3) := rad (row x) ^ (2*n)

def drift (n : ℕ) (x : V 3) :=
  (rad (row x) ^ (100*n) / |x 2|) • (x 2 • x - north)

variable {n : ℕ} {x : V 3}

lemma cost_cd : ContDiff ℝ ∞ (cost n) :=
  (cd_rad_pow (even_two_mul n)).comp row.contDiff

lemma drift_cd (hx : x 2 ≠ 0) : ContDiffAt ℝ ∞ (drift n) x :=
  have cp := ((cd_rad_pow (k := ∞) (show Even (100*n) from
    ⟨50*n, by omega⟩)).comp row.contDiff).contDiffAt (x := x)
  have ch := (contDiff_apply ℝ ℝ (n := ∞) 2).contDiffAt (x := x)
  (cp.div (ch.norm ℝ hx) (abs_ne_zero.mpr hx)).smul ((ch.smul contDiffAt_id).sub contDiffAt_const)

variable {γ : ℝ}

def good (n : ℕ) (γ : ℝ) : Set (V 3) :=
  {x | x 2 ≠ 0 ∧ cost n x < 1 ∧ rad (drift n x) < 1 ∧ ¬ Outside γ x}

/-- Transition localized inside small polar neighborhoods. -/
structure Patch (n : ℕ) (γ e : ℝ) (χ : V 3 → ℝ) : Prop where
  cd : ContDiff ℝ ∞ χ
  range (x : V 3) : χ x ∈ Icc 0 1
  on {x : V 3} : ¬ Outside e x → χ x = 1
  off {x : V 3} : x ∉ good n γ → χ =ᶠ[𝓝 x] 0

lemma zone (hn : 0 < n) (hg : 0 < γ) (p : x = north ∨ x = -north) :
    good n γ ∈ 𝓝 x := by
  have z : row x = 0 := by rcases p with rfl | rfl <;> simp [row_north]
  have a : x 2 ≠ 0 := by rcases p with rfl | rfl <;> simp [north]
  have c : cost n x < 1 := by simp [cost, z, hn.ne']
  have d : rad (drift n x) < 1 := by simp [drift, z, hn.ne']
  filter_upwards [(continuous_apply 2).continuousAt.eventually (eventually_ne_nhds a),
    cost_cd.continuous.continuousAt.eventually (gt_mem_nhds c),
    (continuous_rad.continuousAt.comp (drift_cd a).continuousAt).eventually (gt_mem_nhds d),
    (continuous_rad.comp (continuous_id'.sub continuous_const)).continuousAt.eventually
      (gt_mem_nhds (show rad (x - x) < γ by simpa))] with y ya yc yd close
  refine ⟨ya, yc, yd, fun out => close.not_ge ?_⟩
  rcases p with rfl | rfl
  · exact out.1.le
  · simpa using out.2.le

lemma patch (hn : 0 < n) (hg : 0 < γ) :
    ∃ e ∈ Ioc 0 γ, ∃ χ, Patch n γ e χ := by
  obtain ⟨r, hr, rs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (zone hn hg (.inl rfl))
  obtain ⟨s, hs, ss⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (zone hn hg (.inr rfl))
  obtain ⟨e, he, h⟩ := exists_between (lt_min hg (lt_min hr hs))
  rw [lt_min_iff, lt_min_iff] at h
  let a : ContDiffBump north := ⟨e, r, he, h.2.1⟩
  let b : ContDiffBump (-north) := ⟨e, s, he, h.2.2⟩
  refine ⟨e, ⟨he, h.1.le⟩, fun x => 1 - (1 - a x) * (1 - b x), ⟨?_, ?_, ?_, ?_⟩⟩
  · exact contDiff_const.sub ((contDiff_const.sub a.contDiff).mul (contDiff_const.sub b.contDiff))
  · intro x
    exact ⟨sub_nonneg.mpr ((mul_le_of_le_one_left (sub_nonneg.mpr b.le_one) (sub_le_self _ a.nonneg)).trans
      (sub_le_self _ b.nonneg)), sub_le_self _ (mul_nonneg (sub_nonneg.mpr a.le_one)
      (sub_nonneg.mpr b.le_one))⟩
  · intro x hx
    rcases le_or_gt (rad (x - north)) e with h | h
    · rw [a.one_of_mem_closedBall]; simp
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact (norm_le_rad _).trans h
    · rw [b.one_of_mem_closedBall]; simp
      rw [Metric.mem_closedBall, dist_eq_norm, sub_neg_eq_add]
      exact (norm_le_rad _).trans (le_of_not_gt (fun h' => hx ⟨h, h'⟩))
  · intro x hx
    have ha : x ∉ tsupport (a : V 3 → ℝ) := by rw [a.tsupport_eq]; exact fun h => hx (rs h)
    have hb : x ∉ tsupport (b : V 3 → ℝ) := by rw [b.tsupport_eq]; exact fun h => hx (ss h)
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp ha,
      notMem_tsupport_iff_eventuallyEq.mp hb] with y ya yb
    simp [ya, yb]

variable {e H δ : ℝ} {l : Neck}

/-- Potential derivative cannot vanish on the product exterior.
Otherwise offset has a sphere minimum while product identity
forces its sphere derivative to be nonzero. -/
lemma positive (v : l.Valid H δ false) (prod : ProductZone e l)
    (hx : rad x = 1) (out : Outside e x) :
    0 < l.k x := by
  refine lt_of_le_of_ne (v.k x hx).1 (fun h => ?_)
  have zero : offset l x = 0 := by simp [offset, ← h]
  have c := curv_pos v.c
  have mn : IsLocalMin (offset l ∘ angle) x := by
    refine Eventually.of_forall (fun y => ?_)
    rw [Function.comp_apply, angle_eq hx, zero]
    exact div_nonneg (v.k _ (rad_angle y)).1 (by positivity)
  have nz : x ≠ 0 := rad_pos_iff.mp (by simp [hx])
  have kd : DifferentiableAt ℝ (offset l) (angle x) := by
    rw [angle_eq hx]
    unfold offset
    exact ((v.k_cd x hx).div_const _).differentiableAt (by simp)
  obtain ⟨prod', deriv⟩ := prod x hx out
  have eq := DFunLike.congr_fun mn.fderiv_eq_zero (l.B x)
  rw [fderiv_comp x kd ((contDiffAt_angle (k := 1) nz).differentiableAt one_ne_zero),
    ContinuousLinearMap.comp_apply, fderiv_angle nz, hx, inv_one, one_smul, angle_eq hx,
    v.tang x hx, zero_smul, sub_zero, deriv _ (v.tang x hx)] at eq
  rw [zero, v.flat rfl x hx] at prod'
  rw [zero_apply] at eq
  linarith

def soften (n : ℕ) (χ : V 3 → ℝ) (l : Neck) : Neck where
  c := l.c
  F := l.F
  k x := (1 - χ x) * l.k x + χ x * cost n x
  B x := (1 - χ x) • l.B x + χ x • drift n x

lemma blend {a b s M : ℝ} (hs : s ∈ Icc 0 1) (ha : a ≤ M) (hb : 0 < s → b ≤ M) :
    (1 - s) * a + s * b ≤ M := by
  rcases hs.1.eq_or_lt with h | h
  · simpa [← h] using ha
  linarith only [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hs.2),
    mul_le_mul_of_nonneg_left (hb h) hs.1]

namespace Patch

variable {χ : V 3 → ℝ} (p : Patch n γ e χ)

include p

lemma active (h : 0 < χ x) : x ∈ good n γ := by
  by_contra hm
  exact h.ne' (p.off hm).self_of_nhds

lemma cd_drift : ContDiff ℝ ∞ (fun x => χ x • drift n x) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases h : x ∈ good n γ
  · exact p.cd.contDiffAt.smul (drift_cd h.1)
  · apply (contDiffAt_const (c := (0 : V 3))).congr_of_eventuallyEq
    filter_upwards [p.off h] with y hy
    simp [hy]

lemma valid (v : l.Valid H δ false) : (soften n χ l).Valid H δ false where
  size := v.size
  radius := v.radius
  c := v.c
  k_cd x hx := ((contDiffAt_const.sub p.cd.contDiffAt).mul (v.k_cd x hx)).add
    ((p.cd.mul cost_cd).contDiffAt)
  F_cd := v.F_cd
  B_cd x hx := ((contDiffAt_const.sub p.cd.contDiffAt).smul (v.B_cd x hx)).add
    p.cd_drift.contDiffAt
  k x hx :=
    ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr (p.range x).2) (v.k x hx).1)
      (mul_nonneg (p.range x).1 (pow_nonneg (rad_nonneg _) _)),
      blend (p.range x) (v.k x hx).2 (fun h => (p.active h).2.1.le.trans v.size)⟩
  F := v.F
  B x hx := by
    refine (rad_add_le _ _).trans ?_
    rw [rad_smul, rad_smul, abs_of_nonneg (sub_nonneg.mpr (p.range x).2),
      abs_of_nonneg (p.range x).1]
    exact blend (p.range x) (v.B x hx) (fun h => (p.active h).2.2.1.le.trans v.size)
  tang x hx := by
    simp [soften, drift, v.tang x hx, dotProduct_sub, rad_eq_one.mp hx, north]
  flat := v.flat
  untilted := by simp
  lyap x hx hf hn hs := by
    have lt := v.lyap x hx hf hn hs
    change (1 - χ x) * l.B x 2 + χ x * drift n x 2 < 0
    rcases (p.range x).1.eq_or_lt with h | h
    · simpa [← h]
    refine add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr (p.range x).2) lt.le) ?_
    have nz := (p.active h).1
    have r : row x ≠ 0 := by
      intro hz
      have hx' : x = x 2 • north := by
        nth_rw 1 [← vec_row x]
        rw [hz]
        ext i; fin_cases i <;> simp [north]
      have t := v.tang x hx
      nth_rw 1 [hx'] at t
      rw [smul_dotProduct, north, single_one_dotProduct] at t
      exact mul_ne_zero nz lt.ne t
    have sq := square x
    rw [rad_eq_one.mp hx, ← rad_sq] at sq
    rw [drift, Pi.smul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    have rp := rad_pos_iff.mpr r
    exact mul_neg_of_pos_of_neg h (mul_neg_of_pos_of_neg
      (div_pos (pow_pos rp _) (abs_pos.mpr nz))
      (by rw [north, Pi.single_eq_same]; linarith only [sq, sq_pos_of_pos rp]))

lemma pos (v : l.Valid H δ false) (prod : ProductZone e l)
    (hx : rad x = 1) (band : |x 2| < 1) :
    0 < (soften n χ l).k x := by
  change 0 < (1 - χ x) * l.k x + χ x * cost n x
  rcases (p.range x).1.eq_or_lt with h | h
  · simp only [← h, sub_zero, one_mul, zero_mul, add_zero]
    exact positive v prod hx (by_contra fun no => zero_ne_one' ℝ (h.trans (p.on no)))
  · have sq := square x
    rw [rad_eq_one.mp hx, ← rad_sq] at sq
    have rp : 0 < rad (row x) := (rad_nonneg _).lt_of_ne
      (by intro hz; rw [← hz] at sq; linarith only [sq, (sq_lt_one_iff_abs_lt_one _).mpr band])
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr (p.range x).2) (v.k x hx).1)
      (mul_pos h (pow_pos rp _))

lemma product (small : e ≤ γ) (prod : ProductZone e l) :
    ProductZone γ (soften n χ l) := by
  intro x hx out
  have off := p.off (x := x) (fun good => good.2.2.2 out)
  have w : (soften n χ l).B x = l.B x := by simp [soften, off.self_of_nhds]
  have k : offset (soften n χ l) =ᶠ[𝓝 x] offset l := by
    filter_upwards [off] with y hy
    simp [offset, soften, hy]
  rw [w, k.self_of_nhds, k.fderiv_eq]
  exact prod _ hx ⟨small.trans_lt out.1, small.trans_lt out.2⟩

lemma palette {f : ℝ → Neck} (small : e ≤ γ) (q : Palette e H δ false f) :
    Palette γ H δ false (fun c => soften n χ (f c)) where
  size := q.size
  δ_pos := q.δ_pos
  small := q.small.trans small
  c := q.c
  valid c hc := p.valid (q.valid c hc)
  product c hc := p.product small (q.product c hc)
  k_cd c hc x hx := ((contDiffAt_const.sub (p.cd.comp contDiff_snd).contDiffAt).mul
    (q.k_cd c hc x hx)).add ((p.cd.mul cost_cd).comp contDiff_snd).contDiffAt
  B_cd c hc x hx := ((contDiffAt_const.sub (p.cd.comp contDiff_snd).contDiffAt).smul
    (q.B_cd c hc x hx)).add (p.cd_drift.comp contDiff_snd).contDiffAt
  F_cd := q.F_cd

end Patch
end Surgery

/-- Polar shape for both neutral poles. -/
public structure Mellow (n : ℕ) (l : Neck) : Prop where
  pos (θ : V 3) : rad θ = 1 → |θ 2| < 1 → 0 < l.k θ
  cap (p : Bool) : ∀ᶠ x in 𝓝 (0 : V 2),
    l.k (capP p x) = rad x ^ (2*n) ∧
    row (l.B (capP p x)) = (mark p * rad x ^ (100*n)) • x

open Surgery in
public theorem exists_mellow {γ : ℝ} (hg : γ ∈ Ioc 0 1) {n : ℕ} (hn : 0 < n) :
    ∃ H δ f, Palette γ H δ false f ∧ (∀ c ∈ Curv, Mellow n (f c)) := by
  obtain ⟨e, he, χ, p⟩ := patch hn hg.1
  obtain ⟨H, δ, f, book, -⟩ := exists_book ⟨he.1, he.2.trans hg.2⟩ false 0
  have q := book.page 0
  refine ⟨H, δ, _, p.palette he.2 q, fun c hc =>
    ⟨fun _ => p.pos (q.valid c hc) (q.product c hc), fun b => ?_⟩⟩
  have unit : rad (0 : V 2) < 1 := by simp
  have top := (continuous_rad.continuousAt.comp
    ((cd_capP b unit).continuousAt.sub continuousAt_const)).eventually
    (gt_mem_nhds (show rad (capP b 0 - mark b • north) < e by simpa [capP_zero] using he.1))
  filter_upwards [top, continuous_rad.continuousAt.eventually (gt_mem_nhds unit)] with x hx u
  have on : χ (capP b x) = 1 := by
    refine p.on (fun out => hx.not_ge ?_)
    cases b
    · simpa using out.2.le
    · simpa using out.1.le
  constructor
  · simp [soften, cost, on, row_capP]
  · simp [soften, drift, on, row_capP, row_north, smul_smul]
    have hp := capP_pos b u
    rw [← one_mul |capP b x 2|, ← mark_abs b, ← abs_mul, abs_of_pos hp]
    rw [div_mul_eq_mul_div]
    congr 1
    rw [div_eq_iff hp.ne']
    linear_combination - (rad x ^ (100*n) * capP b x 2) * mark_sq b

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Reed
