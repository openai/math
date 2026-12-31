module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Hinge.Strong
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Intrinsic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Hinge.Hessian
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.RigNSeat
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.VSeam
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBicharFlight

/-!
# Strong hinges (Nh)

Derive the Hessian inequalities from strong contraction/expansion and
the parabolic curvature on a center curve.

The main algebra:

* Linearized angle matching in a stable and unstable graph gives two
  identities, `Rift.blocks`. In particular, if `R` is the gap between
  their slopes and `G, J` the stable-forward and unstable-backward
  steps, then the mixed block satisfies `B (1-GJ) = -R J`.
* With very strong contraction/expansion and approximately isotropic
  large positive `R`, we deduce that `B` is tiny, `D` is large positive,
  and that negative curvature on the center gives a large negative
  longitudinal Hessian even after paying for the transverse slope.
* `sharp` gives finite sufficient conditions on return germs.
  From there to `asymptotic_sharp` we convert bases and pass
  from asymptotic smallness conditions.

Section coordinates and slide stability:

* `sections` gives the validity of our cut coordinates.
* `makeSlide` lets us move the hinge to another time close by,
  by stability of flight and leg and openness of the inequalities.

`makeStrong` puts this all together to certify a hinge.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Hinge

set_option autoImplicit false
noncomputable section

section

open Hb Filter Function
open scoped ContDiff Topology RealInnerProductSpace
open scoped FastInstances Fast

open ContinuousLinearMap renaming map_zero → cmap_zero, map_add → cmap_add,
  map_smul → cmap_smul, map_neg → cmap_neg, map_sub → cmap_sub

/-! ## Transverse splitting -/

lemma alpha_zero (m : Phase) : alpha 0 m = m.1.1 := by simp [alpha_apply, pair]

/-- Transverse graph with angle `K`. -/
def wing (K : Block) : Side →L[ℝ] Phase :=
  let p := plane.toContinuousLinearMap
  (ContinuousLinearMap.prod 0 p).prod (p.comp K)

lemma wing_apply (K : Block) (x : Side) :
    wing K x = ((0, plane x), plane (K x)) := rfl

lemma wing_alpha (K : Block) (x : Side) : alpha 0 (wing K x) = 0 :=
  alpha_zero _

structure Rift (f : Phase → Phase) (K U G J : Block) : Prop where
  stable : ∀ x, step f 0 (wing K x) = wing K (G x)
  unstable : ∀ x, step f 0 (wing U (J x)) = wing U x

def wings (K U : Block) : Wings →L[ℝ] Phase := (wing K).coprod (wing U)

lemma wings_apply (K U : Block) (x y : Side) :
    wings K U (x, y) = wing K x + wing U y := rfl

lemma wings_pos (K U : Block) (x y : Side) :
    (wings K U (x, y)).1.2 = plane (x + y) :=
  (plane.map_add x y).symm

section

variable {f : Phase → Phase} {K U G J : Block}

lemma plane_sum_zero {x y : Side} (h : plane (x + y) = 0) : x = -y :=
  eq_neg_of_add_eq_zero_left (plane.injective (h.trans (map_zero plane).symm))

lemma Rift.split (h : Rift f K U G J) (hi : Injective (U - K : Block)) :
    Split f 0 G J (wings K U) := by
  constructor
  · rw [clm_inj]
    rintro ⟨x, y⟩ he
    have hx : x = -y := plane_sum_zero (by rw [← wings_pos K U, he]; rfl)
    have ha : plane (K x) + plane (U y) = 0 := congrArg Prod.snd he
    rw [hx, cmap_neg, add_comm, ← plane.map_add] at ha
    have hy := plane_sum_zero ha
    rw [neg_neg, ← sub_eq_zero] at hy
    have : y = 0 := hi (hy.trans (cmap_zero (U - K)).symm)
    rw [hx, this, neg_zero]
    rfl
  · rintro ⟨x, y⟩
    rw [wings_apply, cmap_add, wing_alpha, wing_alpha, add_zero]
  · intro x y
    rw [wings_apply, wings_apply, cmap_add, h.stable, h.unstable]

lemma twist (h : Split f 0 G J (wings K U)) (hg : ‖G‖ < 1) (hj : ‖J‖ < 1) :
    Twist f 0 := by
  rw [Twist, clm_inj]
  intro p hp
  obtain ⟨x, y, he⟩ := h.all (alpha_zero (0, p))
  obtain ⟨z, rfl⟩ := h.inv_backward.surjective y
  have hx : x = -J z := plane_sum_zero (by rw [← wings_pos K U, he]; rfl)
  have hz : G x = -z :=
    plane_sum_zero (by rw [← wings_pos K U, ← h.move, he]; exact hp)
  have hx' : x = 0 := by
    by_contra hn
    have hn' : z ≠ 0 := fun e => hn (by rw [hx, e, cmap_zero, neg_zero])
    have hxg := block_contract hg hn
    rw [hz, norm_neg, hx, norm_neg] at hxg
    exact hxg.not_ge (block_contract hj hn').le
  have : J z = 0 := by rw [← neg_zero, ← hx', hx, neg_neg]
  rw [hx', this, Prod.mk_zero_zero, cmap_zero] at he
  exact congrArg Prod.snd he.symm

variable {H : Form} {j : Ends →L[ℝ] Phase}

lemma Jacobi.wing (h : Jacobi f 0 H j) {x y : Side}
    (he : step f 0 (Hinge.wing K x) = Hinge.wing K y) :
    K x = -(A 0 H x + B 0 H y) ∧ K y = adj (B 0 H) x + C H y := by
  have ha := h.angles _ _ x y (wing_alpha ..) he rfl rfl
  rwa [wing_apply, wing_apply, plane.symm_apply_apply, plane.symm_apply_apply] at ha

lemma Rift.blocks (h : Rift f K U G J) (hj : Jacobi f 0 H j) :
    B 0 H = B 0 H * (G * J) - (U - K) * J ∧
    D 0 H = U - K - (B 0 H * G + adj (B 0 H) * J) := by
  constructor <;> refine ContinuousLinearMap.ext fun x => ?_
  · change B 0 H x = B 0 H (G (J x)) - (U (J x) - K (J x))
    rw [(hj.wing (h.unstable x)).1, (hj.wing (h.stable (J x))).1]
    abel
  · change A 0 H x + C H x =
      U x - K x - (B 0 H (G x) + adj (B 0 H) (J x))
    rw [(hj.wing (h.unstable x)).2, (hj.wing (h.stable x)).1]
    abel

end

/-! ## Quantitative Hessian bounds -/

/-- The graph slope difference `R=U-K` is approximately isotropic of size
`Δ⁻¹`; both stable forward and unstable backward blocks are tiny. -/
structure Gap (R G J : Block) (Δ ε : ℝ) : Prop where
  pos : 0 < Δ
  small : Δ < 1/16
  epos : 0 < ε
  ele : ε ≤ 1
  diff : ‖Δ • R - 1‖ < 1/4
  g : ‖G‖ ≤ Δ * ε / 8
  j : ‖J‖ ≤ Δ * ε / 8

section

variable {Δ ε : ℝ} {R G J T b : Block}

/-- Consequences of approximate isotropy (also for the diagonal block). -/
lemma isotropic (hd : 0 < Δ) (hd' : Δ < 1/16) (h : ‖Δ • T - 1‖ < 1/2) :
    Larger T 2 ∧ Δ * ‖T‖ ≤ 2 := by
  constructor
  · intro x hx
    have hx' := inner_bound (1 - Δ • T) x
    rw [hx, one_pow, mul_one, norm_sub_rev] at hx'
    change ⟪x, x - Δ • T x⟫ ≤ _ at hx'
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hx] at hx'
    apply lt_of_mul_lt_mul_left _ hd.le
    linarith only [hx', h, hd']
  · have he := norm_add_le (Δ • T - 1) 1
    rw [sub_add_cancel, norm_one, norm_smul_of_nonneg hd.le] at he
    linarith only [he, h]

namespace Gap

variable (h : Gap R G J Δ ε)
include h

lemma iso : Larger R 2 ∧ Δ * ‖R‖ ≤ 2 :=
  isotropic h.pos h.small (h.diff.trans (by norm_num))

lemma injective : Injective R := by
  refine (clm_inj _).mpr fun x hx => ?_
  by_contra hn
  have ht := h.iso.1.lt hn
  rw [hx, inner_zero_right] at ht
  exact ht.not_ge (by positivity)

lemma half : Δ * ε / 8 < 1/2 := by
  have he := mul_le_of_le_one_right h.pos.le h.ele
  linarith only [he, h.small]

lemma g' : ‖G‖ < 1 := lt_of_le_of_lt h.g (h.half.trans (by norm_num))
lemma j' : ‖J‖ < 1 := lt_of_le_of_lt h.j (h.half.trans (by norm_num))

lemma tiny (hb : b = b * (G * J) - R * J) : ‖b‖ < ε := by
  have hj := h.j.trans h.half.le
  have he : ‖b‖ ≤ ‖b‖ * (1 * (1/2)) + ‖R‖ * (Δ * ε / 8) := calc
    ‖b‖ = ‖b * (G * J) - R * J‖ := congrArg norm hb
    _ ≤ _ := norm_sub_le_of_le
      (norm_mul_le_of_le le_rfl (norm_mul_le_of_le h.g'.le hj))
      (norm_mul_le_of_le le_rfl h.j)
  linarith only [he, mul_le_mul_of_nonneg_right h.iso.2 h.epos.le, h.epos]

lemma diagonal (hb : ‖b‖ < ε)
    (ht : T = R - (b * G + adj b * J)) :
    Larger T 2 ∧ Δ * ‖T‖ ≤ 2 := by
  apply isotropic h.pos h.small
  have hb' := hb.le.trans h.ele
  have ha := (norm_adj b).le.trans hb'
  have hc := norm_add_le_of_le
    (norm_mul_le_of_le hb' h.g'.le) (norm_mul_le_of_le ha h.j'.le)
  rw [ht, smul_sub, sub_right_comm]
  apply lt_of_le_of_lt (norm_sub_le ..)
  rw [norm_smul_of_nonneg h.pos.le]
  linarith only [mul_le_mul_of_nonneg_left hc h.pos.le, h.small, h.diff]

end Gap

/-! The transverse correction costs at most `(‖T‖+2‖b‖)‖x‖²`. -/

lemma axial {a M c : ℝ} {x : Side} (hd : 0 < Δ) (hd' : Δ < 1/16)
    (ht : Δ * ‖T‖ ≤ 2) (hb : ‖b‖ ≤ 1)
    (hx : ‖x‖ ≤ M) (hc : Δ * c < -(20 + 4 * M^2))
    (ha : c + (⟪x, T x⟫ + 2 * ⟪x, b x⟫) = a) :
    a < -10 * ‖T‖ := by
  have he : Δ * (‖T‖ + 2 * ‖b‖) ≤ 4 := by
    linarith only [ht, mul_le_mul_of_nonneg_left hb hd.le, hd']
  have hi := mul_le_mul he (pow_le_pow_left₀ (norm_nonneg _) hx 2) (sq_nonneg _) (by norm_num)
  rw [← ha]
  apply lt_of_mul_lt_mul_left _ hd.le
  have ht' := mul_le_mul_of_nonneg_left (inner_bound T x) hd.le
  have hb' := mul_le_mul_of_nonneg_left (inner_bound b x) hd.le
  linarith only [hi, ht', hb', ht, hc]

end

structure Return (f : Phase → Phase) : Prop where
  unit : UnitFixed f 0
  cd : ContDiffAt ℝ 2 f 0
  contact : ∀ᶠ d in 𝓝 0, ContactAt f d
  injective : Injective (step f 0)

/-- Output at the hinge section. -/
def Sharp (Λ P : ℝ) (f : Phase → Phase) : Prop :=
  (∃ l b, IsBasis f 0 l b) ∧
  ∃ L, LegAt f L 0 ∧ launch L 0 = 0 ∧ Strong Λ P (form L 0)

def threshold (Λ P : ℝ) := Real.exp (-3 * Λ * P - 10)

section
variable {Λ P Δ : ℝ} {f : Phase → Phase}
  {K U G J : Block}

lemma sharp (hf : Return f) (hr : Rift f K U G J)
    (hg : Gap (U - K) G J Δ (threshold Λ P))
    {n : Phase} (hn : step f 0 n = n) (ha : alpha 0 n = 1)
    {M : ℝ} (ht : ‖plane.symm n.1.2‖ ≤ M)
    (hb : Δ * bend f 0 n < -(20 + 4 * M^2)) : Sharp Λ P f := by
  have hs := hr.split hg.injective
  constructor
  · have hneg : bend f 0 n < 0 := by
      apply lt_of_mul_lt_mul_left _ hg.pos.le
      rw [mul_zero]
      exact hb.trans (neg_lt_zero.mpr (by positivity))
    have hc : Center f 0 := ⟨n, hn, ha.symm ▸ zero_lt_one, hneg⟩
    obtain ⟨l, hl⟩ := hs.basis hc (hs.inv_forward hf.injective) hg.g' hg.j'
    exact ⟨l, _, hl⟩
  · have hw := twist hs hg.g' hg.j'
    obtain ⟨L, hL, he⟩ := hw.exists_leg (hf.cd.of_le (by decide)) hf.contact
    have hz : joint f 0 = 0 := by rw [joint, hf.unit.1]; rfl
    rw [hz] at hL he
    refine ⟨L, hL, he, ?_⟩
    have hj := jacobi hL he hf.unit hf.cd
    obtain ⟨hB, hD⟩ := hr.blocks hj
    have htiny := hg.tiny hB
    obtain ⟨hd, hd'⟩ := hg.diagonal htiny hD
    refine ⟨hd, htiny, ?_⟩
    have hcost := hj.correction _ hn ha _ (plane.apply_symm_apply _).symm
    rw [hj.sym.both_cost] at hcost
    exact axial hg.pos hg.small hd' (htiny.le.trans hg.ele) ht hb hcost

end

/-! ## Center curve and original coordinates -/

lemma d2_deriv (h : ℝ → ℝ) : d2 h 0 1 = deriv (deriv h) 0 := by
  have he := iteratedDeriv_eq_iteratedFDeriv (n := 2) (f := h) (x := 0)
  rw [iteratedFDeriv_two_apply, iteratedDeriv_succ, iteratedDeriv_one] at he
  exact he.symm

def scale (c : ℝ → Phase) : ℝ := (deriv c 0).1.1

def normal (c : ℝ → Phase) : Phase := (scale c)⁻¹ • deriv c 0

section

variable {f : Phase → Phase} {K U G J : Endom}
  {c : ℝ → Phase} {h : ℝ → ℝ}

/-- The center-curve equation to second order. -/
lemma Splits.center (hs : Splits f K U G J c h) (hf : Return f) :
    step f 0 (normal c) = normal c ∧ alpha 0 (normal c) = 1 ∧
      bend f 0 (normal c) = deriv (deriv h) 0 / scale c := by
  have hh : ContDiffAt ℝ 2 c (h 0) := by rw [hs.zero]; exact hs.reg
  have hc : ContDiffAt ℝ 2 f (c 0) := by rw [hs.origin]; exact hf.cd
  have hpos : 0 < scale c := hs.positive
  have hv : f ∘ c =ᶠ[𝓝 0] c ∘ h := hs.invariant
  have ha : alpha 0 (deriv c 0) = scale c := alpha_zero _
  refine ⟨?_, ?_, ?_⟩
  · have hn : (2 : ℕ∞ω) ≠ 0 := by decide
    have he := hv.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp _ (hc.differentiableAt hn) (hs.reg.differentiableAt hn),
      fderiv_comp _ (hh.differentiableAt hn) (hs.scalar.differentiableAt hn),
      hs.zero, hs.origin] at he
    have hd := DFunLike.congr_fun he 1
    change step f 0 (deriv c 0) = fderiv ℝ c 0 (deriv h 0) at hd
    rw [hs.linear, fderiv_apply_one_eq_deriv] at hd
    rw [normal, cmap_smul, hd]
  · rw [normal, cmap_smul, ha, smul_eq_mul, inv_mul_cancel₀ hpos.ne']
  · have he := d2_congr hv 1
    rw [d2_comp hc hs.reg, d2_comp hh hs.scalar, hs.zero, hs.origin,
      fderiv_apply_one_eq_deriv, fderiv_apply_one_eq_deriv, hs.linear, d2_deriv] at he
    have hcl (r : ℝ) : fderiv ℝ c 0 r = r • deriv c 0 :=
      (congrArg _ (mul_one r).symm).trans (cmap_smul ..)
    rw [hcl, add_comm (_ • _)] at he
    have hd := congrArg (alpha 0) he
    have hua (w) : alpha 0 (fderiv ℝ f 0 w) = alpha 0 w := hf.unit.2 _
    rw [cmap_add, hua, cmap_add, cmap_smul, ha, add_right_inj, smul_eq_mul] at hd
    change bend f 0 (deriv c 0) = _ at hd
    rw [normal, bend_smul, hd, sq, mul_comm _ (scale c), ← mul_assoc,
      mul_assoc _ _ (scale c), inv_mul_cancel₀ hpos.ne', mul_one, div_eq_inv_mul]

def euclid : Endom →L[ℝ] Block :=
  (plane.symm.arrowCongr plane.symm).toContinuousLinearMap

lemma plane_euclid (K : Endom) (x : Side) :
    plane (euclid K x) = K (plane x) :=
  plane.apply_symm_apply _

lemma euclid_one : euclid 1 = 1 :=
  ContinuousLinearMap.ext fun x => plane.symm_apply_apply x

lemma wing_euclid (K : Endom) (x : Side) :
    wing (euclid K) x = graph K (plane x) := by rw [wing_apply, plane_euclid, graph]

lemma Splits.rift (hs : Splits f K U G J c h) :
    Rift f (euclid K) (euclid U) (euclid G) (euclid J) := by
  constructor <;> intro x <;> rw [wing_euclid, wing_euclid, plane_euclid]
  · exact hs.stable _
  · exact hs.unstable _

end

open Ultra

lemma strict {x y : Hy ℝ} (h : x ≺ y) (a : ℝ) {b : ℝ} (hb : 0 < b) :
    Ev (a * x < b * |y|) := by
  have ha : a * x ≲ x := Bound.rfl.const_mul a
  filter_upwards [(ha.trans_strict h).lt_mul hb] with i hi using lt_of_le_of_lt (le_abs_self _) hi

lemma strict_one {x : Hy ℝ} (h : x ≺ 1) (a : ℝ) {b : ℝ} (hb : 0 < b) :
    Ev (a * x < b) := by
  simpa only [abs_one, mul_one] using strict h a hb

lemma asymptotic_gap {Λ P Δ : Hy ℝ} {K U G J : Hy Endom}
    (hΛ : Ev (0 ≤ Λ)) (hP : Ev (0 < P)) (pos : Ev (0 < Δ))
    (small : Δ ≺ 1)
    (gap : ‖Δ • (U - K) - 1‖ ≺ 1)
    (hyper : ‖G‖ + ‖J‖ ≺ Δ * Real.exp (-3 * Λ * P)) :
    Ev (Gap (euclid U - euclid K) (euclid G) (euclid J) Δ (threshold Λ P)) := by
  have hc := strict hyper ‖euclid‖ (show 0 < Real.exp (-10) / 8 by positivity)
  filter_upwards [hΛ, hP, pos, strict_one small 1 (show (0:ℝ) < 1/16 by norm_num),
    strict_one gap ‖euclid‖ (show (0:ℝ) < 1/4 by norm_num), hc]
    with i hl hp hd hs hr hh
  rw [one_mul] at hs
  rw [abs_of_pos (mul_pos hd (Real.exp_pos _))] at hh
  have he : ‖euclid‖ * (‖G‖ + ‖J‖) ≤ Δ * threshold Λ P / 8 := by
    apply hh.le.trans
    rw [threshold, sub_eq_add_neg, Real.exp_add, div_mul_eq_mul_div, mul_comm (Real.exp (-10)),
      mul_assoc]
  have he' {A} (h : ‖A‖ ≤ ‖G‖ + ‖J‖) :=
    (euclid.le_opNorm A).trans ((mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans he)
  refine ⟨hd, hs, Real.exp_pos _, ?_, ?_,
    he' (le_add_of_nonneg_right (norm_nonneg _)),
    he' (le_add_of_nonneg_left (norm_nonneg _))⟩
  · apply Real.exp_le_one_iff.mpr
    rw [neg_mul, neg_mul]
    exact sub_nonpos.mpr ((neg_nonpos.mpr (by positivity)).trans (by norm_num))
  · have h := lt_of_le_of_lt (euclid.le_opNorm _) hr
    rwa [cmap_sub, cmap_smul, cmap_sub, euclid_one] at h

lemma asymptotic_sharp {Λ P Δ : Hy ℝ} {f : Hy (Phase → Phase)}
    {K U G J : Hy Endom} {c : Hy (ℝ → Phase)} {h : Hy (ℝ → ℝ)}
    (hf : Ev (Return f)) (hs : Ev (Splits f K U G J c h))
    (hg : Ev (Gap (euclid U - euclid K) (euclid G) (euclid J) Δ (threshold Λ P)))
    (strong : scale c ≺ Δ * deriv (deriv h) 0)
    (tilt : ‖(deriv c 0).1.2‖ ≲ scale c) :
    Ev (Sharp Λ P f) := by
  obtain ⟨t, _, ht⟩ := tilt
  let p := plane.symm.toContinuousLinearMap
  let M := ‖p‖ * t
  have hb := strict strong (20 + 4 * M^2) zero_lt_one
  filter_upwards [hf, hs, hg, ht, hb] with i hf hs hg ht hb
  obtain ⟨hn, ha, hc⟩ := hs.center hf
  have hv : 0 < scale c := hs.positive
  apply sharp (M := M) hf hs.rift hg hn ha
  · apply (p.le_opNorm _).trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg p)
    rw [abs_of_pos hv] at ht
    change ‖(scale c)⁻¹ • _‖ ≤ t
    rw [norm_smul_of_nonneg (inv_pos.mpr hv).le, inv_mul_le_iff₀ hv, mul_comm]
    exact (le_abs_self _).trans ht
  · rw [abs_of_neg (mul_neg_of_pos_of_neg hg.pos hs.neg), one_mul] at hb
    rwa [hc, ← mul_div_assoc, div_lt_iff₀ hv, neg_mul, ← neg_lt_neg_iff, neg_neg]

end

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Filter Function _root_.Set Bichar
open scoped _root_.Matrix Matrix.Norms.Elementwise _root_.ContDiff Topology
sb_fix_matrix
open scoped FastInstances Fast

/-! ## Sections -/

variable {g : Met} {e : Phase} {v : Vertex}

lemma global (h : Seat g v) : v.cut.Global := by
  have hd := isUnit_iff_ne_zero.mpr h.axialMat_det_ne
  have l (z : V 3) : v.fromSection (v.sectionMap z) = z := by
    change _⁻¹ *ᵥ txCLE 2 ((txCLE 2).symm (_ *ᵥ z)) = _
    rw [ContinuousLinearEquiv.apply_symm_apply, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hd, Matrix.one_mulVec]
  have r (z) : v.sectionMap (v.fromSection z) = z := by
    change (txCLE 2).symm (_ *ᵥ (v.axialMat⁻¹ *ᵥ txCLE 2 z)) = z
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hd, Matrix.one_mulVec,
      ContinuousLinearEquiv.symm_apply_apply]
  have ll (x) : v.cut.space (v.cut.coord x) = x := by
    simp only [Vertex.cut, l, sub_add_cancel]
  have rr (y) : v.cut.coord (v.cut.space y) = y := by
    simp only [Vertex.cut, add_sub_cancel_right, r]
  have hh (x) : v.cut.Here x :=
    ⟨.of_forall ll, .of_forall rr, v.cd_cut_coord.contDiffAt, v.cd_cut_space.contDiffAt⟩
  exact ⟨hh, fun y => ⟨hh _, rr y⟩⟩

lemma center (h : Aligned g e v) : v.cut.Valid e ∧ v.cut.chart e = 0 := by
  obtain ⟨μ, hp, he⟩ := h.aim
  let hg := global h.seat
  have row : v.axialMat 0 = sp (v.k axis) := by
    rw [v.axialMat_row, h.scale, inv_one, one_smul]
  have hd (z : Cut.Pos) :
      e.2 ⬝ᵥ fderiv ℝ v.cut.space (v.cut.coord e.1) z = μ * z.1 := by
    rw [he, smul_dotProduct, ← row]
    have hh := (hg.here e.1).there.d_right z
    rw [v.d_cut_coord] at hh
    exact congrArg (fun p => μ * p.1) hh
  refine ⟨⟨hg.here _, by rw [Cut.omega, hd]; exact mul_pos hp one_pos⟩,
    Prod.ext ?_ (funext fun i => ?_)⟩
  · change v.sectionMap (e.1 - sp v.x) = 0
    rw [h.pos, sub_self, v.sectionMap.map_zero]
  · change -(_ ⬝ᵥ _) / v.cut.omega e = 0
    simp only [hd, mul_zero, neg_zero, zero_div]

public theorem sections : SectionAPI where
  global_cut := global
  valid h := (center h).1
  center h := (center h).2

/-! ## Moving to another vertex on a loop -/

def sky (g : Met) : Set (V 4) := {z | ContDiffAt ℝ 4 g z}

structure Loop (P : ℝ) (g : Met) (e : Phase) : Prop where
  per : Periodic g (tx P 0)
  reg : Through g (sky g) 0 e P
  fix : ray g 0 e P = e

structure Site (P : ℝ) (g : Met) (e : Phase) (v : Vertex) : Prop where
  inside : v.x 0 ∈ Ioo 0 P
  aligned : Aligned g (ray g 0 e (v.x 0)) v

lemma sky_sub {z a : V 4} (per : Periodic g a) (h : z + a ∈ sky g) : z ∈ sky g := by
  change ContDiffAt ℝ 4 g _ at h ⊢
  exact (h.comp z (contDiffAt_id.add contDiffAt_const)).congr_of_eventuallyEq
    (.of_forall fun x => (per x).symm)

lemma sky_add {a : V 4} (per : Periodic g a) (z) :
    z ∈ sky g ↔ z + a ∈ sky g :=
  ⟨fun h => sky_sub per.neg (by rw [add_neg_cancel_right]; exact h), sky_sub per⟩

variable {P Λ t : ℝ}

lemma Loop.sub (h : Loop P g e) (ht : t ∈ Ioo 0 P) : Through g (sky g) 0 e t :=
  h.reg.sub (Icc_subset_uIcc (Ioo_subset_Icc_self ht))

lemma Loop.echo (h : Loop P g e) (ht : t ∈ Ioo 0 P) :
    Through g (sky g) t (ray g 0 e t) (t + P) ∧
    ray g t (ray g 0 e t) (t + P) = ray g 0 e t := by
  have ht' := h.sub ht
  have eq : shift P g = g := funext h.per
  have hlong : Through g (sky g) 0 e (t + P) := by
    apply h.reg.trans
    have iff := through_shift (g := g) (s := 0) (e := e) (t := t) P (sky_add h.per)
    rw [eq, zero_add] at iff
    rw [h.fix, ← iff]
    exact ht'
  refine ⟨ht'.changeStart hlong, ?_⟩
  have echo := ray_shift P g 0 e t
  rw [eq, zero_add] at echo
  rw [ht'.lives.comp hlong.lives, ← h.reg.lives.comp hlong.lives, h.fix, ← echo]

lemma track (h : Loop P g e) (hs : Site P g e v) :
    ∃ w : ℝ → Vertex, w (v.x 0) = v ∧ ContinuousAt w (v.x 0) ∧
      ∀ᶠ t in 𝓝 (v.x 0), (w t).x 0 = t ∧ Site P g e (w t) := by
  obtain ⟨F, hF, hcd, hev⟩ := hs.aligned.seat.track rad_axis hs.aligned.aim
  have lives := (h.sub hs.inside).lives
  let z t := tx t (ray g 0 e t).1
  have eq : z (v.x 0) = v.x := by
    unfold z; rw [← hs.aligned.pos, tx_sp]
  have hz : ContinuousAt z (v.x 0) := lives.base_deriv.continuousAt
  let d t := (g (z t), (ray g 0 e t).2)
  have cg : ContinuousAt g (z (v.x 0)) := lives.finish.1.cd.continuousAt
  have hd : ContinuousAt d (v.x 0) :=
    (cg.comp hz).prodMk lives.deriv.continuousAt.snd
  have e' : d (v.x 0) = (g v.x, (ray g 0 e (v.x 0)).2) := by unfold d; rw [eq]
  rw [← e'] at hF hcd hev
  let w t : Vertex := ⟨z t, F (d t), v.L⟩
  refine ⟨w, ?_, Vertex.tendsto_mk hz (hcd.continuousAt.comp hd) tendsto_const_nhds, ?_⟩
  · unfold w
    rw [eq, hF]
  filter_upwards [hd.eventually hev, isOpen_Ioo.mem_nhds hs.inside] with t ht hi
  obtain ⟨seat, aim⟩ := ht (h.sub hi).lives.finish.1.sliced
  have et : (w t).x 0 = t := tx_zero t (ray g 0 e t).1
  refine ⟨et, ⟨by rw [et]; exact hi, ?_⟩⟩
  rw [et]
  exact ⟨⟨seat.pos, seat.pull, seat.future, seat.sliced⟩, hs.aligned.scale, sp_tx t (ray g 0 e t).1, aim⟩

/-- A full-momentum return at the cut origin. -/
structure Bounce (P : ℝ) (g : Met) (v : Vertex) : Prop where
  there : v.cut.There (0 : Hb.Phase).1
  reg : Through g (sky g) (v.x 0) (v.cut.ofChart 0) (v.x 0 + P)
  fix : ray g (v.x 0) (v.cut.ofChart 0) (v.x 0 + P) = v.cut.ofChart 0

lemma Loop.bounce (h : Loop P g e) (hs : Site P g e v) : Bounce P g v := by
  obtain ⟨reg, fix⟩ := h.echo hs.inside
  obtain ⟨valid, eq⟩ := center hs.aligned
  have e' := valid.ofChart
  rw [eq] at e'
  have pos := inv_pos.mpr valid.pos
  refine ⟨(global hs.aligned.seat).there _, ?_, ?_⟩
  · rw [e', through_rescale pos]
    exact reg
  · rw [e', ray_rescale pos, fix]

lemma Bounce.flies (h : Bounce P g v) :
    Cut.Flies g (v.x 0) (v.x 0 + P) v.cut v.cut 0 :=
  ⟨h.there, h.reg.lives, h.fix.symm ▸ h.there.valid⟩

lemma Bounce.zero (h : Bounce P g v) : v.bounce P g 0 = 0 := by
  rw [Vertex.bounce, Cut.flight, h.fix, h.there.chart]

variable {ι : Type*} {l : Filter ι} {w : ι → Vertex}

lemma tends_cut {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ∞ω}
    (h : Seat g v) (hw : Tendsto w l (𝓝 v)) (a : E) (x : V 3) :
    Cut.Tends n l (fun i _ => (w i).cut) (fun _ => v.cut) a x := by
  have hx : Tendsto (fun i => sp (w i).x) l (𝓝 (sp v.x)) :=
    (continuous_sp.tendsto _).comp (Vertex.tendsto_x hw)
  have ht := Vertex.tendsto_axialMat hw h.det_ne h.pos.ne'
  have hu := ht.matrix_inv h.axialMat_det_ne
  let M := (matCL 3 3).toContinuousLinearMap
  constructor
  · exact (((tendsCAt_const ht).clm M).clm_apply
      (tendsCAt_snd.sub (tendsCAt_const hx))).clm (txCLE 2).symm.toContinuousLinearMap
  · exact (((tendsCAt_const hu).clm M).clm_apply
      (tendsCAt_snd.clm (txCLE 2).toContinuousLinearMap)).add (tendsCAt_const hx)

lemma Bounce.tends (h : Bounce P g v) (seat : Seat g v) (hw : Tendsto w l (𝓝 v)) :
    TendsCAt 2 l (fun i => (w i).bounce P g) (v.bounce P g) 0 := by
  have ht : Tendsto (fun i => (w i).x 0) l (𝓝 (v.x 0)) :=
    ((continuous_apply 0).tendsto v.x).comp (Vertex.tendsto_x hw)
  refine Cut.Flies.tends_param (G := fun _ => g) (Gi := fun _ _ => g)
    h.flies (by decide) (by decide) ?_ (tendsCAt_const ht)
    (tendsCAt_const (ht.add_const P)) tendsCAt_id (tends_cut seat hw ..) (tends_cut seat hw ..)
  intro u hu
  have reg := (h.reg.sub hu).lives.finish.1
  have he : ∀ᶠ p in 𝓝 ((0 : Hb.Phase), _), Regular g p.2 :=
    continuousAt_snd.eventually reg.eventually
  refine ⟨?_, he, tendsto_snd.eventually he⟩
  have cd : ContDiffAt ℝ 4 g _ := h.reg.mem u hu
  exact ((cd.of_le (by decide : (2 : ℕ∞ω) + 1 ≤ 4)).comp (_, _) contDiffAt_snd).tendsCAt

lemma Bounce.ret (h : Bounce P g v) (seat : Seat g v) : Return (v.bounce P g) := by
  refine ⟨⟨h.zero, ?_⟩, (h.tends seat (l := pure ()) tendsto_const_nhds).contDiffAt,
    h.flies.eventually.mono (fun _ => Cut.Flies.contactAt), h.flies.injective⟩
  intro d
  have freq := h.flies.freq d
  rw [h.fix, h.there.omega, one_mul] at freq
  rw (occs := .pos [1]) [← h.zero]
  exact freq

lemma Bounce.preserve (h : Bounce P g v) (hinge : Hinge Λ P g e v)
    (hw : Tendsto w l (𝓝 v)) (ev : ∀ᶠ i in l, Bounce P g (w i) ∧ Site P g e (w i)) :
    ∀ᶠ i in l, Hinge Λ P g e (w i) := by
  have conv := h.tends hinge.aligned.seat hw
  obtain ⟨L, leg, hit, strong⟩ := hinge.leg
  obtain ⟨M, hm, launch⟩ := leg.persist hit (by decide : (1 : ℕ∞ω) ≤ 2) conv
    (ev.mono (fun _ h => (h.1.ret h.2.aligned.seat).contact)) tendsto_const_nhds
  have hh : Tendsto (fun i => form (M i) 0) l (𝓝 (form L 0)) :=
    ((hm.fderiv_right (m := 1) (by decide)).tendsto_fderiv le_rfl).comp
      (tendsto_id.prodMk tendsto_const_nhds)
  filter_upwards [ev, launch, strong.eventually hh] with i h hit strong
  have zero : Hb.joint ((w i).bounce P g) 0 = 0 := by rw [Hb.joint, h.1.zero]; rfl
  rw [zero] at hit
  exact ⟨h.2.inside, h.2.aligned, M i, hit.1, hit.2, strong⟩

public theorem makeSlide : SlideAPI where
  slide {Λ P g e v} h per reg fix := by
    have l : Loop P g e := ⟨per, reg, fix⟩
    have s : Site P g e v := ⟨h.inside, h.aligned⟩
    obtain ⟨w, eq, hw, ev⟩ := track l s
    refine ⟨w, hw, eq, (ev.mono fun _ h => h.1).and ?_⟩
    rw [ContinuousAt, eq] at hw
    exact (l.bounce s).preserve h hw (ev.mono fun _ h => ⟨l.bounce h.2, h.2⟩)

/-! ## Putting it together -/

lemma certify [Hb.BridgeAPI] (l : Loop P g e) (s : Site P g e v) (he : rad e.2 = 1)
    (h : Sharp Λ P (v.bounce P g)) :
    (∃ b, Hb.AtBridge P g e b) ∧ Hinge Λ P g e v := by
  refine ⟨?_, s.inside, s.aligned, h.2⟩
  obtain ⟨w, b, hb⟩ := h.1
  obtain ⟨valid, origin⟩ := center s.aligned
  refine ⟨b, VSeam.atBridge_of_flight l.reg l.fix l.per he s.inside (global s.aligned.seat)
    v.cd_cut_coord v.cd_cut_space valid (l := w) ?_⟩
  rw [origin]
  exact hb

open Ultra

public theorem makeStrong [Hb.BridgeAPI] : StrongAPI where
  bridge {Λ P Δ g e v K U G J c h}
      hΛ per unit reg fix inside aligned split pos small gap hyper strong tilt := by
    have l : Ev (Loop P g e) := by
      filter_upwards [per, reg, fix] with i a b c using ⟨a, b, c⟩
    have s : Ev (Site P g e v) := by
      filter_upwards [inside, aligned] with i a b using ⟨a, b⟩
    have ret : Ev (Return (v.bounce P g)) := by
      filter_upwards [l, s] with i l s using (l.bounce s).ret s.aligned.seat
    have hp : Ev (0 < P) := inside.mono fun h => h.1.trans h.2
    have sharp := asymptotic_sharp ret split (asymptotic_gap hΛ hp pos small gap hyper) strong tilt
    filter_upwards [l, s, unit, sharp] with i l s he h using certify l s he h

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.Rig.Hinge.sections SmoothBranching.Rig.Hinge.makeSlide SmoothBranching.Rig.Hinge.makeStrong

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Hinge
