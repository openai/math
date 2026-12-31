module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.PoleStatic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.HorizonNorthSouth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Pole estimates on one spacetime

In chamber I we use polar station conditions. This file proves their basic
implications: existence of axes from the cone tests, red source, rates on
the sheet.

* Cones: an interval fixed point gives an eigenvector. For uniqueness
  of the rate one can reason directly in the cone ordering, without
  quantitative gaps. The cones constrain the entire Floquet axes
  because a period can be repeated before testing at an intermediate
  point, so we do not need the cones to be strictly preserved on steps
  of arbitrarily short duration.
* Rates: combine the estimates at the poles (from period multipliers
  and angular tests) with general step dynamics from
  `Geometry.Horizon.NorthSouth`. This also gives rates in frozen models
  under coarser assumptions.
* Stability under shift or repetition of the station, and under
  changing the metric off a neighborhood. The germ lemmas are more
  general; they work just as well for chamber E.

`Star.proved`, `Pole.proved` are summaries for `PoleAPI`.

The final section prepares some single-station tests to use under weak
comparison and to transfer from averaged rates.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

open scoped RealArith

open Bichar Radial
open Set Filter
open scoped ContDiff Topology FastInstances

section

/-! ## Horizontal cones -/

variable {i : Fin 2} {x v w : V 3} {c : ℝ}

lemma InCone.smul (h : InCone i v) (hc : 0 ≤ c) : InCone i (c • v) := by
  intro j hj
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (h j hj) hc

namespace InConeStrict

lemma pos (h : InConeStrict i v) : 0 < v i.succ := by
  obtain ⟨j,hj⟩ := exists_ne i
  rarith [h j hj, abs_nonneg (v j.succ)]

lemma ne (h : InConeStrict i v) : v ≠ 0 := fun e => h.pos.ne' (congrFun e _)

lemma closed (h : InConeStrict i v) : InCone i v := fun j hj => (h j hj).le

lemma smul (h : InConeStrict i v) (hc : 0 < c) : InConeStrict i (c • v) := by
  intro j hj
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hc, mul_div_assoc]
  exact mul_lt_mul_of_pos_left (h j hj) hc

end InConeStrict

/-- A return operator on the tangent plane preserving a cone strictly. -/
structure ConeOp (x : V 3) (i : Fin 2) (A : V 3 →L[ℝ] V 3) : Prop where
  ne : x 0 ≠ 0
  tang {v : V 3} : x ⬝ᵥ v = 0 → x ⬝ᵥ A v = 0
  strict {v : V 3} : x ⬝ᵥ v = 0 → v ≠ 0 → InCone i v → InConeStrict i (A v)

structure ConeEigen (x : V 3) (i : Fin 2) (A : V 3 →L[ℝ] V 3) (v : V 3) (c : ℝ) : Prop where
  tang : x ⬝ᵥ v = 0
  ne : v ≠ 0
  closed : InCone i v
  eigen : A v = c • v

namespace ConeOp

variable {j : Fin 2} {A : V 3 →L[ℝ] V 3} {d : ℝ}

private lemma pair : ∀ {i j k : Fin 2}, j ≠ i → k ≠ i → k = j := by decide

private def facet (i j : Fin 2) (s : Bool) : V 3 →ₗ[ℝ] ℝ where
  toFun v := if s then v i.succ / 20 + v j.succ else v i.succ / 20 - v j.succ
  map_add' := by cases s <;> simp <;> intros <;> ring
  map_smul' := by cases s <;> simp <;> intros <;> ring

private lemma facets (hj : j ≠ i) : InCone i v ↔ ∀ s, 0 ≤ facet i j s v := by
  simp only [InCone, Bool.forall_bool, facet, LinearMap.coe_mk, AddHom.coe_mk, abs_le,
    Bool.false_eq_true, ↓reduceIte, sub_nonneg]
  constructor
  · intro h
    exact ⟨(h j hj).2, by rarith [(h j hj).1]⟩
  · intro h k hk
    rw [pair hj hk]
    exact ⟨by rarith [h.2], h.1⟩

private lemma facets_pos (hj : j ≠ i) (h : InConeStrict i v) (s : Bool) :
    0 < facet i j s v := by
  obtain ⟨hl,hu⟩ := abs_lt.mp (h j hj)
  cases s <;> simp [facet] <;> rarith [hl, hu]

variable (H : ConeOp x i A)
include H

lemma closed (ht : x ⬝ᵥ v = 0) (hc : InCone i v) : InCone i (A v) := by
  by_cases hv : v = 0
  · rw [hv, map_zero]
    exact hv ▸ hc
  · exact (H.strict ht hv hc).closed

lemma eigen_pos (hv : ConeEigen x i A v c) : 0 < c := by
  have h := (H.strict hv.tang hv.ne hv.closed).pos
  rw [hv.eigen, Pi.smul_apply, smul_eq_mul] at h
  exact pos_of_mul_pos_left h (hv.closed.pos H.ne hv.tang hv.ne).le

lemma interior (hv : ConeEigen x i A v c) : InConeStrict i v := by
  have hc := H.eigen_pos hv
  have hs := (H.strict hv.tang hv.ne hv.closed).smul (inv_pos.mpr hc)
  rwa [hv.eigen, inv_smul_smul₀ hc.ne'] at hs

/-- Cone ordering: subtract the largest possible multiple before
losing cone membership. -/
private lemma eigen_le (hv : ConeEigen x i A v c) (hw : ConeEigen x i A w d) :
    c ≤ d := by
  obtain ⟨j,hj⟩ := exists_ne i
  have pv := facets_pos hj (H.interior hv)
  have pw := facets_pos hj (H.interior hw)
  let q s := facet i j s w / facet i j s v
  obtain ⟨s,hs⟩ := Finite.exists_min q
  have hc : InCone i (A (w - q s • v)) := by
    apply H.closed
    · rw [dotProduct_sub, dotProduct_smul, hw.tang, hv.tang, smul_zero, sub_self]
    rw [facets hj]
    intro t
    rw [map_sub, map_smul, smul_eq_mul, sub_nonneg]
    exact (le_div_iff₀ (pv t)).mp (hs t)
  have h := (facets hj).mp hc s
  rw [map_sub, map_smul, hv.eigen, hw.eigen, smul_comm _ c v,
    map_sub, map_smul, map_smul, map_smul, sub_nonneg] at h
  simp only [smul_eq_mul, q, div_mul_cancel₀ _ (pv s).ne'] at h
  exact le_of_mul_le_mul_right h (pw s)

lemma unique (hv : ConeEigen x i A v c) (hw : ConeEigen x i A w d) :
    c = d := le_antisymm (H.eigen_le hv hw) (H.eigen_le hw hv)

/-- A return eigenvector in the cone, by IVT on a slice. -/
lemma exists_eigen : ∃ v c, ConeEigen x i A v c := by
  obtain ⟨j,hj⟩ := exists_ne i
  let k z := (x i.succ + z * x j.succ) / x 0
  let v (z : ℝ) := hor i + z • hor j - k z • N
  have vt z : x ⬝ᵥ v z = 0 := by
    simp [v, k, hor, N, dotProduct_sub, dotProduct_add, dotProduct_smul, H.ne]
  have vi z : v z i.succ = 1 := by simp [v, N_hor, hor, hj.symm]
  have vj z : v z j.succ = z := by simp [v, N_hor, hor, hj]
  have vn z : v z ≠ 0 := fun e => one_ne_zero ((vi z).symm.trans (congrFun e _))
  let I := Icc (-(1/20):ℝ) (1/20)
  have vc z (hz : z ∈ I) : InCone i (v z) := by
    intro l hl
    rw [pair hj hl, vi, vj]
    exact abs_le.mpr hz
  have hs z hz := H.strict (vt z) (vn z) (vc z hz)
  let f (l : Fin 2) z := A (v z) l.succ
  have uf l : Continuous (f l) := by
    have uv : Continuous v := by unfold v k; fun_prop
    exact (continuous_apply l.succ).comp (A.continuous.comp uv)
  have fi z (hz : z ∈ I) : 0 < f i z := (hs z hz).pos
  let q z := f j z / f i z
  have uq : ContinuousOn q I :=
    (uf j).continuousOn.div (uf i).continuousOn fun z hz => (fi z hz).ne'
  have hq : MapsTo q I I := by
    intro z hz
    apply abs_le.mp
    unfold q
    rw [abs_div, abs_of_pos (fi z hz), div_le_iff₀ (fi z hz),
      div_mul_eq_mul_div, one_mul]
    exact (hs z hz j hj).le
  obtain ⟨z,hz,he⟩ := exists_mem_Icc_isFixedPt_of_mapsTo uq (by norm_num) hq
  refine ⟨v z, f i z, vt z, vn z, vc z hz, sub_eq_zero.mp ?_⟩
  apply hor_zero H.ne
  · rw [dotProduct_sub, H.tang (vt z), dotProduct_smul, vt, smul_zero, sub_self]
  · intro l
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_eq_zero]
    by_cases hl : l = i
    · rw [hl, vi, mul_one]
    · rw [pair hj hl, vj, mul_comm]
      exact (div_eq_iff (fi z hz).ne').mp he

end ConeOp

/-! ## Axes along a periodic orbit -/

variable {h : Sheet} {g : Met} {q : ℝ → V 3}
variable {P : ℝ} {b : V 2} {e : Fin 2 → ℝ → V 3}

namespace coneDir

lemma abs_one (i : Fin 2) : |coneDir i| = 1 := by
  unfold coneDir
  split <;> simp

lemma mul_mul (i : Fin 2) (P : ℝ) : coneDir i * (coneDir i * P) = P := by
  simpa using span_mv (abs_one i) 0 P

lemma ne (i : Fin 2) : coneDir i ≠ 0 :=
  abs_pos.mp ((abs_one i).symm ▸ zero_lt_one)

lemma period (i : Fin 2) {E : Type*} {f : ℝ → E} :
    Function.Periodic f (coneDir i * P) ↔ Function.Periodic f P := by
  unfold coneDir
  split
  · rw [neg_one_mul]
    exact ⟨fun h => neg_neg P ▸ h.neg, fun h => h.neg⟩
  · rw [one_mul]

end coneDir

lemma Axes.eigen (ha : h.Axes g P q b e) (i : Fin 2) :
    ConeEigen (q 0) i (h.jac g 0 (q 0) (coneDir i * P)) (e i 0)
      (Real.exp (b i * (coneDir i * P))) := by
  refine ⟨ha.tang i 0, (ha.cone i 0).ne, (ha.cone i 0).closed, ?_⟩
  have he := (coneDir.period i).mpr (ha.period i)
  rw [ha.step, he.eq, sub_zero]

namespace Orbit

variable [RayAPI] (ho : h.Orbit g q) (hv : h.Valid g)
include ho hv

lemma jac_tang (s t : ℝ) (v : V 3) :
    q t ⬝ᵥ h.jac g s (q s) t v = 0 := by
  simpa only [ho.step] using jac_tan hv s (ho.rad s) t v

lemma jac_comp (s u t : ℝ) (v : V 3) :
    h.jac g s (q s) t v = h.jac g u (q u) t (h.jac g s (q s) u v) := by
  rw [hv.raw.jac_comp s (ho.rad _) u, ho.step, ContinuousLinearMap.comp_apply]

end Orbit

namespace ConeTest

variable [RayAPI] (hc : h.ConeTest g q) (hv : h.Valid g) (ho : h.Orbit g q)
include hc hv ho

lemma long (i : Fin 2) (s t : ℝ) (ht : 1 ≤ coneDir i * (t-s))
    (htan : q s ⬝ᵥ v = 0) (hn : v ≠ 0) (hcone : InCone i v) :
    InConeStrict i (h.jac g s (q s) t v) := by
  refine span_induction (σ := coneDir i) zero_lt_one
    (fun s t => 1 ≤ coneDir i * (t-s) → q s ⬝ᵥ v = 0 →
      InConeStrict i (h.jac g s (q s) t v))
    ?_ s t (zero_le_one.trans ht) ht htan
  intro x y _ ih hy hx
  by_cases hxy : coneDir i * (y-x) ≤ 2
  · exact hc.cone i x y v hx hn hcone ⟨hy,hxy⟩
  let u := y + coneDir i * (-1)
  have he : coneDir i * (y-u) = 1 := by
    have hu : coneDir i * (u-y) = -1 := span_mv (coneDir.abs_one i) y (-1)
    rarith [hu]
  have hu : 1 ≤ coneDir i * (u-x) := by rarith [he, not_le.mp hxy]
  have him := ih x u (zero_le_one.trans hu) (by rarith [he]) hu hx
  rw [ho.jac_comp hv x u]
  exact hc.cone i u y _ (ho.jac_tang hv ..) him.ne him.closed
    (by rw [he]; exact ⟨le_rfl, by norm_num⟩)

variable (hl : 1 ≤ P) (hq : Function.Periodic q P)
include hl hq

lemma seam (i : Fin 2) : ConeOp (q 0) i (h.jac g 0 (q 0) (coneDir i * P)) where
  ne := (hc.anglePos 0).ne'
  tang {v} _ := by
    simpa only [((coneDir.period i).mpr hq).eq]
      using ho.jac_tang hv 0 (coneDir i * P) v
  strict := hc.long hv ho i _ _ (by rwa [sub_zero, coneDir.mul_mul])

lemma unique {b' : V 2} {e' : Fin 2 → ℝ → V 3}
    (ha : h.Axes g P q b e) (ha' : h.Axes g P q b' e') :
    b = b' := by
  funext i
  have hP := (zero_lt_one.trans_le hl).ne'
  apply mul_right_cancel₀ (mul_ne_zero (coneDir.ne i) hP)
  apply Real.exp_injective
  exact (hc.seam hv ho hl hq i).unique (ha.eigen i) (ha'.eigen i)

private lemma one_axis (hp : h.Periodic g P) (i : Fin 2) :
    ∃ (r : ℝ) (f : ℝ → V 3), Function.Periodic f P ∧
      (∀ s, q s ⬝ᵥ f s = 0) ∧
      (∀ s t, h.jac g s (q s) t (f s) = Real.exp (r * (t-s)) • f t) ∧
      ∀ s, InConeStrict i (f s) := by
  let Q := coneDir i * P
  have H : ConeOp (q 0) i (h.jac g 0 (q 0) Q) := hc.seam hv ho hl hq i
  obtain ⟨w,d,hw⟩ := H.exists_eigen
  let r := Real.log d / Q
  have hr : Real.exp (r * Q) = d := by
    have hQ : Q ≠ 0 := mul_ne_zero (coneDir.ne i) hp.pos.ne'
    simp only [r, div_mul_cancel₀ _ hQ, Real.exp_log (H.eigen_pos hw)]
  let f t := Real.exp (-r * t) • h.jac g 0 (q 0) t w
  have hf : Function.Periodic f Q := by
    intro t
    have hj : Function.Periodic (fun s => h.jac g s (q s) (t+s)) P := by
      intro s
      dsimp only
      rw [hq, ← add_assoc, hv.raw.jac_period hp]
    have he : h.jac g Q (q Q) (t+Q) = h.jac g 0 (q 0) (t+0) :=
      ((coneDir.period i).mpr hj).eq
    unfold f
    rw [ho.jac_comp hv 0 Q, hw.eigen, he, add_zero, map_smul, smul_smul,
      ← hr, ← Real.exp_add, show -r*(t+Q)+r*Q = -r*t by ring]
  refine ⟨r, f, (coneDir.period i).mp hf, ?_, ?_, ?_⟩
  · intro s
    unfold f
    rw [dotProduct_smul, ho.jac_tang hv, smul_zero]
  · intro s t
    unfold f
    rw [map_smul, ← ho.jac_comp hv, smul_smul, ← Real.exp_add,
      show r*(t-s)+ -r*t = -r*s by ring]
  · intro s
    obtain ⟨n,hn⟩ := exists_nat_gt ((1 - coneDir i * s) / P)
    have ht : 1 ≤ coneDir i * (s + n • Q - 0) := by
      rw [nsmul_eq_mul]
      have hQ : coneDir i * Q = P := coneDir.mul_mul i P
      rarith [(div_lt_iff₀ hp.pos).mp hn, hQ * (n : ℝ)]
    rw [← hf.nsmul n s]
    exact (hc.long hv ho i _ _ ht hw.tang hw.ne hw.closed).smul (Real.exp_pos _)

/-- The aperture tests force real axes. -/
lemma axes (hp : h.Periodic g P) : ∃ b e, h.Axes g P q b e := by
  choose b e hper ht hs hc' using hc.one_axis hv ho hl hq hp
  exact ⟨b, e, hper, ht, hs, hc'⟩

end ConeTest

/-! ## Bridge to source frames -/

private lemma positive_of_cone {A : Mat 2 2}
    (h : ∀ i j, j ≠ i → |A j i| < A i i / 10) : Frame.Positive A := by
  have hd i : 0 < A i i := by
    obtain ⟨j,hj⟩ := exists_ne i
    rarith [h i j hj, abs_nonneg (A j i)]
  refine ⟨?_, hd⟩
  rw [Matrix.det_fin_two, sub_pos, mul_comm (A 0 1)]
  refine (le_abs_self _).trans_lt ?_
  rw [abs_mul]
  have hs i j (hj : j ≠ i) : |A j i| < A i i := by rarith [h i j hj, hd i]
  exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (hs 0 1 (by decide)).le (hs 1 0 (by decide))
    (abs_nonneg _) (hd 0)

lemma Periodic.phase_seam (hp : h.Periodic g P) : h.phase P = h.phase 0 := by
  funext x
  simpa only [zero_add] using hp.phase_period 0 x

lemma Axes.slow [RayAPI] (ha : h.Axes g P q b e) (hc : h.ConeTest g q)
    (hv : h.Valid g) (ho : h.Orbit g q) (hp : h.Periodic g P) (hq : Function.Periodic q P)
    (κ spin : ℝ) :
    Frame.Slow P g (h.phase 0 (q 0)) (κ,b,spin)
      (fun i => fderiv ℝ (h.phase 0) (q 0) (e i 0)) where
  eigen i := by
    rw [phase_step hv 0 (ho.rad 0), ho.step, ha.step, (ha.period i).eq, hq.eq,
      hp.phase_seam, map_smul, sub_zero, mul_comm]
    rfl
  positive t _ := by
    apply positive_of_cone
    intro i j hj
    simp only [Frame.angular, Matrix.of_apply, phase_step hv 0 (ho.rad 0), ho.step, sp_apply]
    have hs : InConeStrict i (h.jac g 0 (q 0) t (e i 0)) := by
      rw [ha.step]
      exact (ha.cone i t).smul (Real.exp_pos _)
    exact hc.display i j t _ hj (ho.jac_tang hv ..) hs.ne hs.closed

variable {a : ℕ} {src sink : ℝ → V 3} {κ k μ : ℝ}

private lemma red [RayAPI] (p : h.Pole g P a src sink κ b k)
    (hs : Function.Periodic src P) :
    ∃ spin, Frame.Red a P g (h.phase 0 (src 0)) (κ,b,spin) := by
  obtain ⟨e,ha⟩ := p.axes
  have ho := p.ns.sourcePole.orbit
  have hv := p.numbers.valid
  have hp := p.periodic
  refine ⟨Frame.turn g (h.phase 0 (src 0)) P / P, {
    lives := p.valid.lives ..
    fixed := by rw [p.valid.invariant, ho.step, hs.eq, hp.phase_seam]
    pos := hp.pos
    periodic := fun x => congrFun hp.metric x
    valid := ⟨hv.large, hv.κ_pos, hv.near, hv.gap⟩
    mult := by rw [mul_comm]; exact p.m_src
    outward := ?_
    slow := ⟨_, ha.slow p.cones p.valid ho hp hs κ _⟩
    spin := (mul_div_cancel₀ _ hp.pos.ne').symm
  }⟩
  intro t _
  have hr := rad_pos_iff.mpr (RayAPI.end_ne (p.valid.lives 0 (src 0) t))
  refine pos_of_mul_pos_right ?_ (inv_pos.mpr hr).le
  change 0 < (pRay g 0 _ t).2 0
  rw [p.valid.invariant, ho.step]
  exact p.cones.pPos t

/-! ## Rates -/

/-- One orbit, with contact rate. -/
structure Rated (h : Sheet) (g : Met) (P : ℝ) (q : ℝ → V 3) (κ : ℝ) : Prop where
  valid : h.Valid g
  periodic : h.Periodic g P
  orbit : h.Orbit g q
  period : Function.Periodic q P
  seam : h.m g 0 (q 0) P = Real.exp (κ * P)

namespace Rated

variable [RayAPI] (hr : h.Rated g P q κ)
include hr

lemma ret (s : ℝ) : h.m g s (q s) (s+P) = Real.exp (κ * P) :=
  (hr.valid.raw.orbit_m_period hr.periodic hr.orbit hr.period s).trans hr.seam

lemma rep (n : ℕ) : h.m g 0 (q 0) (n • P) = Real.exp (κ * (n • P)) := by
  have h := hr.valid.raw.orbit_m_zsmul hr.periodic hr.orbit hr.period 0 (n:ℤ)
  rw [natCast_zsmul, zero_add, hr.seam, zpow_natCast, ← Real.exp_nat_mul] at h
  rw [h, nsmul_eq_mul, mul_left_comm]

lemma neg : h.m g 0 (q 0) (-1 * P) = Real.exp (-(κ * P)) := by
  have h := hr.valid.raw.orbit_m_zsmul hr.periodic hr.orbit hr.period 0 (-1)
  simpa [hr.seam, Real.exp_neg] using h

lemma decay_mult {r : ℝ} (hrr : r < κ) :
    DecayAt (-1) (exponential (-r) * h.m g) q := by
  refine decayAt_of_period (by simp) hr.periodic.pos
    ((tame_exponential _).toFactor.mul hr.valid.raw.factor_m)
    ((steady_exponential _).mul (hr.valid.raw.steady_m hr.periodic))
    hr.orbit hr.period ?_
  simp only [Pi.mul_apply, exponential, hr.neg, ← Real.exp_add, Real.exp_lt_one_iff]
  rarith [hrr * hr.periodic.pos]

lemma decay_inv {r : ℝ} (hrr : κ < r) :
    DecayAt (-1) (exponential r * (h.m g)⁻¹) q := by
  refine decayAt_of_period (by simp) hr.periodic.pos
    ((tame_exponential _).toFactor.mul hr.valid.raw.factor_inv_m)
    ((steady_exponential _).mul (hr.valid.raw.steady_inv_m hr.periodic))
    hr.orbit hr.period ?_
  simp only [Pi.mul_apply, Pi.inv_apply, exponential, hr.neg,
    ← Real.exp_neg, ← Real.exp_add, Real.exp_lt_one_iff]
  rarith [hrr * hr.periodic.pos]

end Rated

private lemma exp_pow_decay {σ r : ℝ} {i : ℕ} {f w : Score}
    (hf : Decay σ (exponential (-(i*r)) * f))
    (hw : Decay σ (exponential r * w)) (hn : ∀ s x t, 0 ≤ w s x t) :
    Decay σ (f * w ^ i) := by
  intro ε he
  obtain ⟨S,hS⟩ := hf ε he
  obtain ⟨T,hT⟩ := hw 1 zero_lt_one
  refine ⟨max S T, ?_⟩
  intro s x t hx ht
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp ht
  have h0 : 0 ≤ (exponential r * w) s x t :=
    mul_nonneg (Real.exp_pos _).le (hn ..)
  have h := mul_le_mul (hS s x t hx h₁) (pow_le_one₀ (n := i) h0 (hT s x t hx h₂))
    (pow_nonneg h0 _) he.le
  simp only [Pi.mul_apply, exponential, mul_pow] at h
  rw [mul_mul_mul_comm, ← Real.exp_nat_mul, ← Real.exp_add,
    show -(i*r)*(t-s)+i*(r*(t-s)) = 0 by ring, Real.exp_zero,
    one_mul, mul_one] at h
  exact h

private lemma decay_mono {r r' : ℝ} {w : Score}
    (hd : DecayAt (-1) (exponential r * w) q) (hr : r ≤ r') :
    DecayAt (-1) (exponential r' * w) q := by
  intro ε he
  obtain ⟨T,hT⟩ := hd ε he
  refine ⟨max T 0, ?_⟩
  intro s t ht
  obtain ⟨ht,h0⟩ := max_le_iff.mp ht
  simp only [Pi.mul_apply, exponential]
  rw [show r'*(t-s) = (r'-r)*(t-s) + r*(t-s) by ring,
    Real.exp_add, mul_assoc]
  refine (mul_le_mul_of_nonneg_left (hT s t ht) (Real.exp_pos _).le).trans ?_
  apply mul_le_of_le_one_left he.le
  apply Real.exp_le_one_iff.mpr
  rarith [hr * h0]

lemma Turn.mono {lo lo' hi hi' : ℝ} (ht : h.Turn g q lo hi)
    (hl : lo' ≤ lo) (hu : hi ≤ hi') : h.Turn g q lo' hi' :=
  ⟨decay_mono ht.lower (neg_le_neg hl), decay_mono ht.upper hu⟩

/-- Two poles, coarse angular rates. Used both for Pole
and for frozen models. -/
structure TwoPoles (h : Sheet) (g : Met) (P : ℝ) (src sink : ℝ → V 3)
    (α κ k : ℝ) : Prop where
  valid : h.Valid g
  periodic : h.Periodic g P
  ns : h.NS g 1 src sink
  αpos : 0 < α
  pos : 0 < κ
  le : κ ≤ k
  m_src : h.m g 0 (src 0) P = Real.exp (κ * P)
  m_sink : h.m g 0 (sink 0) P = Real.exp (k * P)
  turn_src : h.Turn g src (-2*α*κ) (2*α*κ)
  turn_sink : h.Turn g sink (-2*α*κ) (2*α*κ)

namespace TwoPoles

open Growth

variable {α r : ℝ} (ht : h.TwoPoles g P src sink α κ k)
include ht

private lemma decay {f : Score} (hf : h.Factor g f) (hs : Steady P f)
    (h₁ : DecayAt (-1) (exponential r * f) src) (h₂ : DecayAt (-1) (exponential r * f) sink) :
    Decay (-1) (exponential r * f) :=
  ht.ns.neg.decay ht.periodic.pos (by simp)
    ((tame_exponential _).toFactor.mul hf) ((steady_exponential _).mul hs) h₂ h₁

variable [RayAPI]

lemma north : h.Rated g P src κ :=
  ⟨ht.valid, ht.periodic, ht.ns.sourcePole.orbit,
    (ht.ns.periodic ht.valid ht.periodic (by simp)).1, ht.m_src⟩

lemma south : h.Rated g P sink k :=
  ⟨ht.valid, ht.periodic, ht.ns.sinkPole.orbit,
    (ht.ns.periodic ht.valid ht.periodic (by simp)).2, ht.m_sink⟩

lemma m_hi (hr : r < κ) : Decay (-1) (exponential (-r) * h.m g) :=
  ht.decay ht.valid.raw.factor_m (ht.valid.raw.steady_m ht.periodic)
    (ht.north.decay_mult hr) (ht.south.decay_mult (hr.trans_le ht.le))

lemma m_lo (hr : k < r) : Decay (-1) (exponential r * (h.m g)⁻¹) :=
  ht.decay ht.valid.raw.factor_inv_m (ht.valid.raw.steady_inv_m ht.periodic)
    (ht.north.decay_inv (ht.le.trans_lt hr)) (ht.south.decay_inv hr)

lemma slow_a (hr : 2*α*κ ≤ r) : Decay (-1) (exponential r * h.a g) :=
  ht.decay ht.valid.raw.factor_a (ht.valid.raw.steady_a ht.periodic)
    (decay_mono ht.turn_src.upper hr) (decay_mono ht.turn_sink.upper hr)

lemma slow_b (hr : 2*α*κ ≤ r) : Decay (-1) (exponential r * h.b g) :=
  ht.decay ht.valid.raw.factor_b (ht.valid.raw.steady_b ht.periodic)
    (decay_mono ht.turn_src.lower (by rarith [hr]))
    (decay_mono ht.turn_sink.lower (by rarith [hr]))

lemma gentle (ha : α ≤ 0.0001) (hk : k ≤ 1.05 * κ) :
    h.Gentle g (-1) κ := by
  have hr : 2*α*κ ≤ -(-0.001 * κ) := by
    linarith only [mul_le_mul_of_nonneg_right ha ht.pos.le, ht.pos]
  refine ⟨ht.pos, ?_, ?_, ?_, ?_⟩ <;> rw [wt_exp, mul_neg_one]
  · exact ht.m_hi (by linarith only [ht.pos])
  · exact ht.m_lo (by linarith only [ht.pos, hk])
  · exact ht.slow_b hr
  · exact ht.slow_a hr

lemma strict {j : ℕ} (hj : j * α ≤ 0.01) : h.Strict g (-1) j := by
  intro i hi
  refine exp_pow_decay (ht.m_hi ?_) (ht.slow_a le_rfl) (a_nonneg h g)
  have hi' : i * α ≤ (0.01:ℝ) :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) ht.αpos.le).trans hj
  linarith only [mul_le_mul_of_nonneg_right hi' ht.pos.le, ht.pos]

end TwoPoles

lemma Star.two [RayAPI] (hs : h.Star g κ b k μ) {α : ℝ}
    (ha : 0 < α) (hp : 0 < κ) (hk : κ ≤ k)
    (hb : ∀ i, b i ∈ Ioo 0 (2*α*κ)) (hm : μ ∈ Ioo 0 (2*α*κ)) :
    h.TwoPoles g 1 (fun _ => N) (fun _ => -N) α κ k where
  valid := hs.css.valid
  periodic := hs.css.periodic zero_lt_one
  ns := hs.ns (fun i => (hb i).1) hm.1
  αpos := ha
  pos := hp
  le := hk
  m_src := by rw [hs.css.m_exp rad_N hs.north, hs.north_grav, sub_zero]
  m_sink := by rw [hs.css.m_exp hs.sink.rad_one hs.south, hs.south_grav, sub_zero]
  turn_src := by
    refine hs.source.turn fun i => ?_
    cases i using Fin.cases with
    | zero => simp
    | succ i =>
      intro
      rw [tx_succ]
      exact ⟨by rarith [(hb i).1, ha * hp], (hb i).2⟩
  turn_sink := hs.sink.turn fun _ _ => ⟨by rarith [hm.2], by rarith [hm.1, ha * hp]⟩

lemma PoleNumbers.less (hn : PoleNumbers a κ b k) : κ < k := by
  linarith only [hn.k_lo, sq_nonneg κ]

lemma Pole.two (hp : h.Pole g P a src sink κ b k) :
    h.TwoPoles g P src sink (Frame.common a) κ k := by
  have ha := Frame.common_pos a
  have hk : 0 < κ := hp.numbers.valid.κ_pos
  refine ⟨hp.valid, hp.periodic, hp.ns, ha, hk, hp.numbers.less.le,
    hp.m_src, hp.m_sink, hp.turn_src, hp.turn_sink.mono le_rfl ?_⟩
  linarith only [mul_pos ha hk]

/-! ## Station uniqueness -/

namespace Pole

variable (hp : h.Pole g P a src sink κ b k)
include hp

omit hp in
private lemma eq_orbit {σ : ℝ} (hn : h.NS g σ src sink) (hσ : |σ| = 1)
    (hq : h.Orbit g q) {ε : ℝ} (he : 0 < ε) (hfar : ∀ t, ε < dist (q t) (sink t)) :
    q = src := by
  funext s
  by_contra heq
  obtain ⟨T,hT⟩ := hn.forward (hq.rad s) heq ε he
  have hu := hT (s+σ*T) (span_mv hσ s T).ge
  rw [hq.step] at hu
  exact (hfar _).not_ge hu

omit hp in
private lemma far {x y : V 3} (hx : x 0 ≤ 0)
    (hy : rad (y - N) < (10^6:ℝ)⁻¹) : 1/2 < dist x y := by
  have hd : 1 ≤ dist x N := by
    rw [dist_comm, dist_eq_norm]
    refine le_trans ?_ (norm_le_pi_norm (N-x) 0)
    rw [Real.norm_eq_abs, Pi.sub_apply, N_axis]
    exact (by rarith [hx] : 1 ≤ 1 - x 0).trans (le_abs_self _)
  have hu : dist y N < 1/2 := by
    rw [dist_eq_norm]
    exact (norm_le_rad _).trans_lt (hy.trans (by norm_num))
  rarith [hd, hu, dist_triangle x y N]

lemma eq_sink (hq : h.Orbit g q) (hlo : ∀ t, q t 0 ≤ 0) : q = sink :=
  eq_orbit hp.ns.neg (by simp) hq (by norm_num : (0:ℝ) < 1/2)
    (fun t => far (hlo t) (hp.near_src t))

lemma eq_src (hq : h.Orbit g q) (hhi : ∀ t, 0 ≤ q t 0) : q = src := by
  refine eq_orbit hp.ns (by simp) hq (by norm_num : (0:ℝ) < 1/2) fun t => ?_
  rw [← dist_neg_neg]
  apply far (neg_nonpos.mpr (hhi t))
  rw [show -sink t - N = -(sink t + N) by abel, rad_neg]
  exact hp.near_sink t

lemma unique [RayAPI] {src' sink' : ℝ → V 3} {κ' : ℝ} {b' : V 2} {k' : ℝ}
    (hp' : h.Pole g P a src' sink' κ' b' k') :
    src' = src ∧ sink' = sink ∧ κ' = κ ∧ b' = b ∧ k' = k := by
  obtain ⟨rfl,rfl⟩ := hp.ns.unique hp.valid hp.periodic (by simp) hp'.ns
  have hu : Function.Injective (fun r => Real.exp (r * P)) :=
    fun _ _ h => mul_right_cancel₀ hp.periodic.pos.ne' (Real.exp_injective h)
  obtain ⟨e,ha⟩ := hp.axes
  obtain ⟨e',ha'⟩ := hp'.axes
  exact ⟨rfl, rfl, hu (hp'.m_src.symm.trans hp.m_src),
    hp.cones.unique hp.valid hp.two.north.orbit hp.long hp.two.north.period ha' ha,
    hu (hp'.m_sink.symm.trans hp.m_sink)⟩

end Pole

/-! ## Shift and repetition -/

section

variable [RayAPI]

lemma Turn.shift {lo hi : ℝ} (ht : h.Turn g q lo hi) (hv : h.Valid g) (u : ℝ) :
    (h.shift u).Turn (Bichar.shift u g) (fun s => q (s+u)) lo hi where
  lower := ht.lower.shift u fun _ _ _ => by
    simp only [Pi.mul_apply, hv.raw.shift_b, exponential, add_sub_add_right_eq_sub]
  upper := ht.upper.shift u fun _ _ _ => by
    simp only [Pi.mul_apply, hv.raw.shift_a, exponential, add_sub_add_right_eq_sub]

lemma Axes.shift (ha : h.Axes g P q b e) (hv : h.Valid g) (u : ℝ) :
    (h.shift u).Axes (Bichar.shift u g) P (fun s => q (s+u)) b (fun i s => e i (s+u)) where
  period i s := by simpa only [add_right_comm s u P] using ha.period i (s+u)
  tang i _ := ha.tang i _
  step i s t := by rw [hv.raw.shift_jac, ha.step, add_sub_add_right_eq_sub]
  cone i _ := ha.cone i _

lemma ConeTest.shift (hc : h.ConeTest g q) (hv : h.Valid g) (u : ℝ) :
    (h.shift u).ConeTest (Bichar.shift u g) (fun s => q (s+u)) where
  anglePos _ := hc.anglePos _
  pPos _ := hc.pPos _
  cone i s t v ht hn hcone hl := by
    rw [hv.raw.shift_jac]
    exact hc.cone i _ _ v ht hn hcone (by rwa [add_sub_add_right_eq_sub])
  display i j s := hc.display i j (s+u)

variable (hp : h.Pole g P a src sink κ b k)
include hp

lemma Pole.shift (u : ℝ) :
    (h.shift u).Pole (Bichar.shift u g) P a (fun s => src (s+u)) (fun s => sink (s+u)) κ b k where
  valid := hp.valid.shift u
  periodic := hp.periodic.shift u
  long := hp.long
  ns := hp.ns.shift hp.valid.raw u
  numbers := hp.numbers
  m_src := by rw [hp.valid.raw.shift_m, zero_add, add_comm, hp.two.north.ret]
  m_sink := by rw [hp.valid.raw.shift_m, zero_add, add_comm, hp.two.south.ret]
  turn_src := hp.turn_src.shift hp.valid u
  turn_sink := hp.turn_sink.shift hp.valid u
  axes := by
    obtain ⟨e,ha⟩ := hp.axes
    exact ⟨_, ha.shift hp.valid u⟩
  cones := hp.cones.shift hp.valid u
  near_src _ := hp.near_src _
  near_sink _ := hp.near_sink _

lemma Pole.rep {n : ℕ} (hn : 0 < n) : h.Pole g (n • P) a src sink κ b k :=
  { hp with
    periodic := hp.periodic.nsmul hn
    long := by
      have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
      rw [nsmul_eq_mul]
      exact one_le_mul_of_one_le_of_one_le hn' hp.long
    m_src := hp.two.north.rep n
    m_sink := hp.two.south.rep n
    axes := by
      obtain ⟨e,ha⟩ := hp.axes
      exact ⟨e, { ha with period := fun i => (ha.period i).nsmul n }⟩ }

end

end

/-! ## Metric germ on a sheet -/

/-- Start with a valid sheet, then change the metric outside a neighborhood. -/
structure SameGerm (h : Sheet) (g g' : Met) : Prop where
  start : h.Valid g
  germ (s : ℝ) (x : V 3) : g =ᶠ[𝓝 (h.pt s x)] g'

variable {h : Sheet} {g g' : Met} {σ : ℝ} {κ k μ P : ℝ} {q src sink : ℝ → V 3}

lemma Valid.germ (hv : h.Valid g) (he : ∀ s x, rad x = 1 → g =ᶠ[𝓝 (h.pt s x)] g') :
    h.SameGerm g g' :=
  ⟨hv, fun s x => by
    simpa only [pt, hv.canonical.phase] using he s _ (rad_angle x)⟩

namespace SameGerm
open SmoothBranching.Extensions

variable (hg : h.SameGerm g g')
include hg

lemma lives_ray (s : ℝ) (x : V 3) (t : ℝ) :
    Lives g' s (h.phase s x) t ∧ ray g' s (h.phase s x) t = ray g s (h.phase s x) t := by
  have ht : Through g {z | g' =ᶠ[𝓝 z] g} s (h.phase s x) t := by
    refine ⟨hg.start.lives .., fun u _ => ?_⟩
    change g' =ᶠ[𝓝 (tx u (pRay g s _ u).1)] g
    rw [hg.start.invariant]
    exact (hg.germ ..).symm
  obtain ⟨ht',he⟩ := ht.congr (g' := g') (fun _ hx => hx)
  exact ⟨ht'.lives, he⟩

lemma pray (s : ℝ) (x : V 3) (t : ℝ) :
    pRay g' s (h.phase s x) t = pRay g s (h.phase s x) t :=
  congrArg _ (hg.lives_ray s x t).2

lemma at_phase (s : ℝ) (x : V 3) :
    g' (tx s (h.phase s x).1) = g (tx s (h.phase s x).1) :=
  (hg.germ s x).symm.self_of_nhds

lemma cov : h.cov g' = h.cov g := by
  funext s x
  simp only [Sheet.cov, Bichar.cov, hg.at_phase]

lemma step : h.step g' = h.step g := by
  funext s x t
  simp only [Sheet.step, hg.pray]

lemma m : h.m g' = h.m g := by
  funext s x t
  simp only [Sheet.m, mult, (hg.lives_ray s x t).2]

lemma valid : h.Valid g' :=
  { hg.start with
    conormal := by rw [hg.cov]; exact hg.start.conormal
    lives := fun s x t => (hg.lives_ray s x t).1
    invariant := fun s x t => by rw [hg.pray, hg.step]; exact hg.start.invariant .. }

lemma symm : h.SameGerm g' g := ⟨hg.valid, fun s x => (hg.germ s x).symm⟩

lemma jac : h.jac g' = h.jac g := by
  unfold Sheet.jac
  rw [hg.step]

lemma b : h.b g' = h.b g := by
  unfold Sheet.b
  rw [hg.jac]

lemma a : h.a g' = h.a g := by
  unfold Sheet.a
  rw [hg.b, hg.step]

lemma orbit (ho : h.Orbit g q) : h.Orbit g' q :=
  ⟨ho.rad, by rw [hg.step]; exact ho.step⟩

lemma attractor (ha : h.Attractor g σ q) : h.Attractor g' σ q :=
  ⟨hg.orbit ha.orbit, hg.b.symm ▸ ha.decays⟩

lemma basin : h.Basin g' σ q = h.Basin g σ q := by
  unfold Basin
  rw [hg.step]

lemma ns (hn : h.NS g σ src sink) : h.NS g' σ src sink where
  sourcePole := hg.attractor hn.sourcePole
  sinkPole := hg.attractor hn.sinkPole
  ne := hn.ne
  backward := by rw [hg.basin]; exact hn.backward
  forward := by rw [hg.basin]; exact hn.forward

variable {j : ℕ}

lemma strict (hs : h.Strict g σ j) : h.Strict g' σ j := by
  unfold Strict
  rw [hg.m, hg.a]
  exact hs

lemma pinRates (hp : h.PinRates g σ j q) : h.PinRates g' σ j q := by
  have hw : h.wRatio g' q = h.wRatio g q := by
    unfold wRatio
    rw [hg.step]
  exact {
    orbit := hg.orbit hp.orbit
    positive := by rw [hg.m, hg.a]; exact hp.positive
    weight := by rw [hg.m, hw]; exact hp.weight
    weightInv := by rw [hg.m, hg.a, hw]; exact hp.weightInv }

lemma gentle (hx : h.Gentle g σ κ) : h.Gentle g' σ κ where
  pos := hx.pos
  m_hi := by rw [hg.m]; exact hx.m_hi
  m_lo := by rw [hg.m]; exact hx.m_lo
  slow_b := by rw [hg.b]; exact hx.slow_b
  slow_a := by rw [hg.a]; exact hx.slow_a

lemma wind : h.wind g' = h.wind g := by
  funext x
  rw [Sheet.wind, Sheet.wind, ← (hg.germ 0 x).self_of_nhds]

lemma grav : h.grav g' = h.grav g := by
  funext x
  have he := hg.germ 0 x
  have hsq : timeSq g =ᶠ[𝓝 (h.phase 0 x).1] timeSq g' := by
    have hc : ContinuousAt (tx 0) (h.phase 0 x).1 :=
      continuousAt_const.tx continuousAt_id
    filter_upwards [hc.eventually he] with y hy
    simp only [timeSq, hy]
  rw [Sheet.grav, Sheet.grav, hsq.fderiv_eq, he.self_of_nhds]

lemma star {d : V 2} (hs : h.Star g κ d k μ) (hsteady : SteadyMetric g') :
    h.Star g' κ d k μ where
  css := ⟨hg.valid, hsteady, hs.css.static⟩
  facing := hs.facing
  lyap := by rw [hg.wind]; exact hs.lyap
  north := hg.wind.symm ▸ hs.north
  south := hg.wind.symm ▸ hs.south
  north_D := by rw [hg.wind]; exact hs.north_D
  south_D := by rw [hg.wind]; exact hs.south_D
  north_grav := hg.grav.symm ▸ hs.north_grav
  south_grav := hg.grav.symm ▸ hs.south_grav

lemma turn {lo hi : ℝ} (ht : h.Turn g q lo hi) : h.Turn g' q lo hi :=
  ⟨hg.b.symm ▸ ht.lower, hg.a.symm ▸ ht.upper⟩

lemma pole {d : V 2}
    (hp : h.Pole g P j src sink κ d k) (he : Bichar.shift P g' = g') :
    h.Pole g' P j src sink κ d k :=
  { hp with
    valid := hg.valid
    periodic := ⟨hp.periodic.pos, he, hp.periodic.sheet⟩
    ns := hg.ns hp.ns
    m_src := hg.m.symm ▸ hp.m_src
    m_sink := hg.m.symm ▸ hp.m_sink
    turn_src := hg.turn hp.turn_src
    turn_sink := hg.turn hp.turn_sink
    axes := by
      obtain ⟨e,ha⟩ := hp.axes
      exact ⟨e, { ha with step := by rw [hg.jac]; exact ha.step }⟩
    cones := { hp.cones with cone := by rw [hg.jac]; exact hp.cones.cone } }

end SameGerm

section

/-! ## Summary -/

variable [RayAPI] {a : ℕ} {b : V 2}

theorem Star.proved (hs : h.Star g κ b k μ) : h.StarLaws g κ b k μ where
  congr hk he := (hs.css.valid.germ he).star hs hk
  ns := hs.ns
  rates ha hα hp hk hb hm :=
    have ht := hs.two ha hp hk.1 hb hm
    ⟨ht.gentle hα hk.2, fun _ => ht.strict⟩

theorem Pole.proved (hp : h.Pole g P a src sink κ b k) : h.PoleLaws g P a src sink κ b k where
  periodic_src := hp.two.north.period
  periodic_sink := hp.two.south.period
  periodic_mult_src := hp.two.north.ret
  periodic_mult_sink := hp.two.south.ret
  eq_src := hp.eq_src
  eq_sink := hp.eq_sink
  unique := hp.unique
  decay_mult := hp.two.m_hi
  decay_mult_inv := hp.two.m_lo
  decay_a := hp.two.slow_a le_rfl
  decay_b := hp.two.slow_b le_rfl
  gentle ha hk := hp.two.gentle ha (by
    have hp' := hp.two.pos
    linarith only [hp.numbers.k_hi, hp', mul_le_mul_of_nonneg_left hk hp'.le])
  strict := hp.two.strict
  congr hg he := (hp.valid.germ he).pole hp hg
  shift := hp.shift
  rep := hp.rep
  red := red hp hp.two.north.period
  slow ha := ha.slow hp.cones hp.valid hp.two.north.orbit hp.periodic hp.two.north.period κ

end

/-! ## Finite tests for transfer -/

variable {x v : V 3} {i : Fin 2} {b : V 2} {e : Fin 2 → ℝ → V 3}

structure ConeUnit (i : Fin 2) (x v : V 3) : Prop where
  unit : rad v = 1
  tang : x ⬝ᵥ v = 0
  closed : InCone i v

def FrameCone (i : Fin 2) (w : V 3) : Prop :=
  ∀ j : Fin 2, j ≠ i → |w j.succ| < w i.succ / 10

/-- Predicate format (nested logical connectives), tested at one time. -/
def Aperture (h : Sheet) (g : Met) (src sink : ℝ → V 3) (s : ℝ) : Prop :=
  rad (src s - N) < (10^6:ℝ)⁻¹ ∧
  rad (sink s + N) < (10^6:ℝ)⁻¹ ∧
  0 < src s 0 ∧
  0 < h.p s (src s) 0 ∧
  ∀ i v, ConeUnit i (src s) v →
    FrameCone i (fderiv ℝ (h.phase s) (src s) v).1 ∧
    ∀ d ∈ Icc (1:ℝ) 2,
      InConeStrict i (h.jac g s (src s) (s + coneDir i * d) v)

lemma ConeUnit.ne (hv : ConeUnit i x v) : v ≠ 0 := rad_pos_iff.mp (hv.unit.symm ▸ zero_lt_one)

lemma ConeUnit.pos (hv : ConeUnit i x v) (hx : 0 < x 0) : 0 < v i.succ :=
  hv.closed.pos hx.ne' hv.tang hv.ne

lemma InCone.coneUnit (hc : InCone i v) (ht : x ⬝ᵥ v = 0) (hn : v ≠ 0) :
    ConeUnit i x (dir v) :=
  ⟨rad_dir hn, by rw [dir, dotProduct_smul, ht, smul_zero],
    hc.smul (inv_nonneg.mpr (rad_pos_iff.mpr hn).le)⟩

private lemma ConeUnit.exists_smul (hc : InCone i v) (ht : x ⬝ᵥ v = 0) (hn : v ≠ 0) :
    ∃ (c : ℝ) (w : V 3), 0 < c ∧ ConeUnit i x w ∧ v = c • w :=
  have hp := rad_pos_iff.mpr hn
  ⟨rad v, dir v, hp, hc.coneUnit ht hn, by rw [dir, smul_inv_smul₀ hp.ne']⟩

lemma FrameCone.smul {c : ℝ} (h : FrameCone i v) (hc : 0 < c) : FrameCone i (c • v) := by
  intro j hj
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hc, mul_div_assoc]
  exact mul_lt_mul_of_pos_left (h _ hj) hc

lemma ConeTest.aperture (hc : h.ConeTest g src) {s : ℝ}
    (hs : rad (src s - N) < (10^6:ℝ)⁻¹) (hk : rad (sink s + N) < (10^6:ℝ)⁻¹) :
    h.Aperture g src sink s :=
  ⟨hs, hk, hc.anglePos s, hc.pPos s, fun i v hv =>
    ⟨fun j hj => hc.display i j s v hj hv.tang hv.ne hv.closed,
      fun d hd => hc.cone i _ _ _ hv.tang hv.ne hv.closed
        (by rwa [span_mv (coneDir.abs_one i)])⟩⟩

lemma aperture_cones (ha : ∀ s, h.Aperture g src sink s) : h.ConeTest g src where
  anglePos s := (ha s).2.2.1
  pPos s := (ha s).2.2.2.1
  cone i s t v ht hn hc hl := by
    obtain ⟨c,w,hp,hw,rfl⟩ := ConeUnit.exists_smul hc ht hn
    have he := ((ha s).2.2.2.2 i w hw).2 _ hl
    rw [coneDir.mul_mul, add_sub_cancel] at he
    rw [map_smul]
    exact he.smul hp
  display i j s v hj ht hn hc := by
    obtain ⟨c,w,hp,hw,rfl⟩ := ConeUnit.exists_smul hc ht hn
    rw [map_smul]
    exact (((ha s).2.2.2.2 i w hw).1.smul hp) j hj

lemma aperture_period [RayAPI] (hv : h.Valid g) (hp : h.Periodic g P)
    (hs : Function.Periodic src P) (hk : Function.Periodic sink P) :
    Function.Periodic (h.Aperture g src sink) P := by
  intro s
  have he : h.phase (s+P) = h.phase s := funext (hp.phase_period s)
  simp only [Aperture, hs s, hk s, ← phase_snd, he, add_right_comm s P, hv.raw.jac_period hp]

namespace Axes

/-- Log displacement along an axis. The e-normalization constant is arbitrary. -/
def level (b : V 2) (e : Fin 2 → ℝ → V 3) (i : Fin 2) (s : ℝ) : ℝ :=
  b i * s + Real.log (e i s i.succ)

variable (ha : h.Axes g P q b e)
include ha

lemma coneUnit (i : Fin 2) (s : ℝ) : ConeUnit i (q s) (dir (e i s)) :=
  (ha.cone i s).closed.coneUnit (ha.tang ..) (ha.cone i s).ne

lemma unit_eigen (i : Fin 2) :
    h.jac g 0 (q 0) (coneDir i * P) (dir (e i 0)) =
      Real.exp (b i * (coneDir i * P)) • dir (e i 0) := by
  rw [dir, map_smul, (ha.eigen i).eigen, smul_comm]

lemma unit_ratio (i : Fin 2) :
    let v := dir (e i 0)
    h.jac g 0 (q 0) (coneDir i * P) v i.succ / v i.succ =
      Real.exp (b i * (coneDir i * P)) := by
  dsimp only
  rw [ha.unit_eigen, Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀]
  rw [dir, Pi.smul_apply, smul_eq_mul]
  have hc := ha.cone i 0
  exact (mul_pos (inv_pos.mpr (rad_pos_iff.mpr hc.ne)) hc.pos).ne'

lemma period_level (i : Fin 2) :
    level b e i P - level b e i 0 = b i * P := by
  rw [level, level, (ha.period i).eq, mul_zero, zero_add, add_sub_cancel_right]

lemma step_level (i : Fin 2) (s t : ℝ) :
    let v := dir (e i s)
    level b e i t - level b e i s =
      Real.log (h.jac g s (q s) t v i.succ) - Real.log (v i.succ) := by
  dsimp only
  have hr := (inv_pos.mpr (rad_pos_iff.mpr (ha.cone i s).ne)).ne'
  have ht := (ha.cone i t).pos.ne'
  simp only [dir, map_smul, ha.step, Pi.smul_apply, smul_eq_mul]
  rw [level, level, Real.log_mul hr (mul_ne_zero (Real.exp_pos _).ne' ht),
    Real.log_mul (Real.exp_pos _).ne' ht, Real.log_mul hr (ha.cone i s).pos.ne',
    Real.log_exp]
  ring

end Axes

/-- Exact rate read from a seam multiplier. -/
def poleMark (h : Sheet) (g : Met) (P : ℝ) (q : ℝ → V 3) : ℝ :=
  Real.log (h.m g 0 (q 0) P) / P

lemma poleMark_ret [RayAPI] (hv : h.Valid g) (hP : 0 < P) (q : ℝ → V 3) :
    h.m g 0 (q 0) P = Real.exp (h.poleMark g P q * P) := by
  rw [poleMark, div_mul_cancel₀ _ hP.ne', Real.exp_log (hv.raw.m_pos ..)]

lemma poleMark_eq (hP : 0 < P)
    (hm : h.m g 0 (q 0) P = Real.exp (κ * P)) : h.poleMark g P q = κ := by
  rw [poleMark, hm, Real.log_exp, mul_div_cancel_right₀ _ hP.ne']

def lightLevel (h : Sheet) (g : Met) (q : ℝ → V 3) (t : ℝ) : ℝ :=
  Real.log (h.m g 0 (q 0) t)

lemma light_step [RayAPI] (hv : h.Valid g) (ho : h.Orbit g q) (s t : ℝ) :
    h.lightLevel g q t - h.lightLevel g q s = Real.log (h.m g s (q s) t) := by
  rw [lightLevel, lightLevel, hv.raw.orbit_m_comp ho 0 s t,
    Real.log_mul (hv.raw.m_pos ..).ne' (hv.raw.m_pos ..).ne', add_sub_cancel_left]

lemma light_mean [RayAPI] (hv : h.Valid g) (ho : h.Orbit g q) (P : ℝ) :
    (h.lightLevel g q P - h.lightLevel g q 0) / P = h.poleMark g P q := by
  rw [light_step hv ho, poleMark]

section
variable [RayAPI]

/-- For the cycles argument. A single forward-period window, used in both directions.
`hb`: backward-sense operator bound measured using `a`.
`ha`: forward bound using `b`. -/
lemma turn_period {lo hi : ℝ}
    (hv : h.Valid g) (hp : h.Periodic g P)
    (ho : h.Orbit g q) (hq : Function.Periodic q P)
    (hb : Real.log (h.a g (-P) (q (-P)) 0) < P * (-lo))
    (ha : Real.log (h.b g (-P) (q (-P)) 0) < P * hi) :
    h.Turn g q lo hi := by
  have hh {f : Score} (hf : h.Factor g f) (hs : Steady P f)
      (hpos : 0 < f 0 (q 0) (-P))
      (r : ℝ) (hr : Real.log (f 0 (q 0) (-P)) < P * r) :
      DecayAt (-1) (exponential r * f) q := by
    refine decayAt_of_period (by simp) hp.pos
      ((tame_exponential _).toFactor.mul hf) ((steady_exponential _).mul hs) ho hq ?_
    simp only [Pi.mul_apply, exponential, neg_one_mul, sub_zero]
    rw [← Real.exp_log hpos, ← Real.exp_add, Real.exp_lt_one_iff]
    rarith [hr]
  rw [Sheet.a, ho.step] at hb
  exact ⟨hh hv.raw.factor_b (hv.raw.steady_b hp) (hv.raw.b_pos 0 (ho.rad 0) _) _ hb,
    hh hv.raw.factor_a (hv.raw.steady_a hp) (hv.raw.a_pos ..) _ (by rwa [Sheet.a, ho.step])⟩

end

lemma InConeStrict.eventually (hc : InConeStrict i v) :
    ∀ᶠ w in 𝓝 v, InConeStrict i w :=
  eventually_all.mpr fun j => eventually_all.mpr fun hj =>
    (isOpen_lt (continuous_apply j.succ).abs
      ((continuous_apply i.succ).div_const _)).mem_nhds (hc j hj)

lemma FrameCone.eventually (hc : FrameCone i v) :
    ∀ᶠ w in 𝓝 v, FrameCone i w :=
  eventually_all.mpr fun j => eventually_all.mpr fun hj =>
    (isOpen_lt (continuous_apply j.succ).abs
      ((continuous_apply i.succ).div_const _)).mem_nhds (hc j hj)

lemma coneUnit_lim {E : Type*} {l : Filter E} [l.NeBot] {xs vs : E → V 3}
    (hx : Tendsto xs l (𝓝 x)) (hv : Tendsto vs l (𝓝 v))
    (hp : ∀ᶠ y in l, ConeUnit i (xs y) (vs y)) : ConeUnit i x v := by
  have ht a := ((continuous_apply a).tendsto v).comp hv
  exact {
    unit := (isClosed_eq continuous_rad continuous_const).mem_of_tendsto hv
      (hp.mono fun _ h => h.unit)
    tang := (isClosed_eq (continuous_fst.dotProduct continuous_snd) continuous_const).mem_of_tendsto
      (hx.prodMk_nhds hv) (hp.mono fun _ h => h.tang)
    closed := fun j hj => le_of_tendsto_of_tendsto (ht j.succ).abs
      ((ht i.succ).div_const _) (hp.mono fun _ h => h.closed j hj) }

lemma PoleNumbers.persist {a : ℕ} (hp : PoleNumbers a κ b k) {E : Type*} {l : Filter E}
    {κ' k' : E → ℝ} {b' : E → V 2}
    (hκ : Tendsto κ' l (𝓝 κ)) (hb : Tendsto b' l (𝓝 b)) (hk : Tendsto k' l (𝓝 k)) :
    ∀ᶠ y in l, PoleNumbers a (κ' y) (b' y) (k' y) := by
  filter_upwards [
    (hκ.prodMk_nhds (hb.prodMk_nhds tendsto_const_nhds)).eventually hp.valid.eventually,
    (hκ.add ((hκ.pow 2).const_mul _)).eventually_lt hk hp.k_lo,
    hk.eventually_lt (hκ.add ((hκ.pow 2).const_mul _)) hp.k_hi]
  exact fun _ => PoleNumbers.mk

lemma PoleNumbers.band {a : ℕ} (hp : PoleNumbers a κ b k) (i : Fin 2) :
    b i ∈ Ioo 0 (2*Frame.common a*κ) := by
  have ha : Frame.Rates.α (κ,b,0) i < 2*Frame.common a := by
    linarith only [hp.valid.α_upper' i, Frame.common_pos a]
  exact ⟨hp.valid.b_pos i, (div_lt_iff₀ hp.valid.κ_pos).mp ha⟩

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet
