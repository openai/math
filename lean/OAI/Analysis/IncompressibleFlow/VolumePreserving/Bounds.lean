module

public import OAI.Analysis.IncompressibleFlow.VolumePreserving.Basic
public import OAI.Analysis.Calculus.JetBounds.Derivative
import OAI.Analysis.Calculus.JetBounds.Basic
import Mathlib.Analysis.Calculus.TangentCone.Prod

/-! # Gevrey bounds on motions

Joint space-time jets under elementary operations; polynomial costs.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.Analysis.IncompressibleFlow

@[expose] public noncomputable section

open Set
open scoped ContDiff

/-! ## Joint jets on time slabs and under scaling -/

namespace VolumePreserving
open scoped FastNormed

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {k : ℕ} {σ r A : ℝ}

theorem jetNorm_eq_of_eqOn {f g : E → F} {x : E} {s : Set E} (hs : UniqueDiffOn ℝ s)
    (hx : x ∈ s) (hf : ContDiffAt ℝ k f x) (hg : ContDiffAt ℝ k g x) (h : EqOn f g s) :
    jetNorm k σ r f x = jetNorm k σ r g x := by
  refine Finset.sum_congr rfl fun i hi => ?_
  have hik : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hk : (i : ℕ∞ω) ≤ k := by exact_mod_cast hik
  rw [← iteratedFDerivWithin_eq_iteratedFDeriv hs (hf.of_le hk) hx,
      h.iteratedFDerivWithin i hx, iteratedFDerivWithin_eq_iteratedFDeriv hs (hg.of_le hk) hx]

theorem JetBoundAt.of_eqOn {f g : E → F} {x : E} {s : Set E}
    (hg : JetBoundAt k σ r g x A) (hf : ContDiffAt ℝ k f x) (hs : UniqueDiffOn ℝ s) (hx : x ∈ s)
    (h : EqOn f g s) : JetBoundAt k σ r f x A := by
  refine ⟨hf, ?_⟩
  rw [jetNorm_eq_of_eqOn hs hx hf hg.smooth h]
  exact hg.le

theorem JetBoundAt.onTime {f g : ℝ × E → F} {z : ℝ × E} {s : Set ℝ}
    (hg : JetBoundAt k σ r g z A) (hf : ContDiff ℝ ∞ f) (hs : UniqueDiffOn ℝ s) (hz : z.1 ∈ s)
    (h : ∀ t ∈ s, ∀ x, f (t, x) = g (t, x)) : JetBoundAt k σ r f z A :=
  JetBoundAt.of_eqOn hg (contDiffAt_infty.mp hf.contDiffAt k)
    (hs.prod uniqueDiffOn_univ) ⟨hz, trivial⟩
    (fun p hp => h _ hp.1 p.2)

/-- Joint spacetime pullback at cost the maximum of time and space scaling factors. -/
theorem JetBoundAt.affineTime {f : ℝ × E → F} {z : ℝ × E} {a b c P Q : ℝ}
    (hf : JetBoundAt k σ P⁻¹ f (a * z.1 + b, c • z.2) A) (hP : 0 < P) (hQ : 0 < Q)
    (ha : |a| ≤ Q) (hc : |c| ≤ Q) :
    JetBoundAt k σ (P * Q)⁻¹ (fun p => f (a * p.1 + b, c • p.2)) z A := by
  let L := (a • ContinuousLinearMap.id ℝ ℝ).prodMap (c • ContinuousLinearMap.id ℝ E)
  have n : ‖L‖ ≤ Q := by
    refine L.opNorm_le_bound hQ.le fun p => ?_
    change max ‖a • p.1‖ ‖c • p.2‖ ≤ _
    simp only [norm_smul, Real.norm_eq_abs]
    exact max_le (mul_le_mul ha (le_max_left ..) (abs_nonneg _) hQ.le)
      (mul_le_mul hc (le_max_right ..) (norm_nonneg _) hQ.le)
  have e (p : ℝ × E) : (a * p.1 + b, c • p.2) = (b, (0 : E)) + L p :=
    Prod.ext (add_comm ..) (zero_add _).symm
  simp only [e] at hf ⊢
  refine hf.pull L ?_
  calc
    _ ≤ Q * (P * Q)⁻¹ := mul_le_mul_of_nonneg_right n (by positivity)
    _ = P⁻¹ := by rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hQ.ne', one_mul]

end VolumePreserving

namespace VolumePreserving.Motion
open scoped FastNormed FastVector

/-! ## Motions -/

/-- Spacetime lift. -/
def track (F : Motion) (z : ℝ × R3) : ℝ × R3 := (z.1, F z.1 z.2)

/-- Joint bound for velocity (weaker than a bound for the motion itself when
there is large accumulated distortion). -/
def VelBound (F : Motion) (P : ℝ) : Prop :=
  ∀ k z, JetBoundAt k 2 P⁻¹ (Function.uncurry F.velocity) z P

theorem smooth_disp (F : Motion) : ContDiff ℝ ∞ F.disp := F.smooth.sub contDiff_snd

theorem smooth_track (F : Motion) : ContDiff ℝ ∞ F.track := contDiff_fst.prodMk F.smooth

variable {F G : Motion} {P Q : ℝ}

theorem Bound.pos (h : F.Bound P) : 0 < P := one_pos.trans_le h.one_le

theorem Bound.symm (h : F.Bound P) : F.symm.Bound P := ⟨h.one_le, h.bwd, h.fwd⟩

theorem Bound.jetNorm (h : F.Bound P) (k : ℕ) (z : ℝ × R3) :
    JetBoundAt k 2 P⁻¹ F.disp z P := by simpa only [one_div] using h.fwd k z

theorem Bound.jetNorm_slice (h : F.Bound P) (k : ℕ) (t : ℝ) (x : R3) :
    JetBoundAt k 2 P⁻¹ (F t - id) x P :=
  (h.jetNorm k (t, x)).slice_right

theorem Bound.mono (h : F.Bound P) (hp : P ≤ Q) : F.Bound Q where
  one_le := h.one_le.trans hp
  fwd k z := ((h.fwd k z).weaken hp).shrink (one_div_le_one_div_of_le h.pos hp)
  bwd k z := ((h.bwd k z).weaken hp).shrink (one_div_le_one_div_of_le h.pos hp)

theorem VelBound.mono (h : F.VelBound P) (hP : 0 < P) (hp : P ≤ Q) : F.VelBound Q :=
  fun k z => ((h k z).weaken hp).shrink (inv_anti₀ hP hp)

theorem refl_bound : refl.Bound 1 := by
  have hd : refl.disp = fun _ => 0 := by funext _; simp [disp]
  have h (k z) : JetBoundAt k 2 (1 / 1) refl.disp z 1 := by
    rw [hd]; exact JetBoundAt.zero.weaken zero_le_one
  exact ⟨le_rfl, h, h⟩

theorem refl_velBound (hP : 0 ≤ P) : refl.VelBound P := by
  intro k z
  have hv : Function.uncurry refl.velocity = fun _ => 0 := by
    funext _; simp [velocity, Function.uncurry]
  rw [hv]
  exact JetBoundAt.zero.weaken hP

/-! ## Composition -/

theorem Bound.track_jetNorm (h : F.Bound P) (k : ℕ) (z : ℝ × R3) :
    jetSeminorm k 2 P⁻¹ F.track z ≤ 2 * P := by
  have hd := (JetBoundAt.zero (F := ℝ)).prodMk (h.jetNorm k z)
  rw [zero_add] at hd
  have e : F.track = fun z => z + ((0 : ℝ), F.disp z) := by
    funext z
    exact Prod.ext (add_zero _).symm (add_sub_cancel ..).symm
  rw [e, two_mul]
  refine (jetSeminorm_add contDiffAt_id hd.smooth).trans (add_le_add ?_ hd.hle)
  exact jetSeminorm_id.trans (max_le h.pos.le ((inv_le_one_of_one_le₀ h.one_le).trans h.one_le))

/-- Typical composition with a motion controlled at scale `P`. -/
theorem Bound.pull {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (h : F.Bound P)
    (hQ : 1 ≤ Q) {k : ℕ} {g : ℝ × R3 → E} {z A}
    (hg : JetBoundAt k 2 Q⁻¹ g (F.track z) A) :
    JetBoundAt k 2 (2 * P^2 * Q)⁻¹ (g ∘ F.track) z A := by
  refine hg.comp' (contDiff_infty.mp F.smooth_track k).contDiffAt ?_
  have hp : 1 ≤ 2 * P * Q :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) h.one_le) hQ
  have hb : 0 ≤ (2 * P * Q)⁻¹ := by positivity
  rw [show (2 * P^2 * Q)⁻¹ = (2 * P * Q)⁻¹ * P⁻¹ by rw [← mul_inv]; ring_nf]
  refine (jetSeminorm_shrink hb (inv_le_one_of_one_le₀ hp)).trans ?_
  calc
    _ ≤ (2 * P * Q)⁻¹ * (2 * P) := mul_le_mul_of_nonneg_left (h.track_jetNorm ..) hb
    _ = Q⁻¹ := by rw [mul_inv_rev, mul_assoc, inv_mul_cancel₀, mul_one]
                  exact mul_ne_zero (by norm_num) h.pos.ne'

private theorem trans_aux (h : F.Bound P) (g : G.Bound P) (k : ℕ) (z : ℝ × R3) :
    JetBoundAt k 2 (1 / (2 * P^3)) (F.trans G).disp z (2 * P^3) := by
  have hp : P ≤ P^3 := le_self_pow₀ h.one_le (by decide)
  have hb : P ≤ 2 * P^3 := hp.trans
    (le_mul_of_one_le_left (pow_nonneg h.pos.le _) (by norm_num))
  have h₁ := (h.jetNorm k z).shrink (inv_anti₀ h.pos hb)
  have h₂ := h.pull g.one_le (g.jetNorm k (F.track z))
  rw [show 2 * P^2 * P = 2 * P^3 by ring] at h₂
  have e : (F.trans G).disp = (fun z => F.disp z + (G.disp ∘ F.track) z) := by
    funext z
    simp only [disp, track, trans_apply, Function.comp_apply]
    abel
  rw [e, one_div]
  exact (h₁.add h₂).weaken (by rw [two_mul]; exact add_le_add hp hp)

theorem Bound.trans (h : F.Bound P) (g : G.Bound P) :
    (F.trans G).Bound (2 * P^3) where
  one_le := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ h.one_le)
  fwd := trans_aux h g
  bwd := trans_aux g.symm h.symm

/-! ## Changing coordinates -/

theorem Bound.reparam (h : F.Bound P) (hQ : 1 ≤ Q)
    {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) (a b : ℝ) (he : ∀ t, p t = a * t + b) (ha : |a| ≤ Q) :
    (F.reparam p hp).Bound (P * Q) := by
  have aux {F : Motion} (h : F.Bound P) (k z) :
      JetBoundAt k 2 (1 / (P * Q)) (F.reparam p hp).disp z (P * Q) := by
    have g := JetBoundAt.affineTime (h.jetNorm k _) (z := z) (b := b) (c := 1)
      h.pos (one_pos.trans_le hQ) ha (by simpa)
    simp only [← he, one_smul] at g
    rw [one_div]
    exact g.weaken (le_mul_of_one_le_right h.pos.le hQ)
  exact ⟨one_le_mul_of_one_le_of_one_le h.one_le hQ, aux h, aux h.symm⟩

theorem Bound.freeze (h : F.Bound P) (t : ℝ) : (F.freeze t).Bound P := by
  rw [← mul_one P]
  exact h.reparam le_rfl _ 0 t (by simp) (by norm_num)

theorem Bound.slot (h : F.Bound P) (hQ : 1 ≤ Q)
    {a b : ℝ} (hab : a < b) (hq : (b - a)⁻¹ ≤ Q) :
    (F.slot a b).Bound (P * Q) :=
  h.reparam hQ _ (b - a)⁻¹ (-(a / (b - a)))
    (fun t => by rw [sub_div, div_eq_inv_mul t, sub_eq_add_neg (_ * t)])
    (by rwa [abs_of_pos (inv_pos.mpr (sub_pos.mpr hab))])

lemma disp_shifted (F : Motion) (c) :
    (F.shifted c).disp = fun z => F.disp ((0, -c) + z) := by
  funext z
  simp [disp, shifted_apply, ← sub_eq_neg_add]
  abel

lemma Bound.shifted {P} (h : F.Bound P) (c : R3) : (F.shifted c).Bound P where
  one_le := h.one_le
  fwd k z := by rw [disp_shifted]; exact (h.fwd ..).shift
  bwd k z := by rw [symm_shifted, disp_shifted]; exact (h.bwd ..).shift

/-- Dilation with separate amplitude for the displacement (e.g., a tiny motion). -/
theorem dilate_disp {A c : ℝ} (hP : 0 < P) (hQ : 1 ≤ Q) (hc : c ≠ 0)
    (h₂ : |c⁻¹| ≤ Q) {k : ℕ} (h : ∀ z, JetBoundAt k 2 P⁻¹ F.disp z A) (z) :
    JetBoundAt k 2 (P * Q)⁻¹ (F.dilate c).disp z (|c| * A) := by
  have g := (JetBoundAt.affineTime (h _) (z := z) (a := 1) (b := 0)
    hP (one_pos.trans_le hQ) (by simpa) h₂).const_smul c
  simp only [one_mul, add_zero, Real.norm_eq_abs] at g
  refine g.congr (Filter.Eventually.of_forall fun x => ?_)
  simp [disp, F.dilate_apply hc, smul_sub, smul_inv_smul₀ hc]

theorem Bound.dilate (h : F.Bound P) (hQ : 1 ≤ Q)
    {c : ℝ} (hc : c ≠ 0) (h₁ : |c| ≤ Q) (h₂ : |c⁻¹| ≤ Q) :
    (F.dilate c).Bound (P * Q) := by
  have aux {F : Motion} (h : F.Bound P) (k z) :
      JetBoundAt k 2 (1 / (P * Q)) (F.dilate c).disp z (P * Q) := by
    have b : |c| * P ≤ P * Q := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left h₁ h.pos.le
    rw [one_div]
    exact (dilate_disp h.pos hQ hc h₂ (h.jetNorm k) z).weaken b
  refine ⟨one_le_mul_of_one_le_of_one_le h.one_le hQ, aux h, ?_⟩
  rw [symm_dilate]
  exact aux h.symm

/-! ## Passage to closed time slabs -/

/-- Motions coincide for a sufficiently rich set of times including `t`.
Thus they have identical jets (assuming joint smoothness as for motions). -/
def AgreesAt (F G : Motion) (t : ℝ) : Prop :=
  ∃ s : Set ℝ, t ∈ s ∧ UniqueDiffOn ℝ s ∧ ∀ u ∈ s, F u = G u

theorem AgreesAt.invert {t : ℝ} (h : F.AgreesAt G t) : F.symm.AgreesAt G.symm t :=
  let ⟨s, hs, hu, he⟩ := h
  ⟨s, hs, hu, fun u h => symm_eq_of_eq (he u h)⟩

theorem AgreesAt.jetNorm {k σ r A} {z : ℝ × R3} (h : F.AgreesAt G z.1)
    (hg : JetBoundAt k σ r G.disp z A) : JetBoundAt k σ r F.disp z A := by
  obtain ⟨s, hs, hu, he⟩ := h
  exact JetBoundAt.onTime hg F.smooth_disp hu hs (fun u h _ => by simp [disp, he u h])

theorem bound_of_agreesAt (h : ∀ t, ∃ G, F.AgreesAt G t ∧ G.Bound P) : F.Bound P where
  one_le := (h 0).choose_spec.2.one_le
  fwd k z :=
    let ⟨_, he, b⟩ := h z.1
    he.jetNorm (b.fwd k z)
  bwd k z :=
    let ⟨_, he, b⟩ := h z.1
    he.invert.jetNorm (b.bwd k z)

/-! ## Velocity from motion -/

theorem fderiv_disp (F : Motion) (t : ℝ) (x : R3) :
    fderiv ℝ F.disp (t, x) (1, 0) = F.velocity t (F t x) :=
  (fderiv_left_eq (f := Function.curry F.disp) (F.smooth_disp.differentiable (by simp) (t, x))
    1).symm.trans (((F.hasDerivAt t x).sub_const x).deriv)

theorem Bound.fderiv_disp_jetNorm (h : F.Bound P) (k : ℕ) (z : ℝ × R3) :
    JetBoundAt k 2 (4 * P)⁻¹ (fderiv ℝ F.disp) z (4 * P^2) := by
  have g := (h.jetNorm (k + 1) z).fderiv_quarter (inv_pos.mpr h.pos)
  rwa [div_eq_mul_inv, ← mul_inv_rev, div_inv_eq_mul, mul_assoc, ← sq] at g

theorem Bound.velBound (h : F.Bound P) : F.VelBound (8 * P^3) := by
  intro k z
  have e : Function.uncurry F.velocity =
      (fun z => fderiv ℝ F.disp z (1, 0)) ∘ F.symm.track := by
    funext z
    simp [Function.uncurry, track, fderiv_disp]
  rw [e, show 8 * P^3 = 2 * P^2 * (4 * P) by ring]
  have hQ : 1 ≤ 4 * P := one_le_mul_of_one_le_of_one_le (by norm_num) h.one_le
  refine h.symm.pull hQ ?_
  apply ((h.fderiv_disp_jetNorm k _).clm_apply (.const (1, 0))).weaken
  rw [show ‖((1 : ℝ), (0 : R3))‖ = 1 by simp, mul_one]
  rw [show 2 * P^2 * (4 * P) = (4 * P^2) * (2 * P) by ring]
  exact le_mul_of_one_le_right (by positivity)
    (one_le_mul_of_one_le_of_one_le (by norm_num) h.one_le)

lemma finiteAt (F : Motion) (t) (k : ℕ) (x) : ContDiffAt ℝ k (F t) x :=
  (contDiff_infty.mp (F.smooth_at t) k).contDiffAt

/-! ## Orthogonal coordinates -/

theorem Bound.conjOrtho (O : R3 ≃ₗᵢ[ℝ] R3) (h : F.Bound P) :
    (F.conjOrtho O).Bound P := by
  let L := (ContinuousLinearMap.id ℝ ℝ).prodMap
    O.symm.toLinearIsometry.toContinuousLinearMap
  have hn : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun x => by
    change ‖(x.1, O.symm x.2)‖ ≤ _
    simp [Prod.norm_def]
  have hs := mul_le_of_le_one_left (one_div_nonneg.mpr h.pos.le) hn
  have aux {F : Motion} (h : F.Bound P) (k z) : JetBoundAt k 2 (1 / P) (F.conjOrtho O).disp z P := by
    have e : (F.conjOrtho O).disp = fun y => O (F.disp (L y)) := by
      funext y
      change O (F y.1 (O.symm y.2)) - _ = O (F y.1 (O.symm y.2) - O.symm y.2)
      rw [map_sub, LinearIsometryEquiv.apply_symm_apply]
    rw [e]
    have hg := ((h.fwd k (L z)).precomp L hs).map O.toLinearIsometry.toContinuousLinearMap
    rw [LinearIsometry.norm_toContinuousLinearMap, one_mul] at hg
    exact hg
  exact ⟨h.one_le, aux h, aux h.symm⟩

end VolumePreserving.Motion

end

end OAI.Analysis.IncompressibleFlow
