module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LeadingFrame.EstimateThroughOneTiltedStroke
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Geo.Geometry
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LeadingFrame.WeightedContraction
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Stroke.AxialAlgebra
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.Analysis.AsymptoticField.CIWidth


open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.LeadingFrame
open Analysis.AsymptoticField MovingDomain Set Matrix
open scoped FastCol Matrix.Norms.Elementwise

section
variable [Scale]
open scoped FastMatrix

section Instantaneous
variable {r : River} {p p' : Path} {s : Shot} {n : 𝓡 → AsymptoticVector3}
variable {h c e : ℝ} {flex : Prop} {t : 𝓡}
variable {f : GramTriple}

/-! ## Update -/

def gainFrame (p : Pose) (T U : AsymptoticMatrix3) : Pose :=
  (p.1 * U, p.2 * U + p.1 * T)

namespace Cast
variable (hc : Cast r p p' s n h c e flex)
include hc

theorem runs (hr : r.OK) : Runs r.D p' := by
  let v := s.stroke p n
  let ν := fun t => (p t).2
  let q := fun t => (v.child r.a t, v.rate r.a ν t)
  have a := hc.good.child_reg hr.start
  refine Runs.congr (p := q) ?_ hr.raw (hc.step · ·)
  refine ⟨a.prod (hc.good.rate_reg hr.start hc.reg.snd), fun _ ht =>
    hc.good.child_det hr.start ht, fun t ht => ?_⟩
  have h : HasDerivAt (v.child r.a) (dirDerivWithin r.D 1 (v.child r.a) t) t :=
    (a.diff t ht).hasDerivWithinAt.hasDerivAt (hr.raw.mem_nhds ht)
  have ha : dirDerivWithin r.D 1 (s.stroke p n).F t = ν t :=
    (hc.deriv _ ht).hasDerivWithinAt.derivWithin (hr.raw.uniqueDiffOn _ ht)
  rw [hc.good.dirDerivWithin_child hr.start ht, Stroke.rate, ha] at h
  exact h

theorem update (ht : t ∈ r.D) :
    p' t = p t + gainFrame (p t) (s.T n t) (s.U r n t) := by
  rw [hc.step t ht, Stroke.rate, Stroke.child, Stroke.H,
    mul_add, mul_add, mul_one, mul_one, add_assoc]
  simp only [gainFrame, Shot.T, Shot.U, mul_vecMulVec]
  rfl

theorem strain_eq (hr : r.OK) (ht : t ∈ r.D) :
    A (p' t) - A (p t) = (p t).1 * s.T n t * (p t).1⁻¹ := by
  rw [hc.step t ht]
  simp only [A, hc.good.gradient hr.start ht, Shot.T, mul_vecMulVec, vecMulVec_mul,
    ← mulVec_transpose]
  exact add_sub_cancel_left ..

end Cast

/-! ## Leading formula in label coordinates -/

/-- Leading approximation to T. -/
def leading (s : Shot) (F : AsymptoticMatrix3) :=
  match s.beam with
  | none => 0
  | some f => bevel f F s.σ

lemma area_sq {F : AsymptoticMatrix3} (hd : F.det = 1) (hf : f.Valid) :
    area f F ⬝ᵥ area f F = (F *ᵥ f.d ⬝ᵥ F *ᵥ f.d) * (f.push F).xx := by
  have h := (hf.push hd).ky_ky
  rw [ky_area _ hd, smul_dotProduct, dotProduct_smul, smul_smul, hf.Ω_mul,
      one_smul, GramTriple.D_sq] at h
  exact h

lemma ratio {F : AsymptoticMatrix3} (hd : F.det = 1) (hf : f.Valid) :
    let R := f.push F
    reciprocal (area f F) • blade f F =
      R.shape.Q • (f.x - R.axial R.x • f.d) := by
  dsimp only
  have k := (hf.push hd).dd_pos.ne'
  change F *ᵥ f.d ⬝ᵥ F *ᵥ f.d ≠ 0 at k
  rw [reciprocal, area_sq hd hf, _root_.mul_inv_rev, blade,
    mul_smul, smul_sub, smul_smul, inv_mul_cancel₀ k, one_smul, smul_smul, ← div_eq_inv_mul]
  rfl

namespace Cast
variable (hc : Cast r p p' s n h c e flex) (hf : s.beam = some f)
include hc hf

lemma tilt : Tilt f r.b c := (hc.strong hf).1

lemma axis : Stroke.Axis f s.k s.g := (hc.strong hf).2

/-- Instantaneous part of T. -/
theorem nominal (ht : t ∈ r.D) :
    vecMulVec (react p s.k t *ᵥ s.g) s.k = leading s (p t).1 := by
  have hd := hc.det _ ht
  have h : react p s.k t *ᵥ s.g =
      (s.g ⬝ᵥ f.x) • reciprocal (area f (p t).1) • blade f (p t).1 := by
    rw [ratio hd (hc.tilt hf).valid]
    exact Stroke.Axis.instant_g (s := s.stroke p n) (t := t) (hc.axis hf) hd
  rw [h, smul_smul, (hc.axis hf).wave, smul_vecMulVec, vecMulVec_smul, smul_smul,
      mul_right_comm]
  simp [leading, bevel, Shot.σ, hf, Stroke.amp, (hc.tilt hf).hook]

end Cast

/-! ## Physical expression -/

/-- Conjugated increment. -/
def bump (s : Shot) (F : AsymptoticMatrix3) := F * leading s F * F⁻¹

lemma blade_image (f : GramTriple) (F : AsymptoticMatrix3) :
    F *ᵥ blade f F = area f F ⨯₃ (F *ᵥ f.d) := by
  rw [blade, area, cross_cross_eq_smul_sub_smul, mulVec_sub, mulVec_smul,
    mulVec_smul, dotProduct_comm (F *ᵥ f.x)]

def flick (a : 𝓡) (u v : AsymptoticVector3) :=
  vecMulVec ((a * reciprocal u) • (u ⨯₃ v)) u

theorem Cast.flick_eq (hc : Cast r p p' s n h c e flex)
    (hf : s.beam = some f) (ht : t ∈ r.D) :
    bump s (p t).1 =
      flick (f.Ω * s.σ) (area f (p t).1) ((p t).1 *ᵥ f.d) := by
  have hd := hc.det _ ht
  simp only [bump, leading, bevel, hf, flick]
  rw [mul_smul_comm, smul_mul_assoc, mul_vecMulVec, blade_image, vecMulVec_mul,
    (hc.tilt hf).hook, ← mulVec_transpose, ← (hc.tilt hf).valid.push_ky hd,
    ky_area _ hd, vecMulVec_smul, smul_vecMulVec, smul_smul, mul_comm _ f.Ω, mul_assoc]

lemma flick_scale (w a : 𝓡) (u v : AsymptoticVector3) :
    w • flick a u v = flick (w * a) u v := by
  rw [flick, flick, ← smul_vecMulVec, smul_smul, mul_assoc]

lemma flick_open {a : 𝓡} {u v : AsymptoticVector3}
    (hn : u ≠ 0) (h : u ⬝ᵥ v = 0)
    (hc : ∀ c : ℝ, 1 < c → |a| * clen v ≤ fixed c) :
    RankOneShear.Shear (flick a u v) := by
  refine ⟨_, _, rfl, ?_, ?_⟩
  · rw [smul_dotProduct, dotProduct_comm, dot_self_cross, smul_zero]
  rw [clen_smul, clen_cross u v h, abs_mul, reciprocal, ← sq_clen, abs_inv, abs_sq]
  have hp := clen_pos.mpr hn
  intro c k
  refine le_trans (le_of_eq ?_) (hc c k)
  field_simp

lemma price_flick {ε : ℝ} {u v : 𝓡 → AsymptoticVector3} (a : 𝓡)
    (he : ε ∈ Ico 0 1)
    (hu : TwinExact ε u) (hv : TwinExact ε v) (hn : u 0 ≠ 0) :
    TwinFare ε (fun z => flick a (u z) (v z)) (‖a‖ * ‖v 0‖) :=
  ((((TwinFare.const ..).mul (price_reciprocal he hu hn)).smul
    (hu.cross hv)).outer hu).mono (by trop [])

lemma Cast.calibrated {post : Prop} (hc : Cast r p p' s n h c e flex)
    (hf : s.beam = some f)
    (hs : s.Ready r p post) (d : Test r) :
    let g := ‖d.w‖ * (‖s.σ‖ * ‖(p d.t).1 *ᵥ f.d‖)
    g ≤ 1 ∧ (post → g ≤ r.η) ∧ RankOneShear.Shear (d.w • bump s (p d.t).1) := by
  obtain ⟨k, h⟩ := hs _ hf _ d.mem _ d.dir
  have v := (hc.tilt hf).valid
  dsimp only
  rw [← mul_assoc, ← GramTriple.push_d, ← GramTriple.norm_D, ← norm_mul, ← norm_mul]
  refine ⟨(norm_le_norm_of_abs_le_abs ((k _ one_lt_two).trans
    (le_abs_self _))).trans (norm_fixed_le _), h, ?_⟩
  rw [hc.flick_eq hf d.mem, flick_scale]
  refine flick_open (area_ne v (hc.det _ d.mem)) (by rw [dotProduct_comm]; exact dot_self_cross ..)
    (fun c k' => ?_)
  rw [mul_left_comm, abs_mul,
    show |f.Ω| = 1 by rcases sq_eq_one_iff.mp v with t | t <;> simp [t],
    one_mul, ← abs_of_nonneg (clen_nonneg _), ← abs_mul]
  exact k c k'

/-! ## Leading prices on time arcs -/

lemma rel_area (hf : f.Valid) {u} (ht : (p t).1.det = 1) (hu : (p u).1.det = 1) :
    area f (p u).1 = (rel p t u)⁻¹ᵀ *ᵥ area f (p t).1 := by
  rw [area_ky hf ht, area_ky hf hu, mulVec_smul, ← rel_dual ht]

lemma ArcTurn.by_action {y : 𝓡 → AsymptoticVector3} {P} {η} (h : ArcTurn 0 P η)
    (hy : ∀ z ∈ slit, y z = P z *ᵥ y 0) : TwinExact η y :=
  .mk (by simpa using h.action hy) h.error.nonneg h.small.le

lemma bridge_action {ε : ℝ} {M : AsymptoticMatrix3} (hm : ‖M - 1‖ ≤ ε) (he : ε ≤ 1)
    {x y} (hy : y = M *ᵥ x) :
    TwinExact ε (bridge x y) := by
  simp only [TwinExact, bridge_center]
  apply bridge_fee ⟨(norm_nonneg _).trans hm, he⟩ le_rfl
  rw [hy, show M *ᵥ x - x = (M - 1) *ᵥ x by simp [sub_mulVec]]
  exact norm_mulVec_le_of_le hm le_rfl

lemma Test.valuation (d : Test r) : r.η ∈ Ico 0 1 :=
  ⟨by trop [d.ok.error, d.ok.one_lt], d.ok.error_lt⟩

/-- For matrix T at any depth. -/
def pointUnit (b R : ℝ) (i j : Fin 3) := pointFee b R i * hookFee b j

namespace Cast
variable (hc : Cast r p p' s n h c e flex)
include hc

lemma bounds : 1 ≤ h ∧ h ≤ c ∧ (max c ‖s.σ‖)^1000000 < r.b ∧
    0 ≤ e ∧ e ≤ (r.b^10000)⁻¹ :=
  ⟨hc.one_le, hc.h_le, hc.gap, hc.en, hc.tiny⟩

lemma box (hr : r.OK) (ht : t ∈ r.D) :
    Shape (r.R t) (r.Y t) c c (p t).1 :=
  (hc.size _ ht).relax (by trop [hr.one_le _ ht]) (by trop [hc.bounds]) hc.h_le le_rfl

lemma v_wave (hf : s.beam = some f) : ‖s.v‖ * ‖s.k‖ ≤ r.b^5 := by
  have h := hc.tilt hf
  have m : ‖s.σ‖ = ‖s.v‖ * (r.b^3)⁻¹ * ‖s.k ⬝ᵥ f.y‖ := by
    simp [Shot.σ, hf, Stroke.amp, Shot.g, smul_dotProduct, asymptoticUnitVec, h.x]
  rw [(hc.axis hf).wave, GramTriple.ky, norm_smul, norm_smul, h.valid.norm_Ω]
  trop [norm_crossProduct_le f.d f.x, h.d_le, h.x_le, m, hc.bounds]

variable [Geo.SectorTheory]

lemma arcBill (d : Test r) :
    ArcBill r.b d.R 1 (fun z => (p (d.τ z)).1) c := by
  have g := hc.film d
  intro i
  apply TwinFare.of_fare
  unfold colFee liftCost
  split
  · subst i; exact g.ver
  · apply (g.hor i ‹_›).mono
    trop [d.depth, hc.bounds]

lemma arcBill_rate (d : Test r) :
    ArcBill r.b d.R 1 (fun z => (p (d.τ z)).2) (c^2) :=
  fun i => .of_fare (by
    rw [colFee, sq, mul_assoc, mul_div_assoc]
    exact (hc.day d).rate (d.det hc.toRuns) ((hc.arcBill d i).fare))

lemma lot (d : Test r) (hf : s.beam = some f) :
    TiltedPathEstimates (fullChart r.b d.R c) 1 (fun _ => f) (fun z => (p (d.τ z)).1) :=
  (hc.arcBill d).lot
    ⟨fullChart_ok d.depth (by trop [hc.bounds]) (by trop [hc.bounds]), hc.tilt hf,
      by simpa using hc.det _ d.mem, by simpa using hc.box d.ok d.mem⟩
    (.const (hc.tilt hf))

/-- Over the whole arc a strong tilt has relative stability,
including for its potentially small area. -/
lemma steady (d : Test r) (hf : s.beam = some f) :
    TwinExact r.η (fun z => area f (p (d.τ z)).1) ∧
    TwinExact r.η (fun z => (p (d.τ z)).1 *ᵥ f.d) := by
  have h := (hc.film d).turn d.ok (hc.room (by simp [hf]))
  have hd := d.det hc.toRuns
  have h0 := hd 0 zero_mem_slit
  have k := h.dual (fun z hz => rel_det h0 (hd z hz))
  rw [transpose_zero, neg_zero] at k
  exact ⟨k.by_action fun z hz => rel_area (hc.tilt hf).valid h0 (hd z hz),
    h.by_action fun _ _ => rel_vec h0⟩

lemma bump_fee (d : Test r) (hf : s.beam = some f) :
    TwinFare r.η (fun z => bump s (p (d.τ z)).1) (‖s.σ‖ * ‖(p d.t).1 *ᵥ f.d‖) := by
  have v := (hc.tilt hf).valid
  obtain ⟨a, b⟩ := hc.steady d hf
  have k := price_flick (f.Ω * s.σ) d.valuation a b (by
    simpa using area_ne v (hc.det _ d.mem))
  simp only [norm_mul, v.norm_Ω, one_mul, Test.center] at k
  exact k.congr fun _ hz => hc.flick_eq hf (d.move _ hz)

lemma arm_size (d : Test r) (hf : s.beam = some f) :
    ‖(p d.t).1 *ᵥ f.d‖ ≤ c^2 / d.R := by
  simpa [GramTriple.push_d] using (hc.lot d hf).d.center

lemma leading_fee (d : Test r) (i j) :
    Fare (fun z => leading s (p (d.τ z)).1 i j)
      (c^40 * ‖s.σ‖ * pointUnit r.b d.R i j) := by
  cases hf : s.beam with
  | none =>
    simp [leading, Shot.σ, hf]
    exact LineExtensionBound.zero _
  | some f =>
    simp only [leading, hf]
    rw [pointUnit, ← mul_assoc]
    exact ((hc.lot d hf).price (TwinFare.const ..) zero_le_one d.valuation
      (by trop [hc.bounds, d.ok.error_lt, d.ok.error]) (hc.steady d hf).1 i j).fare

/-! ## Residual -/

/-- Point unit price on residual, in fact at a coarse rate. -/
lemma error_fee (d : Test r) (i j) :
    Fare (fun z => s.T n (d.τ z) i j - leading s (p (d.τ z)).1 i j)
      (e * r.b^30 * bare r d.t i) := by
  obtain ⟨a, b⟩ := hc.coarse d
  have pos := d.ok.bare_pos d.mem i
  have k := norm_le_pi_norm s.k j
  cases hf : s.beam with
  | none =>
    simp only [leading, hf, Matrix.zero_apply, sub_zero]
    exact ((a i).mul (.const ..)).mono (by trop [hc.weak hf, pos, k, hc.bounds])
  | some f =>
    refine (((b i).mul (.const _ (s.k j))).mono
      (by trop [hc.v_wave hf, pos, k, hc.bounds])).congr ?_
    intro z hz
    simp [← hc.nominal hf (d.move z hz), Shot.T, vecMulVec_apply, sub_mul]

lemma entry_error (d : Test r) (i j) :
    Fare (fun z => s.T n (d.τ z) i j - leading s (p (d.τ z)).1 i j)
      (e * r.b^40 * pointUnit r.b d.R i j) :=
  (hc.error_fee d i j).mono (by
    unfold bare liftCost pointUnit pointFee hookFee
    split <;> split <;> trop [d.depth, hc.bounds])

lemma T_rest (hr : r.OK) (ht : t ∈ r.D) (i j) :
    ‖s.T n t i j - leading s (p t).1 i j‖ ≤ e * r.b^40 * pointUnit r.b (r.R t) i j := by
  simpa [River.OK.point] using (hc.entry_error (hr.point _ ht) i j).bound zero_mem_slit

lemma strain_error (d : Test r) :
    Fare (fun z => A (p' (d.τ z)) - A (p (d.τ z)) - bump s (p (d.τ z)).1)
      (e * r.b^40 / d.R) := by
  let F z := (p (d.τ z)).1
  let E z := s.T n (d.τ z) - leading s (F z)
  have a : Fare (fun z => F z * E z) (e * r.b^31 / d.R^2) := by
    apply LineExtensionBound.of_asymptoticUnitVec
    intro j
    simp only [asymptoticUnitVec, mulVec_single_one]
    exact fare_columns (fun i => (hc.arcBill d i).fare) (fun i => hc.error_fee d i j) (fun i => by
      unfold bare
      trop [d.depth, d.cost i, hc.bounds])
  have b : Fare (fun z => (F z)⁻¹ᵀ) (d.R * r.b^4) :=
    LineExtensionBound.of_asymptoticUnitVec fun i => (hc.row hc.le_b d i).mono
      (by trop [d.ok.one_lt, d.depth, d.cost i])
  refine ((a.matMul b.transpose).mono (by trop [d.depth, hc.bounds])).congr ?_
  intro z hz
  simp [hc.strain_eq d.ok (d.move z hz), E, F, bump, mul_sub, sub_mul]

/-! ## Propagation of strain and sector -/

lemma signal_fee (d : Test r) :
    Fare (fun z => A (p' (d.τ z)) - A (p (d.τ z))) (signal r.b s c e / d.R) := by
  have k : Fare (fun z => bump s (p (d.τ z)).1) (‖s.σ‖ * (c^2 / d.R)) := by
    cases hf : s.beam with
    | none =>
      simp [bump, leading, Shot.σ, hf]
      exact LineExtensionBound.zero _
    | some f =>
      exact (hc.bump_fee d hf).fare.mono
        (mul_le_mul_of_nonneg_left (hc.arm_size d hf) (norm_nonneg _))
  simpa using ((hc.strain_error d).add k).mono
    (show _ ≤ signal r.b s c e / d.R by trop [d.depth, hc.bounds])

lemma strain_fee (d : Test r) :
    Fare (fun z => A (p' (d.τ z))) (tax s c) := by
  simpa [Test.path] using ((hc.signal_fee d).add (hc.day d).strain).mono
    (show _ ≤ tax s c by trop [d.depth, hc.bounds])

theorem sector (d : Test r) {post : Prop} (hs : s.Ready r p post) (he : post → flex) :
    ∃ J, RankOneShear.Shear J ∧ (post → J = 0) ∧ Fare (fun z => d.w • A (p' (d.τ z)) - J) r.η := by
  obtain ⟨J, hj, hj', h0⟩ := (hc.day d).sector
  have m := ((LineExtensionBound.const solo d.w).smul (hc.strain_error d)).mono
    (show _ ≤ r.η by trop [hc.bounds, d.depth, d.span, d.ok.error])
  simp only [Test.path] at h0
  have exp : Fare (fun z => d.w • A (p' (d.τ z)) - d.w • bump s (p (d.τ z)).1 - J) r.η :=
    (m.add_same h0).congr (by
      intro z _
      dsimp only
      rw [smul_sub, smul_sub, sub_right_comm _ (d.w • A (p _)), sub_add_sub_cancel])
  cases hf : s.beam with
  | none => exact ⟨J, hj, hj' ∘ he, by simpa [bump, leading, hf] using exp⟩
  | some f =>
    simp only [hj' (hc.room (by simp [hf])), sub_zero] at exp
    obtain ⟨g, gp, op⟩ := hc.calibrated hf hs d
    have b := (TwinFare.const _ d.w).smul (hc.bump_fee d hf)
    by_cases hp : post
    · exact ⟨0, .zero, fun _ => rfl, by simpa using exp.add_same (b.fare.mono (gp hp))⟩
    · have u := (b.diff d.valuation.1).mono (mul_le_of_le_one_right d.valuation.1 g)
      exact ⟨_, op, fun h => (hp h).elim, by simpa using exp.add_same u⟩

/-! ## Drift on short time intervals

As on the arcs, relative stability is the key. Here we interpolate:
`price_flick` works unchanged. -/

lemma drift_bump (hr : r.OK) (ht : t ∈ r.D) {u} (hu : u ∈ r.D)
    (gap : ‖u - t‖ * c < 1) :
    ‖bump s (p u).1 - bump s (p t).1‖ ≤ c^1000 * ‖s.σ‖ * ‖u - t‖ := by
  cases hf : s.beam with
  | none => simp [bump, leading, Shot.σ, hf]
  | some f =>
    have v := (hc.tilt hf).valid
    have det := hc.det _ ht
    have seg := hr.convex.uIcc_subset ht hu
    have str (a) (ha : a ∈ uIcc t u) : ‖A (p a)‖ ≤ c := by
      simpa [River.OK.point] using (hc.day (hr.point a (seg ha))).strain.bound zero_mem_slit
    have va := bridge_action (rel_short_dual hc.toRuns seg str gap) gap.le
      (rel_area v det (hc.det _ hu))
    have vb := bridge_action (rel_short_error hc.toRuns seg str gap) gap.le
      (rel_vec (x := f.d) det)
    have pos : 0 ≤ ‖u - t‖ * c := by trop [hc.bounds]
    have a := duo_gap (price_flick (f.Ω * s.σ) ⟨pos, gap⟩ va vb (by simpa using area_ne v det)) pos
    simp only [bridge_center, bridge_half, norm_mul, v.norm_Ω] at a
    rw [hc.flick_eq hf ht, hc.flick_eq hf hu]
    apply a.trans
    have ax : ‖(p t).1 *ᵥ f.d‖ ≤ c^2 / r.R t := hc.arm_size (hr.point _ ht) hf
    trop [ax, hc.bounds, hr.one_le _ ht]

theorem drift (hr : r.OK) (t) (ht : t ∈ r.D) (u) (hu : u ∈ r.D)
    (gap : c * ‖u - t‖ < 1) :
    ‖(A (p' u) - A (p u)) - (A (p' t) - A (p t))‖ ≤
      max (c^1000 * ‖s.σ‖ * ‖u - t‖) (e * r.b^5000) := by
  rw [mul_comm] at gap
  have err (a) (ha : a ∈ r.D) :
      ‖A (p' a) - A (p a) - bump s (p a).1‖ ≤ e * r.b^40 / r.R a := by
    simpa [River.OK.point] using (hc.strain_error (hr.point a ha)).bound zero_mem_slit
  refine um_trans' (um_trans ((err u hu).trans ?_)
    ((hc.drift_bump hr ht hu gap).trans (le_max_left ..))) ((err t ht).trans ?_) <;>
    trop [hr.one_le _ ht, hr.one_le _ hu, hc.bounds]

end Cast
end Instantaneous

/-! ## Integrated price arithmetic -/

def spread (b R : ℝ) (i : Fin 3) :=
  if i = 2 then min b⁻¹ (b^(2.75 : ℝ) / rise (b^2) R) else b^2

/-- Units also for the primitive U. -/
def priceUnit (b R : ℝ) (i j : Fin 3) := spread b R i * hookFee b j

/-- Extra gain relative to these units at great depth. -/
def rebate (b R : ℝ) := if b^100 < R then (b^10)⁻¹ else 1

section
omit [Scale]
variable {b R S : ℝ} (hb : 1 ≤ b) (hr : 1 ≤ R)
include hb

lemma rebate_ok (R : ℝ) : 0 < rebate b R ∧ rebate b R ≤ 1 := by
  unfold rebate; split <;> constructor <;> trop

include hr

lemma point_pos (i j) : 0 < pointUnit b R i j :=
  mul_pos (fees_pos hb hr i j).1 (fees_pos hb hr i j).2

lemma price_size (i j) : 0 < priceUnit b R i j ∧ priceUnit b R i j ≤ b^2 := by
  unfold priceUnit spread hookFee
  split <;> split <;> constructor <;> trop

/-- From any earlier depth to current depth. -/
lemma price_prefix (hs : 1 ≤ S) (h : b^5 < R^4 → R ≤ S) (i j) :
    rebate b S ≤ rebate b R ∧ pointUnit b S i j ≤ rebate b S * priceUnit b R i j := by
  have k : R ≤ max (b^(1.25 : ℝ)) S := by
    rcases lt_or_ge (b^5) (R^4) with g | g
    · exact (h g).trans (le_max_right ..)
    · trop [g, hb, hr]
  constructor
  · unfold rebate; split <;> split <;> trop
  · rw [priceUnit, pointUnit, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (fees_pos hb hr i j).2.le
    unfold spread pointFee rebate
    split <;> split <;> trop

end

abbrev force (b : ℝ) (s : Shot) (c e : ℝ) := max (c^40 * ‖s.σ‖) (e * b^40)

def TicketFee (b R ε D : ℝ) (F : 𝓡 → AsymptoticMatrix3) :=
  ∀ i j, TwinFare ε (fun z => F z i j) (D * priceUnit b R i j)

section
variable {b R ε c D : ℝ}

/-- Gain versus the entering column prices (horizontal columns). -/
abbrev gainFee (b R C : ℝ) (j : Fin 3) :=
  colFee b R C j * (if j = 2 then 1 else b^(-0.25 : ℝ))

/-- Change in the frames. Holds on arcs and at TwinFare prices
(for comparing a pair by interpolation). -/
lemma gain_fee {p : Path} {T U}
    (hb : 1 ≤ b) (hr : 1 ≤ R) (hc : 1 ≤ c) (hd : 0 ≤ D)
    (hp : ArcBill b R ε (fun z => (p z).1) c)
    (hq : ArcBill b R ε (fun z => (p z).2) (c^2))
    (ht : TicketFee b R ε D T) (hu : TicketFee b R ε D U)
    (j) :
    TwinFare ε (fun z => (gainFrame (p z) (T z) (U z)).1 *ᵥ asymptoticUnitVec j)
      (gainFee b R (D * c^2) j) ∧
    TwinFare ε (fun z => (gainFrame (p z) (T z) (U z)).2 *ᵥ asymptoticUnitVec j)
      (gainFee b R (D * c^2) j) := by
  have unit {F V k} (hf : ArcBill b R ε F k) (hk : 1 ≤ k ∧ k ≤ c^2) (hv : TicketFee b R ε D V) :
      TwinFare ε (fun z => (F z * V z) *ᵥ asymptoticUnitVec j) (gainFee b R (D * c^2) j) := by
    simp only [asymptoticUnitVec, mulVec_single_one]
    refine twin_columns hf (fun i => hv i j) fun i => ?_
    unfold priceUnit hookFee spread gainFee colFee liftCost
    split <;> split <;> trop [hb, hr, hc, hd, hk]

  have a {V} := unit (V := V) hp ⟨hc, by trop [hc]⟩
  simp only [gainFrame, add_mulVec]
  exact ⟨a hu, ((unit hq ⟨one_le_pow₀ hc, le_rfl⟩ hu).add (a ht)).mono (max_self _).le⟩

end

/-- Stability of the geometry, under a bill-sized change
with small horizontal fee coefficient `g`. -/
lemma Shape.adjust {R Y h c C g : ℝ} {F G : AsymptoticMatrix3} (hf : Shape R Y h c F)
    (hb : Bill R Y g C (G - F)) (hr : 0 < R) (hy : 0 < Y) (hh : 1 ≤ h) (hc : c ≤ C)
    (small : g * h^2 < 1) :
    Shape R Y h C G := by
  have hor (i) (hi : i ≠ 2) : ‖G *ᵥ asymptoticUnitVec i‖ ≤ h / R := by
    have k := hb.hor i hi
    rw [sub_mulVec] at k
    trop [hf.hor i hi, k, hh, hr, small]
  have ver : ‖G *ᵥ asymptoticUnitVec 2‖ ≤ C * Y / R := by
    have k := hb.ver
    rw [sub_mulVec] at k
    have m := hf.ver.trans (by gcongr : _ ≤ C * Y / R)
    trop [m, k]
  refine ⟨⟨hor, ver⟩, ?_⟩
  have d (i) (hi : i ≠ 2) := hb.hor i hi
  simp only [sub_mulVec] at d
  have k := norm_cross_sub_cross_le (G *ᵥ asymptoticUnitVec 0)
    (G *ᵥ asymptoticUnitVec 1) (F *ᵥ asymptoticUnitVec 0) (F *ᵥ asymptoticUnitVec 1)
  trop [k, hf.wedge, hf.hor 0 (by decide), hor 1 (by decide),
    d 0 (by decide), d 1 (by decide), hh, hr, small]

variable {r : River} {p p' : Path} {s : Shot} {n : 𝓡 → AsymptoticVector3}
variable {h c e : ℝ} {flex : Prop} {t : 𝓡}

lemma River.OK.prefix_price (hr : r.OK) (ht : t ∈ r.D) {a} (ha : a ∈ Set.uIcc r.a t) (i j) :
    rebate r.b (r.R a) ≤ rebate r.b (r.R t) ∧
    pointUnit r.b (r.R a) i j ≤ rebate r.b (r.R a) * priceUnit r.b (r.R t) i j :=
  price_prefix hr.one_lt.le (hr.one_le _ ht) (hr.one_le _ (hr.uIcc ht ha))
    (fun g => hr.deep _ ht g _ ha) i j

/-! ## Single costs -/

namespace Cast
variable (hc : Cast r p p' s n h c e flex)
include hc

lemma T_ni (i j) : NearlyInternalOn (fun t => s.T n t i j) r.D :=
  (hc.ni.apply i).mul (.const _)

lemma U_eq (hr : r.OK) (ht : t ∈ r.D) (i j) :
    s.U r n t i j = intervalIntegral r.a t (fun z => s.T n z i j) := by
  have h := hc.ni.mono (hr.uIcc ht)
  simpa [smul_eq_mul, Shot.T, Shot.U, ← intervalIntegral_eval h,
    vecMulVec_apply, mul_comm (s.k j)] using
    (intervalIntegral_smul (h.apply i) (s.k j)).symm

variable [Geo.SectorTheory]

lemma T_fare (d : Test r) (i j) :
    Fare (fun z => s.T n (d.τ z) i j) (force r.b s c e * pointUnit r.b d.R i j) := by
  rw [force, max_mul_of_nonneg _ _ (point_pos d.ok.one_lt.le d.depth i j).le, max_comm]
  simpa using (hc.entry_error d i j).add (hc.leading_fee d i j)

lemma T_price (hr : r.OK) (ht : t ∈ r.D) (i j) :
    ‖s.T n t i j‖ ≤ force r.b s c e * pointUnit r.b (r.R t) i j := by
  simpa [River.OK.point] using (hc.T_fare (hr.point _ ht) i j).bound zero_mem_slit

/-- Pay for T and U in the integrated units. -/
theorem ticket (d : Test r) :
    let D := force r.b s c e * rebate r.b d.R
    TicketFee r.b d.R 1 D (fun z => s.T n (d.τ z)) ∧
    TicketFee r.b d.R 1 D (fun z => s.U r n (d.τ z)) := by
  intro D
  have cst {a} (ha : a ∈ uIcc r.a d.t) (i j) :
      force r.b s c e * pointUnit r.b (r.R a) i j ≤ D * priceUnit r.b d.R i j := by
    obtain ⟨h, k⟩ := d.ok.prefix_price d.mem ha i j
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (k.trans (mul_le_mul_of_nonneg_right h
      (price_size d.ok.one_lt.le d.depth i j).1.le)) (by trop [hc.bounds])
  have g (i j) := (hc.T_fare d i j).mono (cst right_mem_uIcc i j)
  refine ⟨fun i j => .of_fare (g i j), fun i j => .of_fare ?_⟩
  have m := d.fare_intervalIntegral (hc.T_ni i j) (g i j)
    (fun _ ha => (hc.T_price d.ok (d.ok.uIcc d.mem ha) i j).trans (cst ha i j))
  exact m.congr (fun _ hz => hc.U_eq d.ok (d.move _ hz) i j)

lemma minor (d : Test r) :
    Fare (fun z => s.T n (d.τ z)) (splash r.b s e) ∧
    Fare (fun z => s.U r n (d.τ z)) (splash r.b s e) ∧
    Fare (fun z => s.T n (d.τ z) 2 2) (tax s c * d.R^2 / r.b^3) := by
  have cst : force r.b s c e * r.b^2 ≤ splash r.b s e := by
    cases hf : s.beam with
    | some => simp [splash, hf]; trop [hc.bounds]
    | none =>
      have z : ‖s.σ‖ = 0 := by simp [Shot.σ, hf]
      simp [splash, hf]; trop [hc.bounds, z]
  have pos : 0 ≤ splash r.b s e := by trop [cst, hc.bounds]
  have all {F} (hf : TicketFee r.b d.R 1 (force r.b s c e * rebate r.b d.R) F) :
      Fare F (splash r.b s e) := by
    refine LineExtensionBound.of_entry pos fun i j => (hf i j).fare.mono ?_
    trop [hc.bounds, cst, price_size d.ok.one_lt.le d.depth i j, rebate_ok d.ok.one_lt.le d.R]
  obtain ⟨a, b⟩ := hc.ticket d
  refine ⟨all a, all b, (hc.T_fare d 2 2).mono ?_⟩
  simp [pointUnit, pointFee, hookFee]
  trop [hc.bounds, d.depth]

lemma gain (d : Test r) (j) :
    let C := gainFee r.b d.R (tax s c * rebate r.b d.R) j
    Fare (fun z => ((p' (d.τ z)).1 - (p (d.τ z)).1) *ᵥ asymptoticUnitVec j) C ∧
    Fare (fun z => ((p' (d.τ z)).2 - (p (d.τ z)).2) *ᵥ asymptoticUnitVec j) C := by
  obtain ⟨a, b⟩ := hc.ticket d
  have k := rebate_ok d.ok.one_lt.le d.R
  obtain ⟨f, g⟩ := gain_fee (p := fun z => p (d.τ z)) d.ok.one_lt.le d.depth
    (by trop [hc.bounds]) (by trop [hc.bounds, k]) (hc.arcBill d) (hc.arcBill_rate d) a b j
  intro C
  have m : gainFee r.b d.R (force r.b s c e * rebate r.b d.R * c^2) j ≤ C := by
    unfold C gainFee colFee liftCost
    split <;> trop [hc.bounds, k, d.depth]
  refine ⟨(f.fare.mono m).congr ?_, (g.fare.mono m).congr ?_⟩ <;>
    exact fun z hz => by simp [hc.update (d.move z hz)]

lemma gain_bill (hr : r.OK) (ht : t ∈ r.D) :
    let C := tax s c * rebate r.b (r.R t)
    Bill (r.R t) (r.Y t) (C * r.b^(-0.25 : ℝ)) C ((p' t).1 - (p t).1) := by
  intro C
  have g (j) : ‖((p' t).1 - (p t).1) *ᵥ asymptoticUnitVec j‖ ≤ gainFee r.b (r.R t) C j := by
    simpa [River.OK.point] using (hc.gain (hr.point _ ht) j).1.bound zero_mem_slit
  constructor
  · intro j hj
    simpa [gainFee, colFee, liftCost, hj, div_mul_eq_mul_div] using g j
  · simpa [gainFee, colFee, liftCost] using g 2

lemma size_out (hr : r.OK) (t) (ht : t ∈ r.D) :
    Shape (r.R t) (r.Y t) h (tax s c) (p' t).1 := by
  have depth := hr.one_le _ ht
  have k := rebate_ok hr.one_lt.le (r.R t)
  refine (hc.size _ ht).adjust ((hc.gain_bill hr ht).relax (by trop) le_rfl ?_)
    (by trop) (by trop) hc.one_le (by trop [hc.bounds]) (by trop [hc.bounds, k])
  trop [depth, hc.bounds, k]

lemma day_out {post : Prop} (hs : s.Ready r p post) (he : post → flex) (d : Test r) :
    DayWear (d.path p') d.w d.R h (tax s c) r.η post := by
  have old := hc.day d
  refine ⟨⟨?_, hc.strain_fee d⟩, fun i hi => ?_, hc.sector d hs he⟩
  · have f := old.filed.loan
    exact (f.add (f.matMul (hc.minor d).2.1)).filed.congr fun z hz => by
      simp [Test.path, hc.update (d.move z hz), gainFrame]
  · have m := (hc.gain d i).2.mono (show _ ≤ h / d.R by
      simp [gainFee, colFee, liftCost, hi]
      trop [d.depth, hc.bounds, rebate_ok d.ok.one_lt.le d.R])
    simpa [Test.path, sub_mulVec] using m.add_same (old.horizontal i hi)

lemma deep (hr : r.OK) (t) (ht : t ∈ r.D) (high : r.b^100 < r.R t) :
    ‖(p' t).1 * (p t).1⁻¹ - 1‖ ≤ r.b⁻¹ := by
  have d := hr.one_le _ ht
  have m := hc.gain_bill hr ht
  simp only [rebate, ite_eq_left high] at m
  have k := Crate.relative hr.one_lt.le d (hc.box hr ht).toBill (hc.det _ ht)
    (by trop [hc.bounds]) (m.relax (by trop) (by trop [hc.bounds]) le_rfl) (by trop [hc.bounds])
  rw [sub_mul, mul_inv_of_det_one (hc.det _ ht)] at k
  exact k.trans (by trop [hc.bounds])

theorem out (hr : r.OK) {post : Prop} (hs : s.Ready r p post) (he : post → flex) :
    Wear r p' h (tax s c) post ∧ Kick r p p' s n c e :=
  ⟨⟨hc.runs hr, hc.one_le, by trop [hc.bounds], hc.size_out hr,
      fun t ht w hw => hc.day_out hs he ⟨hr, t, ht, w, hw⟩⟩,
    fun t ht w hw =>
      let d : Test r := ⟨hr, t, ht, w, hw⟩
      ⟨hc.signal_fee d, hc.minor d⟩,
    hc.drift hr, hc.deep hr⟩

end Cast

/-! ## Pair costs -/

lemma ArcBill.diff {b R ε C : ℝ} {F} (he : 0 ≤ ε) (hf : ArcBill b R ε F C) :
    Bill R (rise (b^2) R) (C * ε) (C * ε) (F 2⁻¹ - F 0) :=
  bill_col.mpr fun i => by
    rw [sub_mulVec, colFee, mul_comm C ε, mul_assoc, mul_div_assoc]
    exact duo_gap (hf i) he

structure Twins (r : River) (p p' q q' : Path) (s u : Shot) (n m : 𝓡 → AsymptoticVector3)
    (h c e : ℝ) (flex : Prop) (ε : ℝ) : Prop where
  ok : r.OK
  fst : Cast r p p' s n h c e flex
  snd : Cast r q q' u m h c e flex
  lo : (r.b^3)⁻¹ ≤ ε
  hi : ε ≤ 1
  near : s.Near u ε
  around : ∀ t ∈ r.D, r.R t ≤ r.b^100 → Close (r.R t) (r.Y t) ε (p t) (q t)

variable [Geo.SectorTheory]

variable {q q' : Path} {u : Shot} {m : 𝓡 → AsymptoticVector3} {ε : ℝ}

namespace Twins
variable (z : Twins r p p' q q' s u n m h c e flex ε)
include z

abbrev P (_ : Twins r p p' q q' s u n m h c e flex ε) := max (max c ‖s.σ‖) (max c ‖u.σ‖)

section
omit [Geo.SectorTheory]
lemma interval : ε ∈ Icc 0 1 := ⟨by trop [z.ok.one_lt, z.lo], z.hi⟩

lemma bounds : 1 ≤ c ∧ 0 ≤ e ∧ e ≤ (r.b^10000)⁻¹ ∧ z.P^1000000 < r.b ∧
    (r.b^3)⁻¹ ≤ ε ∧ ε ≤ 1 :=
  ⟨z.fst.one_le.trans z.fst.h_le, z.fst.en, z.fst.tiny,
    by trop [z.fst.bounds, z.snd.gap], z.lo, z.hi⟩
end

/-- Compare at the same point (any depth). -/
lemma T_close (ht : t ∈ r.D) (hc : Close (r.R t) (r.Y t) ε (p t) (q t)) (i j) :
    ‖u.T m t i j - s.T n t i j‖ ≤ ε * z.P^500 * pointUnit r.b (r.R t) i j := by
  have depth := z.ok.one_le _ ht
  have pos := point_pos z.ok.one_lt.le depth i j
  have a := z.fst.T_price z.ok ht i j
  have b := z.snd.T_price z.ok ht i j
  rcases le_or_gt 1 (ε * c^8) with high | low
  · trop [a, b, high, z.bounds, pos]
  rcases z.near with faint | ⟨hs, f, g, hf, hg, hm, hx⟩
  · trop [a, b, faint, z.bounds, pos]
  have k := lot_bridge depth z.bounds.1 (by trop [z.bounds]) (z.fst.tilt hf) (z.snd.tilt hg)
    (z.fst.box z.ok ht) (z.fst.det _ ht) z.interval hm hx hc.frame

  have mσ : TwinFare ε (bridge s.σ u.σ) z.P :=
    bridge_fee z.interval ((le_max_right ..).trans (le_max_left ..)) (by trop [hs, z.bounds])
  have v : ‖leading u (q t).1 i j - leading s (p t).1 i j‖ ≤
      ε * (c^40 * z.P * pointUnit r.b (r.R t) i j) := by
    simpa [leading, hf, hg, pointUnit, mul_assoc] using
      duo_gap (k.price mσ z.interval.1 ⟨by trop [z.bounds], low⟩ le_rfl
        (k.quiet z.interval.1 low) i j) z.interval.1
  refine um_trans ((z.snd.T_rest z.ok ht i j).trans ?_)
    (um_trans' (v.trans ?_) ((z.fst.T_rest z.ok ht i j).trans ?_)) <;> trop [pos, z.bounds]

/-- Compare at any prefix point, paying in current *integrated*
units. No closeness assumption needed at great depth. -/
lemma T_path (ht : t ∈ r.D) {a} (ha : a ∈ uIcc r.a t) (i j) :
    ‖u.T m a i j - s.T n a i j‖ ≤ ε * (z.P^500 * priceUnit r.b (r.R t) i j) := by
  have h := z.ok.uIcc ht ha
  have k := (z.ok.prefix_price ht ha i j).2
  have pp := point_pos z.ok.one_lt.le (z.ok.one_le _ h) i j
  have pq := price_size z.ok.one_lt.le (z.ok.one_le _ ht) i j
  rcases lt_or_ge (r.b^100) (r.R a) with g | g
  · rw [rebate, ite_eq_left g] at k
    trop [z.fst.T_price z.ok h i j, z.snd.T_price z.ok h i j, pp, pq, k, z.bounds]
  · rw [rebate, ite_eq_right (not_lt_of_ge g)] at k
    trop [z.T_close h (z.around _ h g) i j, pp, pq, k, z.bounds]

lemma U_close (ht : t ∈ r.D) (i j) :
    ‖u.U r m t i j - s.U r n t i j‖ ≤ ε * (z.P^500 * priceUnit r.b (r.R t) i j) := by
  have a := (z.fst.T_ni i j).mono (z.ok.uIcc ht)
  have b := (z.snd.T_ni i j).mono (z.ok.uIcc ht)
  rw [z.fst.U_eq z.ok ht, z.snd.U_eq z.ok ht, ← intervalIntegral_sub b a]
  apply (norm_intervalIntegral_le (b.sub a) (fun _ ha => z.T_path ht ha i j)).trans
  trop [z.ok.diameter _ z.ok.start _ ht, price_size z.ok.one_lt.le (z.ok.one_le _ ht) i j, z.bounds]

/-- Interpolate both pairs T and U at the right prices,
so we can use exactly the same gain formula as for individual shots. -/
theorem ticket (ht : t ∈ r.D) :
    TicketFee r.b (r.R t) ε (z.P^500) (bridge (s.T n t) (u.T m t)) ∧
    TicketFee r.b (r.R t) ε (z.P^500) (bridge (s.U r n t) (u.U r m t)) := by
  have cst (i j) :
      force r.b s c e * rebate r.b (r.R t) * priceUnit r.b (r.R t) i j ≤
        z.P^500 * priceUnit r.b (r.R t) i j := by
    trop [rebate_ok z.ok.one_lt.le (r.R t),
      price_size z.ok.one_lt.le (z.ok.one_le _ ht) i j, z.bounds]
  obtain ⟨a, b⟩ := z.fst.ticket (z.ok.point _ ht)
  constructor
  · exact fun i j => bridge_fee z.interval
      (by simpa [River.OK.point] using (a i j).center.trans (cst i j))
      (z.T_path ht right_mem_uIcc i j)
  · exact fun i j => bridge_fee z.interval
      (by simpa [River.OK.point] using (b i j).center.trans (cst i j)) (z.U_close ht i j)

/-- The pair estimate. -/
theorem out (ht : t ∈ r.D) (hc : Close (r.R t) (r.Y t) ε (p t) (q t)) :
    let δ := max (tax s c) (tax u c) * ε
    Close (r.R t) (r.Y t) δ (p' t) (q' t) ∧
    ‖s.U r n t 2 2 - u.U r m t 2 2‖ ≤ δ / r.b := by
  have hc' := z.bounds.1
  have depth := z.ok.one_le _ ht
  constructor
  case right =>
    rw [norm_sub_rev]
    apply (z.U_close ht 2 2).trans
    simp [priceUnit, spread, hookFee]
    trop [depth, z.bounds]
  let v := bridge (p t) (q t)
  have f : ArcBill r.b (r.R t) ε (fun x => (v x).1) c :=
    bridge_arcBill z.interval hc' depth (z.fst.box z.ok ht).toBill hc.frame
  have g : ArcBill r.b (r.R t) ε (fun x => (v x).2) (c^2) :=
    bridge_arcBill z.interval (one_le_pow₀ hc') depth (bill_col.mpr fun i => by
      simpa [River.OK.point] using (z.fst.arcBill_rate (z.ok.point _ ht) i).center) hc.rate
  obtain ⟨a, b⟩ := z.ticket ht
  have fee := gain_fee (p := v) z.ok.one_lt.le depth hc' (by trop [z.bounds]) f g a b

  let y x := v x + gainFrame (v x)
    (bridge (s.T n t) (u.T m t) x) (bridge (s.U r n t) (u.U r m t) x)
  have a : y 0 = p' t := by simp [y, v, z.fst.update ht]
  have b : y 2⁻¹ = q' t := by simp [y, v, z.snd.update ht]
  rw [← a, ← b]
  let C := max (tax s c) (tax u c)
  have cost {k} (hk : 1 ≤ k ∧ k ≤ c^2) (i) :
      max (colFee r.b (r.R t) k i) (gainFee r.b (r.R t) (z.P^500 * c^2) i)
        ≤ colFee r.b (r.R t) C i := by
    unfold gainFee colFee C
    split <;> trop [depth, z.bounds, hk, fee_range (b := r.b) depth i]
  refine ⟨ArcBill.diff (F := fun x => (y x).1) z.interval.1 (fun i => ?_),
          ArcBill.diff (F := fun x => (y x).2) z.interval.1 (fun i => ?_)⟩
  · simpa [y, add_mulVec] using ((f i).add (fee i).1).mono (cost ⟨hc', by trop [hc']⟩ i)
  · simpa [y, add_mulVec] using ((g i).add (fee i).2).mono (cost ⟨one_le_pow₀ hc', le_rfl⟩ i)

end Twins
end

public theorem stepAPI [Geo.SectorTheory] : StepAPI where
  openWear := Seed.openWear
  film hr hp t ht w hw := hp.film ⟨hr, t, ht, w, hw⟩
  step hr hc := hc.out hr
  pair hr hp hq lo hi near around _ ht :=
    Twins.out ⟨hr, hp, hq, lo, hi, near, around⟩ ht

end PressureFeedback.LeadingFrame

end

end OAI.MathematicalPhysics.NavierStokes
