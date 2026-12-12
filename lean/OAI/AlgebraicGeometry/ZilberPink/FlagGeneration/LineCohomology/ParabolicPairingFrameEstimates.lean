module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.ParabolicPairingSectors
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.ParabolicPairingProjectionDecay
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.EulerGauge

/-!
# Frame estimates on a strip
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.ParabolicPairing
open Topology Filter Matrix Set FiberVariation
open scoped Matrix.Norms.Operator

variable {n Y : Type} [DecidableEq n] [Fintype n] {C : FiberVariation n Y}

variable {R : Matrix n n ℂ} {o : Option ℂ} {y : ℂ → Y}

private lemma nonres (h : ResidueStrip R) : Coefficients.Nonresonant R := by
  have g (t : ℂ) (e : (R - t • 1).det = 0) : t ∈ spectrum ℂ R := by
    rw [spectrum.mem_iff, IsUnit.sub_iff, Algebra.algebraMap_eq_smul_one,
      Matrix.isUnit_iff_isUnit_det, e]
    simp
  intro t ht m hm e
  have a := (h _ (g t ht)).1
  have b := (h _ (g _ e)).2
  rw [Complex.add_re, Complex.natCast_re] at b
  linarith [show (1 : ℝ) ≤ m by exact_mod_cast hm]

structure Mild (C : FiberVariation n Y) (o : Option ℂ) (y : ℂ → Y) : Prop where
  inv : Tendsto (fun z => q z • (mast C o (y z))⁻¹.val) (strip 1) (𝓝 0)
  mon : ∃ M, IsUnit (1-M) ∧ ∀ᶠ z in sky, (C.change (y z) (y (z+1))).val = M

lemma change_mast {x y} (h : C.z x = C.z y) (o) :
    C.change x y = mast C o y * (mast C o x)⁻¹ := by
  cases o with
  | some => rfl
  | none =>
    have e : Units.mk0 _ (C.nz x) = Units.mk0 _ (C.nz y) := Units.ext h
    unfold change mast atInfinity
    simp [e, _root_.mul_inv_rev, mul_assoc]

variable [TopologicalSpace Y]

lemma Wing.formula (w : Wing C o y) (log : LogAt (coord C o) (mast C o) R) (h : ResidueStrip R) :
    ∃ U : GL n ℂ, ∃ G : ℂ → Matrix n n ℂ, Tendsto G (𝓝 0) (𝓝 1) ∧
      ∀ᶠ z in sky, IsUnit (G (q z)) ∧
        (mast C o (y z)).val = U.val * residueExp R z * G (q z) := by
  obtain ⟨A,a,rfl,d⟩ := log
  have ha : ∀ᶠ z in 𝓝 0, DifferentiableAt ℂ A z := by
    have b : AnalyticAt ℂ (fun z i j => A z i j) 0 := by
      exact analyticAt_pi_iff.mpr (fun i => analyticAt_pi_iff.mpr (a i))
    exact b.eventually_analyticAt.mono (fun _ h => h.differentiableAt)
  obtain ⟨U,G,hU,hG,g,e⟩ := Coefficients.exists_log_form (L := sky) (ℓ := fun z => τ*z)
    (d := fun _ => τ) (P := fun z => (mast C o (y z)).val)
    ha (nonres h) (fun s hs => by
      obtain ⟨c,-,hc⟩ := sky_basis.mem_iff.mp hs
      exact ⟨_, in_sky c, plane_open c, (plane_convex c).isConnected (plane_nonempty c), hc⟩)
    q_zero (by
      filter_upwards [w.factor_coord, q_punct.eventually d] with z x d
      obtain ⟨x,hx,ex⟩ := x
      refine ⟨?_, (mast C o (y z)).isUnit, ?_⟩
      · simpa using (hasDerivAt_id' z).const_mul τ
      have l := (d x hx).scomp z (q_der z)
      rw [smul_smul, mul_comm (q z), mul_assoc, mul_inv_cancel₀ (q_ne z), mul_one,
        ← Matrix.mul_smul] at l
      rw [ex.self_of_nhds]
      exact l.congr_of_eventuallyEq (ex.mono (fun _ h => congrArg (fun x => (mast C o x).val) h)))
  refine ⟨hU.unit, G, ?_, ?_⟩
  · rw [← hG]
    exact g.self_of_nhds.1.continuousAt
  · exact ((q_zero.eventually g).and e).mono (fun z h => ⟨h.1.2,h.2⟩)

lemma Wing.fades (w : Wing C o y) (log : LogAt (coord C o) (mast C o) R) (h : ResidueStrip R) :
    DecaysOnStrip 2 (fun z => (mast C o (y z)).val) := by
  obtain ⟨U,G,g,e⟩ := w.formula log h
  let K := ‖(1 : Matrix n n ℂ)‖ + 1
  apply (residueExp_decaysOnStrip (fun t ht => (h t ht).1) 2).of_mul (‖U.val‖ * K)
  apply Eventually.filter_mono (strip_le _)
  filter_upwards [e,(g.comp q_zero).norm.eventually (ge_mem_nhds (lt_add_one _))] with z h b
  rw [h.2, mul_right_comm ‖U.val‖]
  exact (norm_mul_le ..).trans (mul_le_mul (norm_mul_le ..) b (norm_nonneg _) (by positivity))

lemma Wing.mild (w : Wing C o y) (log : LogAt (coord C o) (mast C o) R) (h : Band R) :
    Mild C o y := by
  obtain ⟨U,G,g,e⟩ := w.formula log (residueStrip_band h)
  constructor
  · have t := ((inv_one_cont.tendsto.comp (g.comp (q_zero.mono_left (strip_le 1)))).mul
      (residueExp_decaysOnStrip (dual_pos h) 1).zero).mul_const U⁻¹.val
    rw [mul_zero, zero_mul] at t
    refine t.congr' ?_
    filter_upwards [e.filter_mono (strip_le 1)] with z e
    apply (mast C o (y z)).isUnit.mul_right_inj.mp
    simp only [Function.comp_apply]
    rw [Matrix.mul_smul, Units.mul_inv, e.2]
    simp only [← mul_assoc]
    rw [mul_assoc _ (G _), OAI.NumberTheory.Transcendence.MumfordTate.Spec.mat_mul_inv e.1, mul_one,
      mul_assoc U.val, residueExp_dual, Matrix.mul_smul, mul_one,
      Matrix.smul_mul, Units.mul_inv]
  · refine ⟨U.val * residueExp R 1 * U⁻¹.val, ?_, ?_⟩
    · simpa [mul_sub,sub_mul] using (U.isUnit.mul (residueExp_unit h)).mul U⁻¹.isUnit
    filter_upwards [w.round, e, sky_one.eventually e] with z eq hz hz'
    rw [change_mast eq o, Units.val_mul]
    apply (mast C o (y z)).isUnit.mul_left_inj.mp
    rw [mul_assoc, Units.inv_mul, mul_one, hz'.2, hz.2, q_add_one,
      show residueExp R (z+1) = residueExp R 1 * residueExp R z by rw [add_comm, residueExp_add]]
    simp [mul_assoc]
