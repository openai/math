module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Diamond.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Diamond.Kernel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationRender
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.KCoreVolumeRead

/-!
# Gaussian response in diamond coordinates

Transport of the coherent-state integral to K, using the decay-tail
form of volume transfer. This is the one edge of the kernel triangle
obtained by the real-variable calculation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Diamond

set_option autoImplicit false

noncomputable section

open scoped Extensions.Matrix
open ZoomCalc Matrix Pack KSpin
open Ultra
open scoped ComplexConjugate Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

section

variable [Zoom] {A : CMat 2} {B : Hy (CM 2)}
  {t : K} {r : KS3} {τ : Hy ℝ} {ρ : Hy S3}
  {X : Sp} {x : Hy (V 4)}

/-! ### Cayley matrices -/

lemma read_det (h : Reads A B) : Reads A.det B.det := by
  simp only [det_fin_two]
  exact ((h 0 0).mul (h 1 1)).sub ((h 0 1).mul (h 1 0))

lemma read_inv (h : Reads A B) (hne : A.det ≠ 0) : Reads A⁻¹ B⁻¹ := by
  have g : Reads A.adjugate B.adjugate := by
    simp only [adjugate_fin_two]
    intro i j
    fin_cases i <;> fin_cases j
    · exact h 1 1
    · exact (h 0 1).neg
    · exact (h 1 0).neg
    · exact h 0 0
  simp only [inv_def, Ring.inverse_eq_inv]
  exact ((read_det h).inv hne).smul g

lemma read_mat (h : Reads X x) : Reads (dMat X) (den x) :=
  .sub .one (.smul .I h.spinDual)

lemma read_cayley (h : Reads X x) (hne : (dMat X).det ≠ 0) :
    Reads (dCayley X) (cayley x) :=
  .sub (.smul (.ofNat 2) (read_inv (read_mat h) hne)) .one

lemma read_omega (h : Reads t τ) (g : Reads r ρ) :
    Reads (dOmega t r) (Dia.scale false (τ,ρ)) :=
  h.cos.add g.ks3_z

lemma read_coord (h : Reads t τ) (g : Reads r ρ) (hne : dOmega t r ≠ 0) :
    Reads (dParam t r) (Dia.coord false (τ,ρ)) := by
  have s : Reads (KS3.xyz r) (Dia.side false ρ.1) := by
    intro i
    fin_cases i
    · exact g.ksph_val.apply 0
    · exact g.ksph_val.apply 1
    · exact g.ksph_val.apply 2
  exact ((read_omega h g).inv hne).smul (h.sin.vecT s)

lemma read_cis (h : Reads t τ) : Reads (KC.phase t) (Tree.cis τ) :=
  h.phase.congr (.of_forall (congrArg Complex.exp (mul_comm _ _)))

lemma evNe (h : Reads t τ) (ht : t ≠ 0) : Ev (τ ≠ 0) :=
  (h.abs.ev_pos (abs_pos.mpr ht)).mono fun g => abs_pos.mp g

lemma det_coord [API] (hne : dOmega t r ≠ 0) :
    (dMat (dParam t r)).det = 2 * KC.phase t / dOmega t r := by
  have h := Reads.rep t
  have g := Reads.rep r
  have w := read_omega h g
  exact (read_det (read_mat (read_coord h g hne))).eq
    (((Reads.ofNat 2).mul (read_cis h)).div w.ofK (by simpa only [Ne, KC.ofK_eq_zero]))
    ((evNe w hne).mono fun e => det_den_coord e)

lemma read_dagger (h : Reads A B) : Reads Aᴴ Bᴴ :=
  fun i j => (h j i).conj

lemma cayley_Q [API] (hne : dOmega t r ≠ 0) :
    dCayley (dParam t r) = skyQ t r := by
  have hd : (dMat (dParam t r)).det ≠ 0 := by
    rw [det_coord hne]
    exact div_ne_zero (mul_ne_zero two_ne_zero (KC.phase_ne_zero _)) (by simpa)
  have h := Reads.rep t
  have g := Reads.rep r
  refine (read_cayley (read_coord h g hne) hd).eq
    ((read_cis h.neg).smul (read_dagger g.ksph_val.qmat)) ?_
  exact (evNe (read_omega h g) hne).mono fun e => by
    have hi := cayley_coord e
    rw [show turn false = 1 from rfl, one_mul, mul_one] at hi
    exact hi

/-! ### Integrand and exponent -/

omit [Zoom] in
lemma arg_aux (X z : V 4) :
    let p := Spin.nullVec (Spin.asSpin z)
    (-X 0) * p 0 + space X ⬝ᵥ space p = arg X z := by
  simp only [Tree.nullVec_asSpin, arg, dotProduct, Fin.sum_univ_three]
  change
    -X 0 * (-Tree.tang z 0) + (X 1 * Tree.tang z 1 + X 2 * Tree.tang z 2 + X 3 * Tree.rad z) =
      Tree.tang z 0 * X 0 + Tree.tang z 1 * X 1 + Tree.tang z 2 * X 2 + Tree.rad z * X 3
  ring

variable {z : Sp} {v : Hy (V 4)} {Z : Zond} {P : Hy (V 4 × V 4)}

lemma read_phase (h : Reads X x) (g : Reads z v) :
    Reads (KC.phase (dPhase X z)) (Tree.cis (arg x v)) :=
  have p := g.asSpin.nullVec
  read_cis ((((h 0).neg.mul (p.apply 0)).add (h.space.kdot p.space)).congr
    (.of_forall (arg_aux ..)))

lemma read_coh (h : Reads Z P) (g : Reads z v) :
    Reads (coherent Z z) (Grav.coherent P.1 P.2 v) := by
  have d := g.sub h.fst
  have e := (((d.kdot d).neg.div (.ofNat 2) two_ne_zero).exp (ground_ok _))
  have f : Reads (1/2 : K) ((1:ℝ)/2) := Reads.one.div (.ofNat 2) two_ne_zero
  have c := read_cis (h.snd.kdot (g.sub (f.smul h.fst)))
  refine (c.mul ((Reads.pi_const.inv K.pi_pos.ne').mul e).ofK).congr (.of_forall ?_)
  intro
  simp only [Tree.cis, Grav.coherent, Complex.exp_add, Complex.ofReal_mul,
    Complex.ofReal_inv, Complex.ofReal_exp, Complex.ofReal_div, Complex.ofReal_neg,
    Complex.ofReal_ofNat, one_div]
  ring

def testFn (X : V 4) (A : CM 2) (P : V 4 × V 4) (v : V 4) : CM 3 :=
  (Grav.coherent P.1 P.2 v * Tree.cis (arg X v)) • Spin.pol (A *ᵥ Spin.asSpin v)

def testZ (X : Sp) (A : CMat 2) (Z : Zond) (z : Sp) :=
  (coherent Z z * KC.phase (dPhase X z)) • pol (A *ᵥ asSpin z)

lemma model (hx : Reads X x) (ha : Reads A B) (hp : Reads Z P) :
    ModelsOn (testZ X A Z) (testFn x B P) Set.univ :=
  fun _ _ _ h => ((read_coh hp h).mul (read_phase hx h)).smul (ha.mulVec h.asSpin).pol

lemma read_v (h : Reads Z P) : Reads (Grav.kLabelV Z) (Grav.labelV P) := by
  have g := Reads.ofNat (A := KC) 2
  exact (g.inv two_ne_zero).smul (h.fst.asSpin.add (.smul .I h.snd.asSpin))

lemma read_w (h : Reads Z P) : Reads (Grav.kLabelW Z) (Grav.labelW P) := by
  have g := Reads.ofNat (A := KC) 2
  exact (g.inv two_ne_zero).smul (h.fst.asSpin.sub (.smul .I h.snd.asSpin))

lemma read_pair {a b : CVec 2} {α β : Hy (CV 2)} (h : Reads a α) (g : Reads b β) :
    Reads (star a ⬝ᵥ b) (star α ⬝ᵥ β) :=
  .sum fun i _ => (h i).conj.mul (g i)

lemma read_exponent (h : Reads Z P) (ha : Reads A B) :
    Reads (exponent Z A)
      (star (Grav.labelW P) ⬝ᵥ (B *ᵥ Grav.labelV P) -
        (star (Grav.labelV P) ⬝ᵥ Grav.labelV P + star (Grav.labelW P) ⬝ᵥ Grav.labelW P)/2) := by
  have p := read_v h
  have q := read_w h
  have g := ((read_pair p p).add (read_pair q q)).div (.ofNat 2) two_ne_zero
  rw [← Grav.kLabel_energy, mul_div_cancel_left₀ _ two_ne_zero] at g
  exact (read_pair q (ha.mulVec p)).sub g

end

/-! ### Decay bounds -/

lemma arg_cont (X : V 4) : Continuous (fun z => Tree.cis (arg X z)) := by
  have hp := (Spin.contDiff_nullVec (k := 0)).continuous.comp Spin.asSpinCLE.continuous
  have hi := continuous_pi_iff.mp hp
  simp_rw [← arg_aux]
  have hc : Continuous (fun z => space (Spin.nullVec (Spin.asSpin z))) :=
    continuous_pi (fun i => hi i.succ)
  exact (continuous_const.mul (Complex.continuous_ofReal.comp
    ((continuous_const.mul (hi 0)).add (continuous_const.dotProduct hc)))).cexp

def weight (p : CM 2 × V 4) := Spin.pol (p.1 *ᵥ Spin.asSpin p.2)

lemma weight_cont : Continuous weight :=
  (Spin.contDiff_pol (k := 0)).continuous.comp
    (continuous_fst.matrix_mulVec (Spin.asSpinCLE.continuous.comp continuous_snd))

lemma weight_smul (p : CM 2 × V 4) (c : ℝ) :
    weight (c • p) = (c^8) • weight p := by
  have h (v : CV 2) : c • v = (c:ℂ) • v := by
    funext i; exact (Complex.coe_smul _ _).symm
  rw [weight, weight, Prod.smul_fst, Prod.smul_snd, Spin.asSpin_smul, smul_mulVec,
    mulVec_smul, h, h, smul_smul, Spin.pol_smul, ← sq, ← pow_mul, ← Complex.ofReal_pow]
  ext i j : 1
  exact Complex.coe_smul _ _

lemma weight_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : CM 2) (z : V 4),
    ‖weight (A,z)‖ ≤ C * (1+‖A‖)^8 * (1+‖z‖)^8 := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : CM 2 × V 4) 1).exists_bound_of_continuousOn
    weight_cont.continuousOn
  refine ⟨max C 0, le_max_right .., fun A z => ?_⟩
  let s := (1+‖A‖) * (1+‖z‖)
  have hs : 0 < s := by unfold s; positivity
  have hb : s⁻¹ • (A,z) ∈ Metric.closedBall (0 : CM 2 × V 4) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hs, mul_one]
    exact max_le
      ((le_add_of_nonneg_left zero_le_one).trans (le_mul_of_one_le_right (by positivity)
        (le_add_of_nonneg_right (norm_nonneg z))))
      ((le_add_of_nonneg_left zero_le_one).trans (le_mul_of_one_le_left (by positivity)
        (le_add_of_nonneg_right (norm_nonneg A))))
  have g := (hC _ hb).trans (le_max_left C 0)
  rw [weight_smul, norm_smul, Real.norm_of_nonneg (by positivity), inv_pow,
      inv_mul_le_iff₀ (pow_pos hs 8)] at g
  rw [mul_assoc, ← mul_pow, mul_comm]
  exact g

lemma moderate_pow [Zoom] {x : Hy ℝ} (h : Moderate x) (n : ℕ) : Moderate (x^n) := by
  induction n with
  | zero => simp only [pow_zero]; exact .const _
  | succ n ih => simp only [pow_succ]; exact ih.mul h

lemma translate_coh (x y z : V 4) :
    ‖Grav.coherent x y z‖ = ‖Grav.coherent 0 0 (z - x)‖ := by
  simp [Grav.coherent, Complex.norm_exp]

section

variable [OscAPI] [SchAPI]

lemma test_cont (X : V 4) (A : CM 2) (P) : Continuous (testFn X A P) := by
  unfold testFn
  have h := weight_cont.comp ((continuous_const (y := A)).prodMk continuous_id)
  simp only [Function.comp_def, weight, id_eq] at h
  exact ((Grav.rapid_coherent P.1 P.2).continuous.mul (arg_cont X)).smul h

variable [Zoom] {Z : Zond} {P : Hy (V 4 × V 4)}
  {X : Sp} {x : Hy (V 4)} {A : CMat 2} {B : Hy (CM 2)}

lemma decays_coh (h : Reads Z P) : Decays (Grav.coherent P.1 P.2) := by
  intro n
  have m := moderate_pow ((Moderate.const 1).add h.fst.moderate_norm) n
  refine ⟨_,m.mul (.const (spn n (Grav.coherent 0 0))), .of_forall fun z => ?_⟩
  rw [translate_coh]
  have b : 1+‖z‖ ≤ (1+‖P.1‖)*(1+‖z-P.1‖) := by
    rw [add_mul, one_mul, mul_add, mul_one]
    exact (add_le_add le_rfl (norm_le_norm_sub_add z P.1)).trans (by
      rw [← add_assoc]; exact add_le_add le_rfl (le_add_of_nonneg_right (by positivity)))
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) b n)
    (norm_nonneg _)).trans ?_
  rw [mul_pow, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simpa only [norm_iteratedFDeriv_zero] using
    (Grav.rapid_coherent 0 0).bound n 0 (Nat.zero_le _) (z - P.1)

lemma decays_test (x : Hy (V 4)) (ha : Reads A B) (hp : Reads Z P) :
    Decays (testFn x B P) := by
  obtain ⟨C,hC,h⟩ := weight_bound
  refine (decays_coh hp).weight 8
    ((Moderate.const C).mul (moderate_pow ((Moderate.const 1).add ha.moderate_norm) 8))
    (.of_forall (by intro; positivity)) (.of_forall fun z => ?_)
  rw [testFn, norm_smul, norm_mul, Tree.norm_cis, mul_one, mul_comm,
    ← mul_assoc (C * _)]
  exact mul_le_mul_of_nonneg_right (h B z) (norm_nonneg _)

/-! ### Transfer of the identity -/

variable [IntegrationTheory] [RenderIntegrationTheory]

lemma transfer (hx : Reads X x) (ha : Reads A B) (hp : Reads Z P) :
    Reads (∫ᶻ z, testZ X A Z z) (∫ z, testFn x B P z) := by
  obtain ⟨p,h⟩ := support_coherent Z
  exact reads_of_decays (model hx ha hp)
    ⟨p,fun z hn => h z fun e => hn (by change testZ _ _ _ _ = _; rw [testZ, e, zero_mul, zero_smul])⟩
    (decays_test x ha hp) (.of_forall (test_cont ..).aestronglyMeasurable)

end

public theorem makeKGaussian [API] [OscAPI] [SchAPI]
    [IntegrationTheory] [RenderIntegrationTheory] : KGaussian where
  det_coord := det_coord
  cayley := cayley_Q
  gaussian := by
    intro _ X hd hu A Z
    have hx := Reads.rep X
    have ha := Reads.rep A
    have hp := Reads.rep Z
    have f := ((Reads.ofNat 4).mul Reads.pi_const.ofK).div (read_det (read_mat hx)) hd
    have e := (read_exponent hp (read_cayley hx hd)).cexp (exponent_ok _ hu)
    have v := (read_inv (read_mat hx) hd).mulVec (read_v hp)
    have w := (ha.mulVec ((Reads.ofNat (A := KC) 2).smul v)).pol
    exact (transfer hx ha hp).eq ((f.mul e).smul w) (.of_forall (gauss_pol ..))

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Diamond.makeKGaussian

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Diamond
