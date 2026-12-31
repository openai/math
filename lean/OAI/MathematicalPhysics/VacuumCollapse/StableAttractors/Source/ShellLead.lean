module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Cusp
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.ProfileAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.CuspAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Ledger -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSourceWeight -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Radio.PulseCore -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.StageBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSteps -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPartialScale -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Leading derivatives on pulses

Completes single-pulse
analysis by zooming in by the depth d. An ingredient towards
extracting leading coefficients even at high derivative orders.
The `Lead` namespace is for helper lemmas.

The estimate can be used on a time slice including one transverse
derivative: extend the inputs smoothly off the slice, preserving through
one time derivative.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source

set_option autoImplicit false

open scoped Accelerate FastAdditive

public section
noncomputable section

open Radio -- internal

open Set Filter Topology Cyl Wedge ER

/-- An arbitrary phase converges mod 2π. -/
theorem exists_spin (t : ℋ ℝ) :
    ∃ θ : ℝ, Cv (Real.cos t) (Real.cos θ) ∧ Cv (Real.sin t) (Real.sin θ) := /-impl-/ by
  have h : 0 < 2 * Real.pi := by positivity
  obtain ⟨θ, _, hθ⟩ := exists_cv_mem isCompact_Icc
    (Ev.all (Ico_subset_Icc_self (toIcoMod_mem_Ico h 0 t)))
  refine ⟨θ, (hθ.post Real.continuous_cos.continuousAt).congr_ev ?_,
    (hθ.post Real.continuous_sin.continuousAt).congr_ev ?_⟩
  all_goals evt []; rw [toIcoMod, zsmul_eq_mul]
  · exact Real.cos_sub_int_mul_two_pi _ _
  · exact Real.sin_sub_int_mul_two_pi _ _

namespace Lead

variable {P ι : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P ι]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {p : ℋ P} {p₀ : P} {d : ℋ ℝ} {f : P → F}

/-- Zoomed jet of a fixed regular function. -/
theorem zoom {k : ℕ∞} (hp : Cv p p₀) (hd : Cv d 0) (hf : CAt k f p₀) :
    CvJet k (fun y => f (p + d • y)) 0 (fun _ => f p₀) 0 := /-impl-/ by
  have z : CvJet k (fun y => p + d • y) 0 (fun _ => p₀) 0 := by
    have i := CvJet.id (k := k) (cv_const (a := (0 : P)))
    simpa using (CvJet.const hp).add ((CvJet.const hd).smul i)
  exact z.smooth hf

/-- After zooming, the linearized scale sees just the derivative (at jet level). -/
theorem zoom_linear {k : ℕ} (hp : Cv p p₀) (hd : Cv d 0) (hn : Ev (d ≠ 0)) (hf : CAt k f p₀) :
    CvJet k (fun y => d⁻¹ • (f (p + d • y) - f p)) 0 (fderiv ℝ f p₀) 0 := /-impl-/ by
  have hu : UCAt k (fun y => d⁻¹ • (f (p + d • y) - f p)) 0 := UCAt.of_ev <|
    (zoom hp hd hf).uc.ev_nat.mono fun h => contDiffAt_const.smul (h.sub contDiffAt_const)
  cases k with
  | zero => exact CvJet.of_zero hu (fderiv ℝ f p₀).contDiff.contDiffAt (by simp)
  | succ k =>
    push_cast at hu hf ⊢
    refine CvJet.of_pd hu (fderiv ℝ f p₀).contDiff.contDiffAt (by simp) fun i => ?_
    refine (zoom hp hd (hf.pd i le_rfl)).congr ?_
      (Eventually.of_forall fun y => pd_of i (fderiv ℝ f p₀).hasFDerivAt)
    have hr := hp.ev ((hf.lower (l := 1) (by simp)).ev (by simp))
    evt [hr, hn] with a b
    have hh (y) : HasFDerivAt (𝕜 := ℝ) (fun y => p + d • y) _ y :=
      ((hasFDerivAt_id y).const_smul d).const_add p
    have hc := (hh 0).continuousAt.tendsto
    rw [smul_zero, add_zero] at hc
    filter_upwards [hc.eventually (a.ev (by simp))] with y hy
    have hf' := hy.diff1.hasFDerivAt.comp y (hh y)
    refine (pd_of i ((hf'.sub_const (f p)).const_smul d⁻¹)).trans ?_
    simp [pd, smul_smul, b]

theorem cv_pow_zero {a : ℝ} (ha : 0 < a) (hd : Cv d 0) : Cv (d ^ a) 0 := /-impl-/ by
  simpa [ha.ne'] using hd.post (continuousAt_id.rpow_const (.inr ha.le))

variable {c : Config} {v : Rates} {φ : Profile} {t : P → ℝ} {x : P → X 3} {b : ℋ ℝ}
  {y : X 3} {θ : ℝ} {k : ℕ}

theorem focus_cv {t : ℋ ℝ} {x : ℋ (X 3)} (hv : Good c v)
    (hd : Ev (d = Real.exp (v.κ * t))) (hd₀ : Cv d 0)
    (hy : Cv (locate v t x) y) : Cv x focus := /-impl-/ by
  have h : Cv (dil v d (locate v t x)) 0 := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    have ha := (hv.weights.wt_mem i).1
    simpa using! (cv_pow_zero ha hd₀).mul (tendsto_pi_nhds.mp hy i)
  have hh : Cv (dil v d (locate v t x) + focus) focus := by
    simpa using h.add (cv_const (a := focus))
  exact hh.congr_ev (hd.mono fun e => by rw [dil_locate e, sub_add_cancel])

variable (hv : Good c v) (hp : Cv p p₀) (hd : Ev (d = depth v b (t p))) (hd₀ : Cv d 0)
  (hy : Cv (locate v (t p - b) (x p)) y)
  (hx : CAt k x p₀)
include hv hp hd hd₀ hy hx

/-- Zoom isotropically by d around a point on a pulse approaching location y in
profile coordinates. At jet level, we walk through the profile in *just* the
axial direction; the other dilation scales are much larger. -/
theorem walk :
    CvJet k (fun q => dil v d⁻¹ (x (p + d • q) - focus)) 0
      (fun q => y + fderiv ℝ x p₀ q 0 • axis (X 3) 0) 0 := /-impl-/ by
  have hd' : Ev (0 < d) := by evt [hd] with e; rw [e]; exact Real.exp_pos _
  have z := zoom_linear hp hd₀ (hd'.mono fun h => h.ne') hx
  refine CvJet.pi fun i => ?_
  have r : Cv (d ^ (1 - wt v i)) (if i = 0 then 1 else 0) := by
    cases i using Fin.cases with
    | zero => simp [wt_zero]
    | succ i =>
      rw [ite_eq_right (Fin.succ_ne_zero i)]
      refine cv_pow_zero (sub_pos.mpr ?_) hd₀
      rw [wt_succ]
      exact (hv.weights i).2.trans (by norm_num)
  refine ((CvJet.const (tendsto_pi_nhds.mp hy i)).add ((CvJet.const r).mul (z.apply i))).congr ?_ ?_
  · evt [hd, hd'] with e h
    refine Eventually.of_forall fun q => ?_
    unfold depth at e
    rw [locate, ← e, Real.rpow_sub h, Real.rpow_one]
    simp only [dil, Real.inv_rpow h.le, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  refine Eventually.of_forall fun q => ?_
  by_cases h : i = 0 <;> simp [h]

variable (ht : CAt k t p₀) (hf : Valid φ)
  (hc : Cv (Real.cos (2 * v.ω * (t p - b))) (Real.cos θ))
  (hsn : Cv (Real.sin (2 * v.ω * (t p - b))) (Real.sin θ))
include ht hf hc hsn

/-- Zoomed pulses: to leading order there's just a root profile, walked through
as in `walk`, and rotated by the limiting phase. -/
theorem pulses :
    CvJet k
      (fun q (n : Node c) => (d ^ m v)⁻¹ •
        pulse c v φ n.word (t (p + d • q) - b) (x (p + d • q))) 0
      (fun q => Pi.single (root c)
        (rot θ (data c φ 0 (y + fderiv ℝ x p₀ q 0 • axis (X 3) 0)))) 0 := /-impl-/ by
  refine CvJet.pi fun n => ?_
  -- Factor off the long evolution; E handles the residual time
  -- t(p+dq) - t(p), tending to zero.
  let E (z : ℝ × X 3) := evolve v (m v + n.word.gain v) z.1 (n.word.profile c φ) z.2
  have hE (z) : CAt k E z := by
    unfold E; simp_rw [evolve_eq]
    refine (lift_reg contDiffAt_const contDiffAt_const contDiffAt_fst).clm_apply ?_
    exact (remap_reg hv.pos.ne' contDiffAt_const contDiffAt_fst contDiffAt_snd).thenPost
      ((grade_word v c _).reg ((hf.smooth _ trivial).lower le_top))
  have h0 (z) : E (0, z) = n.word.profile c φ z := by
    simp [E, evolve_eq, dil_one, lift_self]
  have hr : Cv (rotate (2 * v.ω * (t p - b))) (rotate θ) :=
    (hc.smul cv_const).add (hsn.smul cv_const)
  have hdg : Cv (d ^ (n.word.gain v)) (if n = root c then 1 else 0) := by
    split
    · subst n; rw [show (root c).word.gain v = 0 from rfl]; simp
    · rename_i hn
      exact cv_pow_zero ((mul_pos (by norm_num) c.α_pos).trans_le (Node.gain_pos hv hn)) hd₀
  have hw := walk hv hp hd hd₀ hy hx
  have hτ := (zoom hp hd₀ ht).sub (CvJet.const (hp.post ht.continuousAt))
  have he := (hτ.prodMk hw).smooth (hE _)
  refine ((CvJet.const hdg).smul ((CvJet.const hr).eval he)).congr ?_ ?_
  · evt [hd] with h
    have hp' : 0 < d := by rw [h]; exact Real.exp_pos _
    unfold depth at h
    refine Eventually.of_forall fun q => ?_
    simp only [Function.comp_apply, E, pulse]
    rw [show t (p + d • q) - b = t p - b + (t (p + d • q) - t p) by ring,
      ← evolve_evolve, evolve_eq]
    unfold Radio.lift
    rw [← h, smul_apply, smul_smul,
      Real.rpow_add hp', inv_mul_cancel_left₀ (Real.rpow_pos_of_pos hp' _).ne']
  refine Eventually.of_forall fun q => ?_
  simp only [Function.comp_apply, sub_self, h0, rotate_eq]
  by_cases hn : n = root c
  · subst n; rw [Pi.single_eq_same, ite_eq_left rfl, one_smul]; rfl
  · simp [hn]

end Lead

open Lead

/-- Zoom into one shell of the cusp (even after pullback to any given domain P).
Leading derivative asymptotics, for any number of derivatives:
only the root, and only axial differentiations of the profile, contribute. -/
theorem shell_lead {c : Config} {v : Rates} {φ : Profile}
    {P ι : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [Axes P ι] [Fintype ι]
    {g : P → Ten ℝ} {s : P → Slots c} {t : P → ℝ} {x : P → X 3}
    {p₀ : P} {p : ℋ P} {b d : ℋ ℝ} {y : X 3} {θ : ℝ}
    (u : List ι) (hv : Good c v) (hf : Valid φ)
    (hp : Cv p p₀) (hd : Ev (d = depth v b (t p))) (hd₀ : Cv d 0)
    (hy : Cv (locate v (t p - b) (x p)) y)
    (hc : Cv (Real.cos (2 * v.ω * (t p - b))) (Real.cos θ))
    (hsn : Cv (Real.sin (2 * v.ω * (t p - b))) (Real.sin θ))
    (htem : Temporal (unpack (g p₀))) (hval : (s p₀).Valid)
    (hg : CAt u.length g p₀) (hs : CAt u.length s p₀)
    (ht : CAt u.length t p₀) (hx : CAt u.length x p₀) :
    Cv ((d ^ u.length / d ^ m v) •
        pds u (fun q => cut (x q) • shell (g q) (s q) v φ (t q - b) (x q)) p)
      ((u.map (fun i => pd i x p₀ 0)).prod •
        ∑ j, (rot θ (pds (List.replicate u.length 0) (data c φ 0) y)) j •
          column (g p₀) (s p₀) (root c) j) := /-impl-/ by
  -- Write down the entire limit as a linear image (A) of
  -- profile data at y + L q.
  let C := mixCLM c (column (g p₀) (s p₀))
  let A : X 2 →L[ℝ] Ten ℝ :=
    C.comp ((ContinuousLinearMap.single ℝ (fun _ => X 2) (root c)).comp (rotate θ))
  have hA (z) : A z = ∑ j, rot θ z j • column (g p₀) (s p₀) (root c) j := by
    change mixCLM c _ (Pi.single (root c) (rotate θ z)) = _
    rw [mixCLM_apply, rotate_eq, Finset.sum_eq_single_of_mem (root c) (Finset.mem_univ _),
      Pi.single_eq_same]
    intro n _ hn; simp [hn]
  let L : P →L[ℝ] X 3 :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).comp
      (fderiv ℝ x p₀)).smulRight (axis (X 3) 0)
  let S (b : ℝ) (q : P) := cut (x q) • shell (g q) (s q) v φ (t q - b) (x q)
  -- Main jet convergence. Cutoff goes to 1, mixing goes
  -- to mixing by a constant matrix, pulses known.
  have hz : CvJet u.length
      (fun q => (d ^ m v)⁻¹ • S b (p + d • q)) 0
      (fun q => A (data c φ 0 (y + L q))) 0 := by
    have he := pulses hv hp hd hd₀ hy hx ht hf hc hsn
    have hm := zoom hp hd₀ (mix_reg htem hval hg hs)
    have hc := zoom hp hd₀ (hx.thenPost ((cut_reg _).lower le_top))
    refine (hc.smul (hm.eval he)).congr ?_ ?_
    · evt []; refine Eventually.of_forall fun q => ?_
      dsimp only [S, shell]; rw [singular_mix, smul_comm, ← map_smul]; rfl
    have h0 := focus_cv hv (t := t p - b) hd hd₀ hy
    have hy0 := tendsto_nhds_unique (hp.post hx.continuousAt) h0
    have hy1 : cut (x p₀) = 1 := cut_one (by rw [hy0]; norm_num)
    refine Eventually.of_forall fun q => ?_
    dsimp only
    rw [hy1, one_smul, ← rotate_eq]; rfl
  -- Read off the desired derivative of the limit. Then unzoom.
  have hf' : CAt u.length (data c φ 0) (y + L 0) :=
    (grade_word v c []).reg ((hf.smooth _ trivial).lower le_top)
  have hlim := hz.cv u le_rfl
  have ha (q) := (L.hasFDerivAt (x := q)).const_add y
  rw [pds_steps_clm A (fun _ => 0) (fun i => pd i x p₀ 0)
      (fun q => (ha q).differentiableAt) (fun q i => pd_of i (ha q)) u hf',
    map_zero, add_zero, List.map_const', hA] at hlim
  refine hlim.congr_ev ?_
  evt []
  change pds u ((d ^ m v)⁻¹ • (fun q => S b (p + d • q))) 0 = _
  simp_rw [add_comm p]
  rw [pds_const_real_smul, pds_comp_affine, Pi.smul_apply, smul_zero, zero_add, smul_smul,
    mul_comm, ← div_eq_mul_inv]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source
