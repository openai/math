module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIKit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSpectralJoint

/-!
# The spectral cone

Sharp and smooth cutoffs on wave tensors (ADS X local).
Elementary spectral algebra and bounds, including
the gain of full from temporal regularity.
The symbolic properties of the smooth cutoff are treated separately.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section

noncomputable section

open Micro RM
open scoped ComplexConjugate

namespace RM

/-! ## Cone widths -/

variable {a b w : ℝ}

theorem waveFreq_pos (m k : ℕ) : 0 < (waveFreq m k : ℝ) :=
  Nat.cast_pos.mpr (one_le_waveFreq ..)

theorem slam_le_waveFreq {k : S3.Freq} {m : ℕ} (hk : degreeOK (S3.deg k) m) :
    slam k ≤ 3 * waveFreq (S3.deg k) m := by
  rw [slam, ← Nat.cast_one, ← Nat.cast_add]
  have h₁ := (degreeOK_waveFreq hk).2.2
  have h₂ := one_le_waveFreq (S3.deg k) m
  have h : S3.deg k + 1 ≤ 3 * waveFreq (S3.deg k) m := by omega
  exact_mod_cast h

theorem lam_le_add [Period] (k : CIdx) : lam k ≤ tlam k.1 + slam k.2 := by
  apply le_of_sq_le_sq _ (add_pos (tlam_pos _) (slam_pos _)).le
  rw [lam_sq, add_sq, tlam_sq]
  linarith only [mul_pos (tlam_pos k.1) (slam_pos k.2)]

theorem lam_congr [Period] {i j : CIdx} (ht : i.1 = j.1)
    (hd : S3.deg i.2 = S3.deg j.2) : lam i = lam j := by
  simp only [lam, lamAt, slam, ht, hd]

theorem coneOK.mono [Period] {s l n} (h : coneOK a s l n) (hab : a ≤ b) : coneOK b s l n :=
  h.trans (mul_le_mul_of_nonneg_right hab (Nat.cast_nonneg _))

theorem coneOK.lam_le [Period] {s} {k : CIdx} {m : ℕ}
    (h : coneOK w s k.1 (waveFreq (S3.deg k.2) m))
    (hw : w < 1) (hk : degreeOK (S3.deg k.2) m) :
    lam k ≤ (1 + 3 * (1 - w)⁻¹) * tlam k.1 := by
  have ht : s.val * tau k.1 ≤ tlam k.1 := by
    apply (le_abs_self _).trans
    rw [abs_mul, Sense.abs_val, one_mul]
    exact abs_tau_le k.1
  have hq : (waveFreq (S3.deg k.2) m : ℝ) ≤ (1 - w)⁻¹ * tlam k.1 := by
    rw [← div_eq_inv_mul, le_div_iff₀ (sub_pos.mpr hw)]
    linarith only [(abs_le.mp h).1, ht]
  apply (lam_le_add _).trans
  rw [add_mul, one_mul, mul_assoc]
  exact add_le_add le_rfl ((slam_le_waveFreq hk).trans
    (mul_le_mul_of_nonneg_left hq (by norm_num)))

/-! ## Linear spaces -/

namespace InCone

variable [Period]
variable {x y : Wave}

theorem fixed (hx : InCone w x) : coneCut w x = x := hx

theorem zero : InCone w 0 := map_zero _

theorem add (hx : InCone w x) (hy : InCone w y) : InCone w (x + y) := by
  rw [InCone, map_add, hx.fixed, hy.fixed]

theorem neg (hx : InCone w x) : InCone w (-x) := by
  rw [InCone, map_neg, hx.fixed]

theorem sub (hx : InCone w x) (hy : InCone w y) : InCone w (x - y) := by
  rw [InCone, map_sub, hx.fixed, hy.fixed]

theorem smul (hx : InCone w x) (c : ℂ) : InCone w (c • x) := by
  rw [InCone, map_smul, hx.fixed]

theorem rsmul (hx : InCone w x) (c : ℝ) : InCone w (c • x) := by
  simpa only [Complex.coe_smul] using hx.smul (c : ℂ)

theorem sum {ι : Type*} {s : Finset ι} {x : ι → Wave} (h : ∀ i ∈ s, InCone w (x i)) :
    InCone w (∑ i ∈ s, x i) := by
  rw [InCone, map_sum]
  exact Finset.sum_congr rfl fun i hi => h i hi

end InCone

namespace IsTT

variable {x y : Wave}

theorem fixed (hx : IsTT x) : projectTT x = x := hx

theorem zero : IsTT 0 := map_zero _

theorem add (hx : IsTT x) (hy : IsTT y) : IsTT (x + y) := by
  rw [IsTT, map_add, hx.fixed, hy.fixed]

theorem neg (hx : IsTT x) : IsTT (-x) := by
  rw [IsTT, map_neg, hx.fixed]

theorem sub (hx : IsTT x) (hy : IsTT y) : IsTT (x - y) := by
  rw [IsTT, map_sub, hx.fixed, hy.fixed]

theorem smul (hx : IsTT x) (c : ℂ) : IsTT (c • x) := by
  rw [IsTT, map_smul, hx.fixed]

theorem rsmul (hx : IsTT x) (c : ℝ) : IsTT (c • x) := by
  simpa only [Complex.coe_smul] using hx.smul (c : ℂ)

theorem sum {ι : Type*} {s : Finset ι} {x : ι → Wave} (h : ∀ i ∈ s, IsTT (x i)) :
    IsTT (∑ i ∈ s, x i) := by
  rw [IsTT, map_sum]
  exact Finset.sum_congr rfl fun i hi => h i hi

end IsTT

/-! ## Bounds on joint multipliers -/

variable [JointAPI]

theorem cjoint_comm (f g : Sense → ℤ → ℕ → ℕ → ℂ) :
    cjoint f ⊚ cjoint g = cjoint g ⊚ cjoint f := by
  rw [cjoint_mul, cjoint_mul]
  exact cjoint_congr fun _ _ _ _ _ => mul_comm ..

section
variable [Period] {f : Sense → ℤ → ℕ → ℕ → ℂ}

theorem mbd_cjoint_full (hf : ∀ s l m k, degreeOK m k → ‖f s l m k‖ ≤ 1) (r : ℝ) :
    MBd (full r) (full r) (cjoint f) 1 := by
  refine mbd_cjoint _ zero_le_one fun q p k ht _ hd hk => ?_
  rw [full_apply, full_apply, lam_congr ht hd, one_mul]
  exact mul_le_of_le_one_right (Real.rpow_nonneg (lam_pos _).le _) (hf _ _ _ _ hk)

theorem mbd_cjoint_temp (hf : ∀ s l m k, degreeOK m k → ‖f s l m k‖ ≤ 1) (r : ℝ) :
    MBd (temp r) (temp r) (cjoint f) 1 := by
  refine mbd_cjoint _ zero_le_one fun q p k ht _ _ hk => ?_
  rw [temp_apply, temp_apply, ht, one_mul]
  exact mul_le_of_le_one_right (Real.rpow_nonneg (tlam_pos _).le _) (hf _ _ _ _ hk)

/-- Changing lane at a cone. -/
theorem mbd_cjoint_temp_full (hw : w < 1)
    (hf : ∀ s l m k, degreeOK m k → ‖f s l m k‖ ≤ 1)
    (hc : ∀ s l m k, degreeOK m k → f s l m k ≠ 0 →
      coneOK w s l (waveFreq m k)) (r : ℝ) :
    MBd (temp r) (full r) (cjoint f) ((1 + 3 * (1 - w)⁻¹) ^ |r|) := by
  have hc₁ : 1 ≤ 1 + 3 * (1 - w)⁻¹ :=
    le_add_of_nonneg_right (mul_nonneg (by norm_num) (inv_nonneg.mpr (sub_pos.mpr hw).le))
  have hc₀ := zero_le_one.trans hc₁
  refine mbd_cjoint _ (Real.rpow_nonneg hc₀ _) fun q p k ht _ hd hk => ?_
  rw [full_apply, temp_apply, lam_congr ht hd]
  have hl := lam_pos p.1
  have hu := tlam_pos p.1.1
  have hu' : 0 ≤ tlam p.1.1 ^ r := Real.rpow_nonneg hu.le _
  by_cases hz : f p.2.1 p.1.1 (S3.deg p.1.2) k = 0
  · rw [hz, norm_zero, mul_zero]
    exact mul_nonneg (Real.rpow_nonneg hc₀ _) hu'
  apply (mul_le_of_le_one_right (Real.rpow_nonneg hl.le _) (hf _ _ _ _ hk)).trans
  rcases le_total 0 r with hr | hr
  · rw [abs_of_nonneg hr, ← Real.mul_rpow hc₀ hu.le]
    exact Real.rpow_le_rpow hl.le ((hc _ _ _ _ hk hz).lam_le hw hk) hr
  · exact (Real.rpow_le_rpow_of_nonpos hu (tlam_le_lam _) hr).trans
      (le_mul_of_one_le_left hu' (Real.one_le_rpow hc₁ (abs_nonneg _)))

end

theorem reflectWave_mul_csp (r) (f : Sense → ℤ → ℕ → ℂ) :
    reflectWave r ⊚ csp f = csp f ⊚ reflectWave r := by
  rw [csp_eq, reflectWave_mul_cjoint]
  congr 1
  exact cjoint_congr fun _ _ _ _ _ => by rw [waveFreq_comm]

/-! ## TT -/

theorem dag_projectTT : projectTT† = projectTT := by
  rw [projectTT_eq, dag_cjoint]
  exact cjoint_congr fun _ _ _ _ _ => by split <;> simp

theorem rowFin_projectTT : projectTT.RowFin := by
  rw [projectTT_eq]
  exact rowFin_cjoint _

theorem colFin_projectTT : projectTT.ColFin :=
  dag_projectTT ▸ rowFin_projectTT.dag

theorem cbarMat_projectTT : cbarMat projectTT = projectTT := by
  rw [projectTT_eq, cbarMat_cjoint]
  exact cjoint_congr fun _ _ _ _ _ => by split <;> simp

theorem reflectWave_mul_projectTT (r) :
    reflectWave r ⊚ projectTT = projectTT ⊚ reflectWave r := by
  rw [projectTT_eq, reflectWave_mul_cjoint]
  congr 1
  exact cjoint_congr fun _ _ _ _ _ => by simp only [or_comm]

theorem projectTT_sq : projectTT ⊚ projectTT = projectTT := by
  rw [projectTT_eq, cjoint_mul]
  exact cjoint_congr fun _ _ _ _ _ => by split <;> simp

theorem isTT_projectTT (x : Wave) : IsTT (projectTT x) := by
  rw [IsTT, ← rowFin_projectTT.mul_ap, projectTT_sq]

theorem IsTT.map {x} (hx : IsTT x) {T : COp WaveIx WaveIx} (hT : T.RowFin)
    (h : projectTT ⊚ T = T ⊚ projectTT) : IsTT (T x) := by
  rw [IsTT, ← rowFin_projectTT.mul_ap, h, hT.mul_ap, hx.fixed]

theorem IsTT.reflect {x} (hx : IsTT x) (r) : IsTT (reflectWave r x) :=
  hx.map (rowFin_reflectWave r) (reflectWave_mul_projectTT _).symm

theorem IsTT.map_joint {x} (hx : IsTT x) (f) : IsTT (cjoint f x) :=
  hx.map (rowFin_cjoint f) (by rw [projectTT_eq]; apply cjoint_comm)

theorem IsTT.map_csp {x} (hx : IsTT x) (f) : IsTT (csp f x) := by
  rw [csp_eq]
  exact hx.map_joint _

variable [Period]

theorem mbd_projectTT_full (r : ℝ) : MBd (full r) (full r) projectTT 1 := by
  rw [projectTT_eq]
  exact mbd_cjoint_full (fun _ _ _ _ _ => by split <;> simp) r

theorem mbd_projectTT_temp (r : ℝ) : MBd (temp r) (temp r) projectTT 1 := by
  rw [projectTT_eq]
  exact mbd_cjoint_temp (fun _ _ _ _ _ => by split <;> simp) r

/-! ## Sharp cone -/

section
variable (w : ℝ)

theorem dag_coneCut : (coneCut w)† = coneCut w := by
  joint_norm
  exact cjoint_congr fun _ _ _ _ _ => by split <;> simp

theorem rowFin_coneCut : (coneCut w).RowFin := by
  joint_norm
  exact rowFin_cjoint _

theorem colFin_coneCut : (coneCut w).ColFin :=
  dag_coneCut w ▸ (rowFin_coneCut w).dag

theorem cbarMat_coneCut : cbarMat (coneCut w) = coneCut w := by
  joint_norm
  apply cjoint_congr
  intro s l m k _
  simp only [coneOK, Sense.val_neg, tau_neg, neg_mul_neg]
  split <;> simp [*]

theorem reflectWave_mul_coneCut (r) :
    reflectWave r ⊚ coneCut w = coneCut w ⊚ reflectWave r :=
  reflectWave_mul_csp ..

theorem mbd_coneCut_full (r : ℝ) : MBd (full r) (full r) (coneCut w) 1 := by
  joint_norm
  exact mbd_cjoint_full (fun _ _ _ _ _ => by split <;> simp) r

theorem mbd_coneCut_temp (r : ℝ) : MBd (temp r) (temp r) (coneCut w) 1 := by
  joint_norm
  exact mbd_cjoint_temp (fun _ _ _ _ _ => by split <;> simp) r

end

theorem mbd_coneCut_temp_full (hw : w < 1) (r : ℝ) :
    MBd (temp r) (full r) (coneCut w) ((1 + 3 * (1 - w)⁻¹) ^ |r|) := by
  joint_norm
  refine mbd_cjoint_temp_full hw (fun _ _ _ _ _ => by split <;> simp) ?_ r
  intro s l m k _
  split
  · exact fun _ => ‹_›
  · exact fun h => (h rfl).elim

theorem coneCut_mul_coneCut (hab : a ≤ b) :
    coneCut b ⊚ coneCut a = coneCut a := by
  joint_norm
  apply cjoint_congr
  intro s l m k _
  by_cases h : coneOK a s l (waveFreq m k)
  · rw [ite_eq_left h, ite_eq_left (h.mono hab), one_mul]
  · rw [ite_eq_right h, mul_zero]

theorem inCone_coneCut (a : ℝ) (x : Wave) : InCone a (coneCut a x) := by
  rw [InCone, ← (rowFin_coneCut _).mul_ap, coneCut_mul_coneCut le_rfl]

namespace InCone

variable {x : Wave}

theorem mono (hx : InCone a x) (hab : a ≤ b) : InCone b x := by
  rw [← hx.fixed, InCone, ← (rowFin_coneCut _).mul_ap, coneCut_mul_coneCut hab]

theorem map (hx : InCone w x) {T : COp WaveIx WaveIx} (hT : T.RowFin)
    (h : coneCut w ⊚ T = T ⊚ coneCut w) : InCone w (T x) := by
  rw [InCone, ← (rowFin_coneCut _).mul_ap, h, hT.mul_ap, hx.fixed]

theorem reflect (hx : InCone w x) (r) : InCone w (reflectWave r x) :=
  hx.map (rowFin_reflectWave r) (reflectWave_mul_coneCut _ _).symm

theorem map_joint (hx : InCone w x) (f) : InCone w (cjoint f x) :=
  hx.map (rowFin_cjoint f) (by rw [coneCut, spectralCut, csp_eq]; apply cjoint_comm)

theorem map_csp (hx : InCone w x) (f) : InCone w (csp f x) := by
  rw [csp_eq]
  exact hx.map_joint _

theorem project (hx : InCone w x) : InCone w (projectTT x) := by
  rw [projectTT_eq]
  exact hx.map_joint _

theorem to_full (hx : InCone w x) (hw : w < 1) {r A : ℝ}
    (h : Ball (temp r) x A) : Ball (full r) x ((1 + 3 * (1 - w)⁻¹) ^ |r| * A) := by
  rw [← hx.fixed]
  exact (mbd_coneCut_temp_full hw _).ap h

theorem fits_full (hx : InCone w x) (hw : w < 1) {r : ℝ}
    (h : Fits (temp r) x) : Fits (full r) x :=
  (hx.to_full hw h.self).fits

end InCone
end RM

/-! ## The smooth cone cutoff -/

namespace Action

variable {a b : ℝ}

theorem coneSwitch_nonneg (a b s t h) : 0 ≤ coneSwitch a b s t h := by
  rw [coneSwitch]
  split
  · exact Real.smoothTransition.nonneg _
  · exact le_rfl

theorem coneSwitch_le_one (a b s t h) : coneSwitch a b s t h ≤ 1 := by
  rw [coneSwitch]
  split
  · exact Real.smoothTransition.le_one _
  · exact zero_le_one

theorem coneSwitch_one (hab : a < b) {s : Sense} {t h : ℝ}
    (hh : 0 < h) (hinner : |s.val * t - h| ≤ a * h) :
    coneSwitch a b s t h = 1 := by
  rw [coneSwitch, ite_eq_left hh]
  apply Real.smoothTransition.one_of_one_le
  rw [le_div_iff₀ (mul_pos (sub_pos.mpr hab) hh), one_mul, sub_mul]
  exact sub_le_sub le_rfl hinner

theorem coneSwitch_zero (hab : a < b) {s : Sense} {t h : ℝ}
    (houter : b * h ≤ |s.val * t - h|) :
    coneSwitch a b s t h = 0 := by
  rw [coneSwitch]
  split
  · exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr houter) (mul_pos (sub_pos.mpr hab) ‹_›).le)
  · rfl

private theorem coneSwitch_norm_le (a b s t h) :
    ‖(coneSwitch a b s t h : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (coneSwitch_nonneg ..)]
  exact coneSwitch_le_one ..

theorem coneSwitch_cone [Period] (hab : a < b) {s l} {n : ℕ}
    (h : (coneSwitch a b s (tau l) n : ℂ) ≠ 0) :
    coneOK b s l n := by
  by_contra h'
  exact h (by rw [coneSwitch_zero hab (le_of_not_ge h'), Complex.ofReal_zero])

variable [JointAPI] [Period]

section
variable (a b : ℝ)

theorem dag_coneBump : (coneBump a b)† = coneBump a b := by
  rw [coneBump, csp_eq, dag_cjoint]
  exact cjoint_congr fun _ _ _ _ _ => Complex.conj_ofReal _

theorem rowFin_coneBump : (coneBump a b).RowFin := by
  rw [coneBump, csp_eq]
  exact rowFin_cjoint _

theorem colFin_coneBump : (coneBump a b).ColFin :=
  dag_coneBump a b ▸ (rowFin_coneBump a b).dag

theorem cbarMat_coneBump : cbarMat (coneBump a b) = coneBump a b := by
  rw [coneBump, csp_eq, cbarMat_cjoint]
  apply cjoint_congr
  intro s l m k _
  simp only [coneSwitch, Sense.val_neg, tau_neg, neg_mul_neg, Complex.conj_ofReal]

theorem reflectWave_mul_coneBump (r) :
    reflectWave r ⊚ coneBump a b = coneBump a b ⊚ reflectWave r :=
  reflectWave_mul_csp ..

theorem mbd_coneBump_full (r : ℝ) : MBd (full r) (full r) (coneBump a b) 1 := by
  rw [coneBump, csp_eq]
  exact mbd_cjoint_full (fun _ _ _ _ _ => coneSwitch_norm_le ..) r

theorem mbd_coneBump_temp (r : ℝ) : MBd (temp r) (temp r) (coneBump a b) 1 := by
  rw [coneBump, csp_eq]
  exact mbd_cjoint_temp (fun _ _ _ _ _ => coneSwitch_norm_le ..) r

end

theorem mbd_coneBump_temp_full (hab : a < b) (hb : b < 1) (r : ℝ) :
    MBd (temp r) (full r) (coneBump a b) ((1 + 3 * (1 - b)⁻¹) ^ |r|) := by
  rw [coneBump, csp_eq]
  exact mbd_cjoint_temp_full hb (fun _ _ _ _ _ => coneSwitch_norm_le ..)
    (fun _ _ _ _ _ => coneSwitch_cone hab) r

theorem coneBump_inner (hab : a < b) :
    coneBump a b ⊚ coneCut a = coneCut a := by
  rw [coneBump]
  joint_norm
  apply cjoint_congr
  intro s l m k _
  split
  · rename_i h
    rw [coneSwitch_one hab (waveFreq_pos m k) h, Complex.ofReal_one, one_mul]
  · rw [mul_zero]

theorem coneBump_outer (hab : a < b) :
    coneCut b ⊚ coneBump a b = coneBump a b := by
  rw [coneBump]
  joint_norm
  apply cjoint_congr
  intro s l m k _
  split
  · rw [one_mul]
  · rename_i h
    rw [zero_mul]
    exact (not_ne_iff.mp (mt (coneSwitch_cone hab) h)).symm

theorem coneBump_fixed (hab : a < b) {x : Wave} (hx : InCone a x) :
    coneBump a b x = x := by
  rw [← hx.fixed, ← (rowFin_coneBump a b).mul_ap, coneBump_inner hab]

theorem inCone_coneBump (hab : a < b) (x : Wave) :
    InCone b (coneBump a b x) := by
  rw [InCone, ← (rowFin_coneCut _).mul_ap, coneBump_outer hab]

end Action

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
