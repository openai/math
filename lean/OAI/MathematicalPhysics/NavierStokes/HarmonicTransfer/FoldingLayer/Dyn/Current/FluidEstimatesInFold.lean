module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.Dyn.Current.Pose
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.DeckChart.Hydro
public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.NearlyInternalCalculus
import OAI.Analysis.AsymptoticField.Homotopy
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.Dyn.Solver.SolverBasic
import OAI.Analysis.AsymptoticField.PlanarIsometry.Symmetry

/-!
# Fluid estimates in a fold

## Vorticity

Vorticity is obtained from the label covector by exterior differentiation
and transport as a two-form. Or equivalently, vorticity pulls back on the
clear region to the exterior derivative.

This file establishes properties and estimates of both vorticity
and the resulting Biot–Savart velocity.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.ConormalBounds
open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SpatialIntegral OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace HarmonicTransfer.FoldingLayer.Dyn.Current
open Analysis.AsymptoticField Set Filter
open scoped FastCol Matrix
open scoped Topology

variable [Scale]

@[expose] public section
variable [Params] [Setup]

/-- Label covector and label vorticity. -/
def alpha (s : Scene) := s.u.alpha

def curl (s : Scene) := ccurl univ (alpha s)

/-- Physical vorticity times q. -/
def Omega (s : Scene) := (chart s).push (omega s)

/-- Mass budget through the step. -/
def budget (s : Scene) := ‖q s‖ * quiet

omit [Params] [Setup] in
lemma alpha_eq (s x) : alpha s x = ![mer s x, ang s x, 0] := rfl

lemma alpha_T (s x) : alpha s x ⬝ᵥ T s x = mer s x := by
  simp [T, leaf, alpha_eq, dotProduct, Fin.sum_univ_three]

omit [Params] [Setup] in
lemma alpha_angle (s x) : alpha s x ⬝ᵥ asymptoticUnitVec 1 =
    ang s x := by simp [asymptoticUnitVec, alpha_eq]

omit [Params] [Setup] in
lemma alpha_vert (s x) : alpha s x ⬝ᵥ asymptoticUnitVec 2 = 0 := by simp [asymptoticUnitVec, alpha_eq]

section

variable {s} (hs : Scene.Ready s)
include hs

lemma regular_alpha : Regular (alpha s) :=
  Solver.regular_alpha (silk_mer.reg hs) (silk_ang.reg hs)

lemma div_curl (x) : cdiv univ (curl s) x = 0 :=
  ((regular_alpha hs).regAt univ_mem).cdiv_ccurl

lemma curl_zero {x} (hx : level s x < 60) : curl s x = 0 := hs.box.vacancy hx

omit hs [Params] [Setup] in
private lemma shear_formula (a b c d : 𝓡) :
    ![-a, b, c] = b • asymptoticUnitVec 1 - a • ![1, 0, d] + (c + d * a) • asymptoticUnitVec 2 := by
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
  fin_cases i <;> simp [asymptoticUnitVec, mul_comm]

lemma curl_eq (x) :
    curl s x = vert mer s x • asymptoticUnitVec 1 -
      vert ang s x • T s x + shear s x • asymptoticUnitVec 2 := by
  have e : curl s x =
      ![-vert ang s x, vert mer s x, cv (fun _ => asymptoticUnitVec 0) (ang s) x - around mer s x] :=
    Solver.curl_alpha (silk_mer.reg hs) (silk_ang.reg hs) x
  have hs' : shear s x = cv (fun _ => asymptoticUnitVec 0) (ang s) x - around mer s x +
      slope s x * vert ang s x := by
    simp only [shear, front, T, cv_leaf, uu, vert, smul_eq_mul]
    abel
  rw [e, hs']; exact shear_formula ..

lemma omega_eq (x) :
    omega s x = (jac s x)⁻¹ • (DZ s x *ᵥ curl s x) := by
  rw [curl_eq hs]
  simp only [omega, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul,
    DZ_front, DZ_side, DZ_vert]

lemma omega_zero {x} (hx : level s x < 60) : omega s x = 0 := by
  rw [omega_eq hs, curl_zero hs hx, Matrix.mulVec_zero, smul_zero]

end

lemma silk_shear [FarApart] : Silk shear (mFlip + aFlip) :=
  silk_ang.front.sub silk_mer.around

variable [FarApart]

lemma silk_omega : Silk omega aFlip rough :=
  silk_jac_inv.smul
    (((silk_mer.vert.smul_left silk_side).sub (silk_ang.vert.smul_left silk_forward)).add
      ((silk_shear.smul silk_vert_Z).mono one_lt_rough.le))

section

variable {s} (hs : Scene.Ready s)
include hs

lemma ink_omega : (chart s).Ink (omega s) :=
  silk_omega.ink hs rfl (fun _ hx => omega_zero hs (hx.trans (by norm_num)))

lemma active : (chart s).Active (omega s) :=
  ⟨good hs, ink_omega hs, omega_zero hs⟩

lemma regular_Omega : Regular (Omega s) :=
  (ink_omega hs).regular_push (good hs)

lemma eval_Omega {x} (hx : 1 ≤ level s x) :
    Omega s (Z s x) = omega s x :=
  (ink_omega hs).eval (good hs) hx

lemma pull_Omega {x} (hx : 1 ≤ level s x) :
    (DZ s x).adjugate *ᵥ Omega s (Z s x) = curl s x := by
  rw [eval_Omega hs hx, omega_eq hs, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    det_DZ hs hx, inv_smul_smul₀ (jac_ne hs x)]

lemma div_Omega (y) : cdiv univ (Omega s) y = 0 := by
  have hy : y ∈ (chart s).patch ∪ (chart s).exterior := by rw [DeckChart.cover]; trivial
  rcases hy with ⟨x, (hx : 1 < level s x), rfl⟩ | hy
  · have eq : (fun z => (DZ s z).adjugate *ᵥ Omega s (Z s z)) =ᶠ[𝓝 x] curl s :=
      (near_gt hs hx).mono fun _ hz => pull_Omega hs hz.le
    apply (mul_eq_zero.mp _).resolve_left (det_DZ_ne hs hx.le)
    exact (cdiv_pull (((regular_Z hs).regAt univ_mem)) ((regular_Omega hs).regAt univ_mem)).symm.trans
      ((cdiv_congr eq).trans (div_curl hs x))
  · exact (cdiv_congr ((ink_omega hs).off_germ (good hs) hy)).trans (cdiv_const ..)

end

lemma test {s} (hs : Scene.Plot s) :
    DeckChart.Test (fun z => chart (s z)) (fun z => omega (s z)) :=
  ⟨fun _ h => active (hs.ready h), fun _ h => plot_level hs h, plot_Z hs, silk_omega.disc hs⟩

end

/-!
## Estimating wind by a potential

Cut off the label potential and export it to space ($p$).
Its curl agrees with vorticity except in a buffer; the error there
is itself controlled like a potential (no vertical frequency loss), since it
comes from differentiating the cutoff. Thus we can bound the
Biot–Savart field both uniformly and at a distance by mass.
-/

section

variable [Params] [Setup]

/-- A common size majorant in labels. -/
def sash (s : Scene) (x : Lab) := |mer s x| + |ang s x|

def liner (s : Scene) (x : Lab) := cut 4 s x • potential s x

def vault (s : Scene) := (chart s).push (liner s)

/-- Physical error field. -/
def correction (s : Scene) := ccurl univ (vault s) - Omega s

omit [Params] [Setup] in
lemma mer_sash (s x) : ‖mer s x‖ ≤ ‖sash s x‖ :=
  (norm_abs_eq_norm _).symm.trans_le
    (norm_mono (abs_nonneg _) (le_add_of_nonneg_right (abs_nonneg _)))

omit [Params] [Setup] in
lemma ang_sash (s x) : ‖ang s x‖ ≤ ‖sash s x‖ :=
  (norm_abs_eq_norm _).symm.trans_le
    (norm_mono (abs_nonneg _) (le_add_of_nonneg_left (abs_nonneg _)))

section

variable {s} (hs : Scene.Ready s)
include hs

lemma ni_sash : NearlyInternal (sash s) :=
  (silk_mer.reg hs).ni.abs.add (silk_ang.reg hs).ni.abs

lemma per_sash : Per (sash s) := by
  intro x k hk; unfold sash
  rw [silk_mer.per hs _ _ hk, silk_ang.per hs _ _ hk]

lemma le_sash (x) : ‖sash s x‖ ≤ 1 :=
  um_add ((norm_abs_eq_norm _).trans_le (silk_mer.le hs x))
    ((norm_abs_eq_norm _).trans_le (silk_ang.le hs x))

lemma mass_sash : mass (sash s) ≤ budget s := by
  have hv {f : Lab → 𝓡} (h : NearlyInternal f) : mass (fun x => |f x|) ≤ mass f :=
    mass_mono h.abs h (fun _ => (norm_abs_eq_norm _).le)
  have hm := (silk_mer.reg hs).ni
  have ha := (silk_ang.reg hs).ni
  exact (mass_add hm.abs ha.abs).trans (max_le
    ((hv hm).trans hs.box.mass_mer) ((hv ha).trans hs.box.mass_ang))

end

omit [Params] [Setup] in
lemma pull_dot (M : Matrix (Fin 3) (Fin 3) 𝓡) (z v : AsymptoticVector3) :
    (Mᵀ *ᵥ z) ⬝ᵥ v = z ⬝ᵥ M *ᵥ v := by rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]

lemma pull_potential {s} (hs : Scene.Ready s) {x} (hx : 1 ≤ level s x) :
    (DZ s x)ᵀ *ᵥ potential s x = alpha s x := by
  have p := pairs hs hx
  apply test_frame s x
  · rw [pull_dot, DZ_front, potential, alpha_T]
    simp [p.iu, p.ju]
  · rw [pull_dot, DZ_side, potential, alpha_angle]
    simp [p.iv, p.jv]
  · rw [pull_dot, DZ_vert, vert_Z_eq hs, dotProduct_smul, potential, alpha_vert]
    simp [p.iw, p.jw]

variable [FarApart]

lemma silk_potential : Silk potential 0 :=
  (silk_mer.smul silk_frontDual).add (silk_ang.smul silk_sideDual)

lemma silk_liner : Silk liner 0 := (silk_cut 4).smul silk_potential

open DeckChart

section
variable {s} (hs : Scene.Ready s)
include hs

lemma potential_sash (x) : ‖potential s x‖ ≤ ‖sash s x‖ :=
  um_add (um_smul_right (mer_sash ..) (silk_frontDual.le hs x))
    (um_smul_right (ang_sash ..) (silk_sideDual.le hs x))

lemma ink_liner : (chart s).Ink (liner s) :=
  silk_liner.ink hs rfl (fun _ hx => by rw [liner, cut_zero (hx.le.trans (by norm_num)), zero_smul])

lemma eval_vault {x} (hx : 1 ≤ level s x) : vault s (Z s x) = liner s x :=
  (ink_liner hs).eval (good hs) hx

lemma small_vault : (chart s).Small (sash s) (vault s) where
  reg := (ink_liner hs).regular_push (good hs)
  detect hy := by
    obtain ⟨x, hx, rfl, _⟩ := (ink_liner hs).on hy
    exact ⟨x, hx, rfl, (eval_vault hs (one_le_two.trans hx)).symm ▸
      um_smul_left ((silk_cut 4).le hs x) (potential_sash hs x)⟩

lemma pull_vault {x} (hx : 1 ≤ level s x) :
    (DZ s x)ᵀ *ᵥ vault s (Z s x) = cut 4 s x • alpha s x := by
  rw [eval_vault hs hx, liner, Matrix.mulVec_smul, pull_potential hs hx]

lemma regular_correction : Regular (correction s) :=
  ((small_vault hs).reg.ccurl uniqueDiffOn_univ).sub (regular_Omega hs)

lemma pull_correction {x} (hx : 1 < level s x) :
    (DZ s x).adjugate *ᵥ correction s (Z s x) =
      cgrad univ (cut 4 s) x ⨯₃ alpha s x := by
  have hc : cut 4 s x • ccurl univ (alpha s) x = curl s x := by
    rcases lt_or_ge (level s x) 60 with he | he
    · change _ • curl s x = _
      rw [curl_zero hs he, smul_zero]
    rw [cut_one (le_trans (by norm_num) he), one_smul]; rfl
  have hp : (DZ s x).adjugate *ᵥ ccurl univ (vault s) (Z s x) =
      ccurl univ (fun z => cut 4 s z • alpha s z) x :=
    (ccurl_pull ((regular_Z hs).regAt univ_mem) ((small_vault hs).reg.regAt univ_mem)).symm.trans
      (ccurl_congr ((near_gt hs hx).mono fun _ hz => pull_vault hs hz.le))
  rw [correction, Pi.sub_apply, Matrix.mulVec_sub, hp, pull_Omega hs hx.le,
    RegularAt.ccurl_smul ((silk_cut 4).germ hs x) ((regular_alpha hs).regAt univ_mem),
    hc, add_sub_cancel_right]

omit [FarApart] in
lemma norm_pull {x} (hx : 1 ≤ level s x) (v) :
    ‖(DZ s x).adjugate *ᵥ v‖ = ‖v‖ := by
  have he (w) : ‖DZ s x *ᵥ w‖ = ‖w‖ := by
    rw [DZ, jacobianWithin_mulVec]
    exact (good hs).iso hx w
  rw [← he (_ *ᵥ _), Matrix.mulVec_mulVec, Matrix.mul_adjugate,
    Matrix.smul_mulVec, Matrix.one_mulVec, norm_smul, det_DZ hs hx, norm_jac hs, one_mul]

lemma correction_exterior {y} (hy : y ∈ (chart s).exterior) : correction s y = 0 :=
  sub_eq_zero.mpr ((ccurl_congr ((ink_liner hs).off_germ (good hs) hy)).trans
    ((ccurl_const ..).trans ((ink_omega hs).off hy).symm))

omit hs [Params] [Setup] [FarApart] in
lemma alpha_sash (s x) : ‖alpha s x‖ ≤ ‖sash s x‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  rw [alpha_eq]
  fin_cases i
  · exact mer_sash ..
  · exact ang_sash ..
  · exact norm_zero.trans_le (norm_nonneg _)

lemma small_correction : (chart s).Small (sash s) (correction s) where
  reg := regular_correction hs
  detect {y} hy := by
    have h : y ∉ (chart s).exterior := fun he => hy (correction_exterior hs he)
    obtain ⟨x, hx, rfl⟩ := notMem_compl_iff.mp h
    refine ⟨x, hx, rfl, ?_⟩
    have hx' : 1 < level s x := one_lt_two.trans_le hx
    change ‖correction s (Z s x)‖ ≤ _
    rw [← norm_pull hs hx'.le, pull_correction hs hx']
    exact cross_bound
      ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i =>
        ((bl_cut hs 4).lip.cd x (asymptoticUnitVec i)).trans_eq (norm_asymptoticUnitVec i))
          (alpha_sash s x)

/-- In the main layer the correction is absent. -/
lemma curl_vault {x} (hx : 5 < level s x) :
    ccurl univ (vault s) (Z s x) = Omega s (Z s x) := by
  have hx' : 1 < level s x := lt_trans (by norm_num) hx
  have e : cut 4 s =ᶠ[𝓝 x] fun _ => 1 :=
    (near_gt hs hx).mono fun _ hz => cut_one (le_trans (by norm_num) hz.le)
  apply sub_eq_zero.mp
  change correction s (Z s x) = 0
  rw [← norm_eq_zero, ← norm_pull hs hx'.le, pull_correction hs hx',
    cgrad_congr e, cgrad_const, map_zero]
  simp

lemma eq_vault {x} (hx : 5 ≤ level s x) : vault s (Z s x) = potential s x := by
  rw [eval_vault hs (le_trans (by norm_num) hx), liner, cut_one (le_trans (by norm_num) hx),
    one_smul]

/-! ### The wind -/

omit [FarApart] in
lemma bd_Omega : BoundedSupport (Omega s) := (good hs).bounded_push _

variable [NearlyInternal.ColKernelTheory]

public lemma regular_wind : Regular (wind s) :=
    NearlyInternal.cBs_op.reg (regular_Omega hs) (bd_Omega hs)

lemma curl_wind : ccurl univ (wind s) = Omega s :=
  (NearlyInternal.ccurl_cBs (regular_Omega hs) (bd_Omega hs)).trans
    (NearlyInternal.cLeray_of_cdiv_zero (regular_Omega hs) (bd_Omega hs) (funext (div_Omega hs)))

lemma div_wind : cdiv univ (wind s) = 0 := NearlyInternal.cdiv_cBs (regular_Omega hs) (bd_Omega hs)

lemma wind_decomp : wind s = NearlyInternal.cLeray (vault s) - NearlyInternal.cBs (correction s) := by
  have p := small_vault hs
  have n := small_correction hs
  apply eq_sub_iff_add_eq'.mpr
  change NearlyInternal.cBs (correction s) + NearlyInternal.cBs (Omega s) = _
  rw [← NearlyInternal.cBs_op.add n.reg (regular_Omega hs) (n.bounded (good hs)) (bd_Omega hs),
    correction, sub_add_cancel, NearlyInternal.cBs_ccurl p.reg (p.bounded (good hs))]

public lemma bound_wind (y) : ‖wind s y‖ ≤ 1 := by
  have p := small_vault hs
  have n := small_correction hs
  rw [wind_decomp hs, Pi.sub_apply]
  apply um_sub
  · exact NearlyInternal.cLeray_op.contraction p.reg (p.bounded (good hs)) (p.le (le_sash hs)) y
  · have hc : Function.support (correction s) ⊆ Metric.closedBall 0 1 :=
      fun z hz => mem_closedBall_zero_iff.mpr
        (le_of_not_gt (fun h => hz (n.supp (good hs) z h)))
    simpa only [Real.one_rpow, mul_one] using
      NearlyInternal.cBs_op.norm n.reg zero_lt_one hc (n.le (le_sash hs)) y (.inl (by norm_num))

public lemma distant_wind {y} (hy : (chart s).Far 2 y) : ‖wind s y‖ ≤ budget s := by
  rw [wind_decomp hs, Pi.sub_apply]
  apply le_trans _ (mass_sash hs)
  exact um_sub
    (distant (good hs) (small_vault hs) (per_sash hs) (ni_sash hs) hy).2
    (distant (good hs) (small_correction hs) (per_sash hs) (ni_sash hs) hy).1

end

/-! ### Symbol estimates of the local wind -/

section

variable {s t} (hs : Scene.Ready s) (ht : Scene.Ready t)
  {g} (h : s.Rotates t g)
include hs ht h

omit [FarApart] in
lemma turn_Z (x) : Z t (turn g x) = g.act (Z s x) := by
  simp [silk_Z.rotates hs ht h]

lemma turn_Omega (y) : Omega t (g.act y) = g.sign • g.act (Omega s y) := by
  by_cases hy : ∃ x, 1 ≤ level s x ∧ Z s x = y
  · obtain ⟨x, hx, rfl⟩ := hy
    have ht' : 1 ≤ level t (turn g x) := (rotates_level h x).symm ▸ hx
    rw [← turn_Z hs ht h, eval_Omega ht ht', eval_Omega hs hx]
    exact silk_omega.rotates hs ht h x
  have e : Omega s y = 0 := by
    by_contra hn
    obtain ⟨x, hx, rfl, _⟩ := push_ne hn
    exact hy ⟨x, hx, rfl⟩
  rw [e, map_zero, smul_zero]
  by_contra hn
  obtain ⟨x, hx, he, _⟩ := push_ne hn
  refine hy ⟨turn g⁻¹ x, ?_, g.injective_act ?_⟩
  · rwa [← rotates_level h, turn_inv]
  · rwa [← turn_Z hs ht h, turn_inv]

lemma turn_wind [NearlyInternal.ColKernelTheory] (y) : wind t (g.act y) = g.act (wind s y) := by
  have hm z : Omega t (g.mat *ᵥ z + 0) = g.sign • (g.mat *ᵥ Omega s z) := by
    rw [add_zero, g.mulVec_mat, g.mulVec_mat, turn_Omega hs ht h]
  have hv := NearlyInternal.cBs_rigid g.transpose_mat_mul 0 g.sign
    (regular_Omega hs) (bd_Omega hs) (regular_Omega ht) (bd_Omega ht) hm y
  simp [O2.mulVec_mat, O2.det_mat] at hv
  exact hv

end

variable [NearlyInternal.ColKernelTheory]

lemma ni_wind {P : Type} {P₀ : ℕ → Type} [Model P P₀]
    {s} {D : Set P} (hs : Scene.Family s D) :
    NearlyInternalOn (fun p => wind (s p.1) p.2) (D ×ˢ univ) := by
  have h : NearlyInternalOn (fun p => Omega (s p.1) p.2) (D ×ˢ univ) :=
    ni_push (c := fun z => chart (s z)) (f := fun z => omega (s z))
      (fun _ hz => good (hs.ready hz)) (ni_level hs) (ni_Z hs)
      (fun _ hz => ink_omega (hs.ready hz)) (silk_omega.ni hs)
  have e : (fun p => wind (s p.1) p.2) =
      NearlyInternal.cSpatial NearlyInternal.cBs
        (fun p : P × AsymptoticVector3 => Omega (s p.1) p.2) := rfl
  rw [e]
  exact NearlyInternal.niOn_cBs h ⟨1, fun _ hz _ hy => by_contra fun hn =>
    hy.not_ge (mem_closedBall_zero_iff.mp ((good (hs.ready hz)).support_push _ hn))⟩

lemma silk_local : Silk localWind 0 where
  layer {s} hs := (active hs).con hs.frame (silk_Z.layer hs) (silk_omega.layer hs)
    ⟨pose s, base_pose hs, rfl⟩ (bound_wind hs) ((silk_cut 6).layer hs)
    (fun _ hx => cut_zero hx.le)
  ni {P P₀ _ D s} hs := ((silk_cut 6).ni hs).smul
    (ni_uncurry_after (fun z => wind (s z)) (fun z => Z (s z)) (ni_wind hs) (ni_Z hs))
  disc {s} hs x := by
    rcases le_or_gt 4 (level (s 0) x) with hx | hx
    · exact ((silk_cut 6).disc hs x).smul ((test hs).deformation.disc_site hx)
    · exact (Disc.const (0 : AsymptoticVector3)).congr fun z hz => by
        have h : level (s z) x ≤ 6 := by rw [plot_level hs hz]; exact hx.le.trans (by norm_num)
        rw [localWind, cut_zero h, zero_smul]
  flip hs x := by simp [localWind, (silk_cut _).flip hs, silk_Z.flip hs]
  rotates hs ht _ h x := by
    simp [localWind, (silk_cut _).rotates hs ht h, turn_Z hs ht h, turn_wind hs ht h]

public lemma silk_speedX : Silk speedX mFlip :=
  (silk_cut 10).mul (silk_frontDual.dot silk_local)

public lemma silk_speedY : Silk speedY aFlip :=
  (silk_cut 10).mul (silk_sideDual.dot silk_local)

public lemma silk_rise : Silk rise mFlip :=
  (silk_cut 10).mul (silk_normal.dot silk_local)

end

/-!
## Tame derivatives in the folding layer

In the bulk of the layer we have bounds on the wind derivatives along
the two tangential directions. Together with the div/curl identities,
this has three important consequences:

* Control of the normal component even after vertical differentiation,
  thus control of the vertical derivative of `rise`.
* At a point with small vorticity, all derivatives are bounded (first
  derivatives, with "small" here allowing the q factor).
* Comparing the wind with the label potential: when we pair specifically
  with a tangential test, we can replace the vertical derivative of the
  wind by the vertical derivative of the potential (up to a bounded
  error). This is crucial in the gauge cancellation.
-/

open scoped Matrix.Norms.Elementwise

structure Tame (L : Matrix (Fin 3) (Fin 3) 𝓡) (n : AsymptoticVector3) : Prop where
  tangent {p} (h : n ⬝ᵥ p = 0) : ‖L *ᵥ p‖ ≤ ‖p‖
  normal (h : L.trace = 0) {z : AsymptoticVector3} (hz : ‖z‖ ≤ 1) : ‖n ⬝ᵥ L *ᵥ z‖ ≤ 1

namespace Tame

variable {L : Matrix (Fin 3) (Fin 3) 𝓡} {n : AsymptoticVector3}

lemma of_basis {u v w i j} (hb : FrameBounds u v w i j n)
    (hu : ‖L *ᵥ u‖ ≤ 1) (hv : ‖L *ᵥ v‖ ≤ 1) :
    Tame L n where
  tangent {p} hp := by
    conv_lhs => rw [hb.split p, hp, zero_smul, add_zero, Matrix.mulVec_add,
      Matrix.mulVec_smul, Matrix.mulVec_smul]
    exact um_add (um_smul_right (dot_bound hb.le_i le_rfl) hu)
      (um_smul_right (dot_bound hb.le_j le_rfl) hv)
  normal h z hz := by
    rw [← hb.trace] at h
    have hw : ‖n ⬝ᵥ L *ᵥ w‖ ≤ 1 := by
      rw [eq_neg_of_add_eq_zero_right h, norm_neg]
      exact um_add (dot_bound hb.le_i hu) (dot_bound hb.le_j hv)
    rw [hb.split z]
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul]
    exact um_add (um_add
      (um_mul_left (dot_bound hb.le_i hz) (dot_bound hb.le_n hu))
      (um_mul_left (dot_bound hb.le_j hz) (dot_bound hb.le_n hv)))
      (um_mul_left (dot_bound hb.le_n hz) hw)

lemma split (hn : ‖n‖ = 1) {v : AsymptoticVector3} (hv : ‖v‖ ≤ 1) :
    ∃ (p : AsymptoticVector3) (c : 𝓡), v = p + c • n ∧ n ⬝ᵥ p = 0 ∧ ‖p‖ ≤ 1 ∧ ‖c‖ ≤ 1 := by
  let c := (n ⬝ᵥ v) / (n ⬝ᵥ n)
  have e : ‖n ⬝ᵥ n‖ = 1 := by rw [norm_dotProduct_self, hn, one_pow]
  have hc : ‖c‖ ≤ 1 := by unfold c; rw [norm_div, e, div_one]; exact dot_bound hn.le hv
  refine ⟨v - c • n, c, (sub_add_cancel ..).symm, ?_, um_sub hv (um_smul_left hc hn.le), hc⟩
  rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
  unfold c
  rw [div_mul_cancel₀ _ (norm_pos_iff.mp (one_pos.trans_eq e.symm)), sub_self]

lemma calm_bound (h : Tame L n) (hn : ‖n‖ = 1) (ht : L.trace = 0)
    {A} (ha : 1 ≤ A) (hx : ‖axial L‖ ≤ A) : ‖L‖ ≤ A := by
  refine (Matrix.norm_le_iff (zero_le_one.trans ha)).mpr fun i j => ?_
  have b (v z : AsymptoticVector3) (hv : ‖v‖ ≤ 1) (hz : ‖z‖ ≤ 1) : ‖v ⬝ᵥ L *ᵥ z‖ ≤ A := by
    obtain ⟨p, c, rfl, hp, hp', hc⟩ := split hn hv
    rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
    refine um_add ?_ ((um_mul_left hc (h.normal ht hz)).trans ha)
    rw [sub_eq_iff_eq_add.mp (dot_cross_axial L z p).symm]
    exact um_add (dot_bound (cross_bound hz hp') hx)
      (dot_bound hz (((h.tangent hp).trans hp').trans ha))
  simpa [asymptoticUnitVec] using b (asymptoticUnitVec i) (asymptoticUnitVec j)
    (norm_asymptoticUnitVec i).le (norm_asymptoticUnitVec j).le

lemma compare (h : Tame L n) {M} (h' : Tame M n)
    (e : axial L = axial M) {p} (hp : n ⬝ᵥ p = 0) {z} (hz : ‖z‖ ≤ 1) :
    ‖p ⬝ᵥ L *ᵥ z - p ⬝ᵥ M *ᵥ z‖ ≤ ‖p‖ := by
  rw [sub_eq_iff_eq_add.mp (dot_cross_axial L z p).symm,
    sub_eq_iff_eq_add.mp (dot_cross_axial M z p).symm, e, add_sub_add_left_eq_sub]
  exact um_sub (dot_bound hz (h.tangent hp)) (dot_bound hz (h'.tangent hp))

end Tame

section Layer

open DeckChart

variable [Params] [Setup]

def jacAt (v : AsymptoticVector3 → AsymptoticVector3)
    (s : Scene) (x : Lab) := jacobianWithin univ v (Z s x)

/-- Physical field controlled on the main layer by a label field. -/
structure From (s : Scene) (v : AsymptoticVector3 → AsymptoticVector3)
    (f : Sheet AsymptoticVector3) : Prop where
  reg : Regular v
  silk : Silk f 0
  eq (x) (hx : 8 < level s x) : v (Z s x) = f s x

namespace From

variable {s : Scene} {x v f} (h : From s v f)
  (hs : s.Ready) (hx : 8 < level s x)
include h hs hx

lemma deriv (d) : jacAt v s x *ᵥ (DZ s x *ᵥ d) = fderiv 𝓡 (f s) x d := by
  have e : v ∘ Z s =ᶠ[𝓝 x] f s :=
    (near_gt hs hx).mono fun y hy => h.eq y hy
  rw [jacAt, DZ, Matrix.mulVec_mulVec, ← jacobianWithin_comp ((h.reg.regAt univ_mem).diff)
    ((regular_Z hs).regAt univ_mem).diff, jacobianWithin_mulVec, dirDerivWithin_univ, e.fderiv_eq]

lemma vertical : vert f s x = jacAt v s x *ᵥ vert Z s x := by
  rw [← DZ_vert, h.deriv hs hx]; rfl

lemma tame [FarApart] : Tame (jacAt v s x) (normal s x) := by
  apply Tame.of_basis (basis hs (le_trans (by norm_num) hx.le))
  · rw [← DZ_front, h.deriv hs hx]
    exact h.silk.front.le hs x
  · rw [← DZ_side, h.deriv hs hx]
    exact h.silk.around.le hs x

end From

variable [FarApart] {s} (hs : Scene.Ready s)
include hs

lemma from_vault : From s (vault s) potential :=
  ⟨(small_vault hs).reg, silk_potential, fun _ hx => eq_vault hs (le_trans (by norm_num) hx.le)⟩

variable [NearlyInternal.ColKernelTheory]

lemma trace_wind (x) : (jacAt (wind s) s x).trace = 0 := by
  rw [jacAt, trace_jacobianWithin, div_wind hs]; rfl

lemma axial_wind (x) : axial (jacAt (wind s) s x) = Omega s (Z s x) := by
  rw [jacAt, ← ccurl_eq_axial, curl_wind hs]

lemma from_wind : From s (wind s) localWind :=
  ⟨regular_wind hs, silk_local, fun _ hx => by
    rw [localWind, cut_one (le_trans (by norm_num) hx.le), one_smul]⟩

variable {x} (hx : 8 < level s x)
include hx

lemma tame_normal : ‖normal s x ⬝ᵥ vert localWind s x‖ ≤ 1 := by
  rw [(from_wind hs).vertical hs hx]
  exact ((from_wind hs).tame hs hx).normal (trace_wind hs x) (silk_vert_Z.le hs x)

lemma replace_wind {p} (hp : normal s x ⬝ᵥ p = 0) :
    ‖p ⬝ᵥ vert localWind s x - p ⬝ᵥ vert potential s x‖ ≤ ‖p‖ := by
  rw [(from_wind hs).vertical hs hx, (from_vault hs).vertical hs hx]
  refine ((from_wind hs).tame hs hx).compare ((from_vault hs).tame hs hx) ?_ hp
    (silk_vert_Z.le hs x)
  rw [axial_wind hs, jacAt, ← ccurl_eq_axial, curl_vault hs (lt_trans (by norm_num) hx)]

lemma calm_layer {A} (hA : 1 ≤ A) (hw : ‖Omega s (Z s x)‖ ≤ A) :
    ‖jacAt (wind s) s x‖ ≤ A :=
  ((from_wind hs).tame hs hx).calm_bound (basis hs (le_trans (by norm_num) hx.le)).unit
    (trace_wind hs x) hA (by rwa [axial_wind hs])

end Layer

open DeckChart

lemma jac_bound {v : AsymptoticVector3 → AsymptoticVector3} {y} (hv : RegularAt v y)
    (hb : ∀ z, ‖v z‖ ≤ 1)
    (h : ∀ d : AsymptoticVector3, ‖d‖ ≤ 1 → Disc (fun t => v (y + t • d))) :
    ‖jacobianWithin univ v y‖ ≤ 1 := by
  refine (Matrix.norm_le_iff zero_le_one).mpr fun i j => ?_
  rw [jacobianWithin_apply]
  apply (norm_le_pi_norm _ i).trans
  rw [← (hasDerivAt_dirDerivWithin_line hv.diff (asymptoticUnitVec j)).deriv]
  exact ((h _ (norm_asymptoticUnitVec j).le).bdisc (fun _ _ => hb _)).norm_deriv_le (by simp)

variable [Params] [Setup] [FarApart]

omit [FarApart] in
public lemma far_split {s} (hs : Scene.Ready s) (y) :
    (∃ x, 20 < level s x ∧ Z s x = y) ∨ (chart s).Far 22 y := by
  refine or_iff_not_imp_left.mpr fun h x hx => le_of_not_gt fun hy => h ?_
  obtain ⟨z, he, hz⟩ := (good hs).reach (le_trans (by norm_num) hx) hy
  exact ⟨z, (good hs).move' (hz.trans_lt hy) (le_trans (by norm_num) hx), he⟩

section Calm
variable [NearlyInternal.ColKernelTheory]

section
variable {s} (hs : Scene.Ready s)
include hs

public lemma calm_wind {y} (hy : ‖Omega s y‖ ≤ ‖q s‖) : ‖jacobianWithin univ (wind s) y‖ ≤ ‖q s‖ := by
  have hp : 1 ≤ ‖q s‖ := hs.data.norm_q_lb
  rcases far_split hs y with ⟨x, hx, rfl⟩ | h
  · exact calm_layer hs (lt_trans (by norm_num) hx) hp hy
  · have ht : Test (fun _ => chart s) (fun _ => omega s) :=
      ⟨fun _ _ => active hs, fun _ _ => rfl, fun _ => .const _, fun _ => .const _⟩
    exact (jac_bound ((regular_wind hs).regAt univ_mem) (bound_wind hs)
      (fun _ hd => ht.deformation.disc_far h (WDisc.line y hd))).trans hp

lemma speed_deriv {p} {f : Sheet AsymptoticVector3} (hf : Silk f p) {x} (hd : ‖vert f s x‖ ≤ 1) :
    ‖vv (fun y => cut 10 s y * (f s y ⬝ᵥ localWind s y)) x -
      cut 10 s x * (f s x ⬝ᵥ vert localWind s x)‖ ≤ 1 := by
  rw [vv_eq (((silk_cut 10).dc_vert hs x).mul
    ((hf.dc_vert hs x).dot (silk_local.dc_vert hs x))),
    mul_add, ← add_assoc, add_sub_cancel_right]
  exact um_add
    (um_mul_left (vert_cut_le hs 10 x) (dot_bound (hf.le hs x) (silk_local.le hs x)))
    (um_mul_left ((silk_cut 10).le hs x) (dot_bound hd (silk_local.le hs x)))

lemma normal_cut (x) :
    ‖cut 10 s x * (normal s x ⬝ᵥ vert localWind s x)‖ ≤ 1 := by
  rcases lt_or_ge 8 (level s x) with hx | hx
  · exact um_mul_left ((silk_cut 10).le hs x) (tame_normal hs hx)
  · rw [cut_zero (hx.trans (by norm_num)), zero_mul, norm_zero]; exact zero_le_one

lemma rise_le (x) : ‖vert rise s x‖ ≤ 1 := by
  rw [← sub_add_cancel (vert rise s x) (cut 10 s x * _)]
  exact um_add (speed_deriv hs silk_normal (vert_normal_le hs x)) (normal_cut hs x)

end

public lemma silk_vert_rise : Silk (vert rise) 0 :=
  silk_rise.vert.refine_bound (fun _ => rise_le)

end Calm

/-! ### Energy cancellation

The normal component of the potential contributes only tame errors;
for the tangent component we use the replacement just proved, which
makes the leading term of mer ∂v(speedX) + ang ∂v(speedY)
a perfect vertical derivative.
-/

lemma normal_unit {s} (hs : Scene.Ready s) (x) :
    ‖normSq normal s x‖ = 1 :=
  norm_normSq silk_normal hs fun hx => (basis hs hx).unit

lemma silk_coefficient : Silk coefficient mFlip :=
  (silk_normal.dot silk_potential).div silk_normal.normSq (fun _ hs x => (normal_unit hs x).ge)

lemma silk_plane : Silk plane 0 :=
  silk_potential.sub (silk_coefficient.smul silk_normal)

public lemma silk_energy : Silk energy 0 :=
  (silk_cut 10).mul ((silk_plane.dot silk_plane).div
    (.scalar (norm_ofNat_col 2).le) (fun _ _ _ => (norm_ofNat_col 2).ge))

section

variable {s} (hs : Scene.Ready s)
include hs

lemma coefficient_bound (x) : ‖coefficient s x‖ ≤ ‖sash s x‖ := by
  rw [coefficient, norm_div, normal_unit hs, div_one]
  exact dot_bound (silk_normal.le hs x) (potential_sash hs x)

lemma plane_bound (x) : ‖plane s x‖ ≤ ‖sash s x‖ :=
  um_sub (potential_sash hs x) (um_smul_right (coefficient_bound hs x) (silk_normal.le hs x))

lemma half_bound (x) : ‖(plane s x ⬝ᵥ plane s x) / 2‖ ≤ ‖sash s x‖ := by
  rw [norm_div, norm_ofNat_col, div_one]
  exact dot_bound (silk_plane.le hs x) (plane_bound hs x)

public lemma mass_energy : mass (energy s) ≤ budget s :=
  (mass_mono (silk_energy.reg hs).ni (ni_sash hs)
    (fun x => um_mul_left ((silk_cut 10).le hs x) (half_bound hs x))).trans (mass_sash hs)

omit hs [FarApart] in
public lemma normSq_layer {x} (hx : 8 < level s x) (f : Sheet AsymptoticVector3) :
    normSq f s x = f s x ⬝ᵥ f s x := by
  rw [normSq, cut_one (le_trans (by norm_num) hx.le), sub_self]; simp

lemma plane_tangent {x} (hx : 8 < level s x) : normal s x ⬝ᵥ plane s x = 0 := by
  have hn := norm_pos_iff.mp (one_pos.trans_eq (normal_unit hs x).symm)
  have he := normSq_layer hx normal
  rw [plane, dotProduct_sub, dotProduct_smul, smul_eq_mul, coefficient, ← he,
    div_mul_cancel₀ _ hn, sub_self]

lemma energy_deriv (x) :
    vert energy s x =
      vert (cut 10) s x * ((plane s x ⬝ᵥ plane s x) / 2) +
      cut 10 s x * (plane s x ⬝ᵥ vert plane s x) := by
  have ep := silk_plane.dc_vert hs x
  have ed := (ep.dot ep).div_const 2
  apply vert_eq
  apply HasRegularDerivAlongAt.of_eq (((silk_cut 10).dc_vert hs x).mul ed)
  rw [dotProduct_comm (vert plane s x), add_self_div_two]

lemma plane_deriv {x} (hx : 8 < level s x) :
    ‖plane s x ⬝ᵥ vert potential s x - plane s x ⬝ᵥ vert plane s x‖ ≤ ‖sash s x‖ := by
  have e : vert plane s x = vert potential s x -
      (vert coefficient s x • normal s x + coefficient s x • vert normal s x) :=
    vert_eq ((silk_potential.dc_vert hs x).sub
      ((silk_coefficient.dc_vert hs x).smul (silk_normal.dc_vert hs x)))
  rw [e, dotProduct_sub, sub_sub_cancel, dotProduct_add, dotProduct_smul,
    dotProduct_comm (plane s x) (normal s x), plane_tangent hs hx, smul_zero, zero_add]
  exact dot_bound' (plane_bound hs x)
    (um_smul_left (silk_coefficient.le hs x) (vert_normal_le hs x))

end

variable [NearlyInternal.ColKernelTheory]

lemma plane_wind {s} (hs : Scene.Ready s) (x) :
    ‖cut 10 s x * (plane s x ⬝ᵥ vert localWind s x) - vert energy s x‖ ≤ ‖sash s x‖ := by
  rw [energy_deriv hs, ← sub_sub, sub_right_comm, ← mul_sub]
  apply um_sub _ (um_mul_left (vert_cut_le hs 10 x) (half_bound hs x))
  rcases lt_or_ge 8 (level s x) with hx | hx
  · exact um_mul_left ((silk_cut 10).le hs x) (um_via _
      ((replace_wind hs hx (plane_tangent hs hx)).trans (plane_bound hs x)) (plane_deriv hs hx))
  · rw [cut_zero (hx.trans (by norm_num)), zero_mul, norm_zero]; exact norm_nonneg _

lemma residual_bound {s} (hs : Scene.Ready s) (x) :
    ‖residual s x‖ ≤ ‖sash s x‖ := by
  unfold residual
  apply um_via (cut 10 s x * (potential s x ⬝ᵥ vert localWind s x))
  · rw [potential, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      mul_add, mul_left_comm (cut _ _ _) (mer _ _), mul_left_comm (cut _ _ _) (ang _ _),
      add_sub_add_comm, ← mul_sub, ← mul_sub]
    exact um_add
      (um_mul_right (mer_sash ..) (speed_deriv hs silk_frontDual (vert_frontDual_le hs x)))
      (um_mul_right (ang_sash ..) (speed_deriv hs silk_sideDual (vert_sideDual_le hs x)))
  · refine um_via _ ?_ (plane_wind hs x)
    rw [← mul_sub, plane, sub_dotProduct, sub_sub_cancel, smul_dotProduct, smul_eq_mul,
      mul_left_comm]
    exact um_mul_right (coefficient_bound hs x) (normal_cut hs x)

public lemma silk_residual : Silk residual mFlip :=
  (((silk_mer.mul silk_speedX.vert).add
      (silk_ang.mul silk_speedY.vert)).sub silk_energy.vert).refine_bound
    (fun _ hs x => (residual_bound hs x).trans (le_sash hs x))

public lemma mass_residual {s} (hs : Scene.Ready s) : mass (residual s) ≤ budget s :=
  (mass_mono (silk_residual.reg hs).ni (ni_sash hs) (residual_bound hs)).trans (mass_sash hs)

end HarmonicTransfer.FoldingLayer.Dyn.Current

end

end OAI.MathematicalPhysics.NavierStokes
