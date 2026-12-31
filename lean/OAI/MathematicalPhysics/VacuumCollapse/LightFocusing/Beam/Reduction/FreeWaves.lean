module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.AxisSplits
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.WaveReg
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.IsTurn.TurnPhase
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.IsTurn.TurnWave
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFEPolynomial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierLPDefs

/-!
# Algebra of free wave lifting and testing
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix SmoothBranching.PolyFamily

open scoped Matrix Matrix.Norms.Elementwise Topology ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

open SmoothBranching.CEFE SmoothBranching.CEFE.Wave SmoothBranching.Micro SmoothBranching.Stat.Rf
open SmoothBranching.Stat.Rf.F (size normal)
open SmoothBranching.CEFE.Wave.FeedbackAPI
local notation "ii" => Complex.I

section
variable (m : Mat 4 4) (σ : Bool) (ξ : V 3)

lemma lin_song : IsLinearMap ℝ (song m σ ξ) := by
  let g := fun v => ((eucl ξ • tail (pwLeg m σ ξ v),0) : State)
  let h := fun v => ((0, tail (pwSpin m σ ξ v)) : State)
  have gg : IsLinearMap ℝ g := by unfold g; poly_fam [F.size, F.normal]
  have hh : IsLinearMap ℝ h := by unfold h; poly_fam [F.size, F.normal]
  exact ((enc.toLinearMap.comp (gg.mk' _)) +
    ii • (enc.toLinearMap.comp (hh.mk' _))).isLinear

lemma mFst_song (v) :
    mFst LegSp SpinSp *ᵥ song m σ ξ v = eucl ξ • enc (tail (pwLeg m σ ξ v)) := by
  simp only [song, Matrix.mulVec_add, Matrix.mulVec_smul, mFst_enc, map_zero, smul_zero,
    add_zero, map_smul]

lemma mSnd_song (v) :
    mSnd LegSp SpinSp *ᵥ song m σ ξ v = ii • enc (tail (pwSpin m σ ξ v)) := by
  simp only [song, Matrix.mulVec_add, Matrix.mulVec_smul, mSnd_enc, map_zero, zero_add]

lemma song_reverse (v) : song m (!σ) (-ξ) v = star (song m σ ξ v) := by
  have e t n : waveA m (-t) n v = -waveA m t n v := by
    simpa using waveA_scale m (-1) t n v
  have neg (x : Spin) :
      ((0, tail (-x)) : State) = -(0,tail x) := Prod.ext neg_zero.symm rfl
  simp only [song, pwLeg, pwSpin, eucl_neg, F.size_reverse, F.normal_reverse, e, neg,
    map_neg, star_add, star_smul, enc_star, RCLike.star_def, Complex.conj_I, neg_smul, smul_neg]

lemma song_scale {s : ℝ} (hs : 0 < s) (v) :
    song m σ (s • ξ) v = s • song m σ ξ v := by
  have left (x : LegSp) :
      ((s • x, 0) : State) = s • (x,0) := Prod.ext rfl (smul_zero _).symm
  have right (x : Spin) :
      ((0, tail (s • x)) : State) = s • (0,tail x) := Prod.ext (smul_zero _).symm rfl
  simp only [song, pwLeg, pwSpin, eucl_smul, abs_of_pos hs, F.normal_scale _ _ _ hs,
    F.size_scale _ _ _ hs.le, waveA_scale, mul_smul, left, right, map_smul,
    smul_add s, smul_comm ii s]

lemma lin_readTT [FeedbackAPI] : IsLinearMap ℝ (readTT m σ ξ) :=
  linear_left ..

lemma probe_listen [FeedbackAPI] (c v) :
    probe c (listen m σ ξ *ᵥ v) =
    -readTT m σ ξ (probe (c*ii) v).2 := by
  rw [listen, neg_smul, Matrix.neg_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
    map_neg, probe_csmul, probe_mtx (lin_readTT ..), probe_mSnd]

lemma listen_song_raw [FeedbackAPI] (τ v) :
    listen m σ ξ *ᵥ song m τ ξ v = enc (readTT m σ ξ (tail (pwSpin m τ ξ v))) := by
  rw [listen, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, mSnd_song, Matrix.mulVec_smul,
    mtx_enc (lin_readTT ..), smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]

lemma listen_left :
    listen m σ ξ * inLeft LegSp SpinSp = 0 := by
  rw [listen, Matrix.smul_mul, Matrix.mul_assoc, mSnd_left, Matrix.mul_zero, smul_zero]

lemma listen_V₁ :
    listen m σ ξ * topV₁ m ξ = 0 := by
  rw [topV₁, Matrix.mul_smul, ← Matrix.mul_assoc, listen_left, Matrix.zero_mul, smul_zero]

end

variable {m : Mat 4 4} {ξ : V 3}

section
variable (hm : TimeFrame m) (hξ : ξ ≠ 0)
include hm hξ

lemma song_tt [LiftAPI] (σ v) :
    song m σ ξ (tt (normal m σ ξ) v) = song m σ ξ v := by
  have hn := F.normal_unit (σ := σ) hm hξ
  simp only [song, pwSpin, LiftAPI.waveA_tt _ _ hn, pwLeg, polForm, LiftAPI.tt_idem hn]

lemma cd_song (σ v) :
    ContDiffAt ℝ ∞ (fun z : Mat 4 4 × V 3 => song z.1 σ z.2 v) (m, ξ) := by
  unfold song
  refine ContDiffAt.add (ContDiffAt.continuousLinearMap_comp enc ?_)
    ((ContDiffAt.continuousLinearMap_comp enc ?_).const_smul ii)
  · poly_fam [eucl, pwLeg]
    · exact (cd_eucl hξ).comp (f := Prod.snd) (m,ξ) contDiffAt_snd
    · exact cd_pwLeg hm hξ σ v
  · poly_fam [pwSpin]
    exact cd_pwSpin hm hξ σ v

lemma cd_listen [FeedbackAPI] (σ) :
    ContDiffAt ℝ ∞ (fun z : Mat 4 4 × V 3 => listen z.1 σ z.2) (m, ξ) := by
  simp only [listen, mSnd, mtx_mul (lin_readTT ..)]
  apply ContDiffAt.const_smul
  apply cd_mtx
  intro v
  have t := F.cd_size σ contDiffAt_fst contDiffAt_snd (z := (m,ξ)) (k := ∞) hm hξ
  have n := F.cd_normal σ contDiffAt_fst contDiffAt_snd (z := (m,ξ)) (k := ∞) hm hξ
  have hh := (cd_left ∞ (m, size m σ ξ, normal m σ ξ, v.2) hm.det (F.size_ne hm hξ)).comp₂
    contDiffAt_fst (t.prodMk (n.prodMk (contDiffAt_const (c := v.2))))
  exact hh

end

lemma song_turn {R} (hR : IsTurn R) (hm : TimeFrame m) (σ v) (ξ : V 3) :
    mtx (rotate R) *ᵥ song m σ ξ v =
    song (rotate R m) σ (rotate R ξ) (rotate R v) := by
  rw [song, Matrix.mulVec_add, Matrix.mulVec_smul, mtx_enc (rotate _).isLinear,
    mtx_enc (rotate _).isLinear]
  simp only [song, rotate_prod, pwLeg, pwSpin, map_smul, map_zero, ← tail_rotate,
    hR.rotate_polForm, hR.rotate_waveA, hR.rotate_normal hm, hR.size_rotate hm, hR.eucl_rotate]

variable [FeedbackAPI] (hm : Adapt m) (hξ : ξ ≠ 0)
include hm hξ

lemma listen_song (σ v) :
    listen m σ ξ *ᵥ song m σ ξ v = enc (tt (normal m σ ξ) v) := by
  have h := hm.toTimeFrame
  rw [listen_song_raw, readTT, pwSpin, left_wave hm (F.size_ne h hξ) (F.normal_unit h hξ)]

lemma listen_song_other (σ v) :
    listen m σ ξ *ᵥ song m (!σ) ξ v = 0 := by
  have h := hm.toTimeFrame
  rw [listen_song_raw, readTT, pwSpin, F.size_other hm hξ, F.normal_other hm hξ,
    left_other hm (F.size_ne h hξ) (F.normal_unit h hξ), map_zero]

lemma readTT_long (σ b) : readTT m σ ξ (long3 ξ b) = 0 := by
  have h := left_long hm (size m σ ξ) (F.normal_unit (σ := σ) hm.toTimeFrame hξ) b
  rw [F.freq_eq hm.toTimeFrame hξ, F.tail_root] at h
  exact h

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction
