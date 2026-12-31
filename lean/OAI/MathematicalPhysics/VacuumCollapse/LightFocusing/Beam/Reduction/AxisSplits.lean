module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.Primitives
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFEPolynomial

/-!
# Splitting products and forms in the probe convention
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix SmoothBranching.PolyFamily

open scoped Matrix Matrix.Norms.Elementwise Topology ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

open SmoothBranching.CEFE
local notation "ii" => Complex.I

variable (E G : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [Axis E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [Axis G]

lemma inLeft_enc (v) : inLeft E G *ᵥ enc v = enc (v,0) :=
  mtx_enc (by poly_fam) _

lemma probe_inLeft (c v) :
    probe c (inLeft E G *ᵥ v) = (probe c v,0) :=
  probe_mtx (by poly_fam) _ _

lemma inRight_enc (v) : inRight E G *ᵥ enc v = enc (0,v) :=
  mtx_enc (by poly_fam) _

lemma probe_inRight (c v) :
    probe c (inRight E G *ᵥ v) = (0,probe c v) :=
  probe_mtx (by poly_fam) _ _

lemma mFst_enc (v) : mFst E G *ᵥ enc v = enc v.1 :=
  mtx_enc (by poly_fam) _

lemma probe_mFst (c v) :
    probe c (mFst E G *ᵥ v) = (probe c v).1 :=
  probe_mtx (by poly_fam) _ _

lemma mSnd_enc (v) : mSnd E G *ᵥ enc v = enc v.2 :=
  mtx_enc (by poly_fam) _

lemma probe_mSnd (c v) :
    probe c (mSnd E G *ᵥ v) = (probe c v).2 :=
  probe_mtx (by poly_fam) _ _

lemma temporal_enc (v) : temporal E *ᵥ enc v = enc (join v 0) :=
  mtx_enc (by poly_fam) _

lemma probe_temporal (c v) :
    probe c (temporal E *ᵥ v) = (join (probe c v) 0) :=
  probe_mtx (by poly_fam) _ _

lemma spatial_enc (v) : spatial E *ᵥ enc v = enc (join 0 v) :=
  mtx_enc (by poly_fam) _

lemma probe_spatial (c v) :
    probe c (spatial E *ᵥ v) = (join 0 (probe c v)) :=
  probe_mtx (by poly_fam) _ _

lemma symD_enc (ξ v) :
    symD E ξ *ᵥ enc v = ii • enc (wedgeK (join 0 ξ) v) := by
  rw [symD, Matrix.smul_mulVec, mtx_enc (by poly_fam)]

lemma probe_symD (ξ c v) :
    probe c (symD E ξ *ᵥ v) = wedgeK (join 0 ξ) (probe (c*ii) v) := by
  rw [symD, Matrix.smul_mulVec, probe_csmul, probe_mtx (by poly_fam)]

lemma mFst_left [DecidableEq (Idx E)] : mFst E G * inLeft E G = 1 := by
  refine enc_ext fun v => ?_
  rw [← Matrix.mulVec_mulVec, inLeft_enc, mFst_enc, Matrix.one_mulVec]

lemma mFst_right : mFst E G * inRight E G = 0 := by
  refine enc_ext fun v => ?_
  rw [← Matrix.mulVec_mulVec, inRight_enc, mFst_enc, map_zero, Matrix.zero_mulVec]

lemma mSnd_left : mSnd E G * inLeft E G = 0 := by
  refine enc_ext fun v => ?_
  rw [← Matrix.mulVec_mulVec, inLeft_enc, mSnd_enc, map_zero, Matrix.zero_mulVec]

lemma mSnd_right [DecidableEq (Idx G)] : mSnd E G * inRight E G = 1 := by
  refine enc_ext fun v => ?_
  rw [← Matrix.mulVec_mulVec, inRight_enc, mSnd_enc, Matrix.one_mulVec]

lemma left_right [DecidableEq (Idx (E × G))] :
    inLeft E G * mFst E G + inRight E G * mSnd E G = 1 := by
  refine enc_ext fun v => ?_
  simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, mFst_enc, mSnd_enc,
    inLeft_enc, inRight_enc, ← map_add, Matrix.one_mulVec]
  simp

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction
