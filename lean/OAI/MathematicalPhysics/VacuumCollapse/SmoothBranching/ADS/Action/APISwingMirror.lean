module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIAlgebraSymmetry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSpectrum
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.BaseAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIMirror
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsErgoWeight
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Reflection on spatial fields

Polynomial fibers on the tensor waves and a general criterion for
polynomial reflection operators to have finite spectral shift.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open Reflection RM Matrix
open scoped ContDiff
open scoped FastInstances FastInstances.Normed Matrix.Norms.Elementwise
open scoped FastInstances.Elementwise

sb_fix_matrix

variable {I : Type} [Fintype I] [DecidableEq I]
  {M : S3 → Matrix I I ℂ} {d : ℕ}

lemma SpherePoly.spoly {f} (hf : SpherePoly d f) : SPoly d (fun q => (f q : ℂ)) := by
  induction hf with
  | const => exact .const _
  | coord => exact .coord _
  | add _ _ h k =>
    simp only [Pi.add_apply, Complex.ofReal_add]
    exact h.add k
  | mul _ _ h k =>
    simp only [Pi.mul_apply, Complex.ofReal_mul]
    exact h.mul k
  | mono _ l h => exact h.mono l

private lemma real_fn {f : S3 → ℂ} (h : ∀ q, (f q).im = 0) :
    (fun q => ((f q).re : ℂ)) = f := by
  funext q; exact Complex.ext rfl (h q).symm

lemma Swing.spoly (h : Swing M d) (i j) : SPoly d (fun q => M q i j) := by
  rw [← real_fn (h := fun q => h.real q i j)]
  exact (h.degree i j).spoly

lemma Swing.star (h : Swing M d) (q i j) : star (M q i j) = M q i j := by
  rw [Complex.star_def]
  exact Complex.ext (Complex.conj_re _) (by rw [Complex.conj_im, h.real, neg_zero])

lemma Swing.mono (h : Swing M d) {e} (l : d ≤ e) : Swing M e :=
  { h with degree := fun i j => (h.degree i j).mono l }

lemma Swing.comm (h : Swing M d) : SwingComm (fun _ => M) :=
  fun r s q => (h.inv r q).trans (h.inv s q).symm

section tensor

lemma viaWave_apply (q : S3) (k i : WaveIx) :
    viaWave q k i = ((if k.1 = i.1 then
      rot q i.2.1 k.2.1 * rot q i.2.2 k.2.2 else 0 : ℝ) : ℂ) := by
  simp only [viaWave, rotT, of_apply, transpose_apply]
  split <;> push_cast <;> rfl

open scoped Kronecker in
private lemma factor (q : S3) :
    viaWave q = Complex.ofRealHom.mapMatrix
      ((1 : Matrix Sense Sense ℝ) ⊗ₖ ((rot q)ᵀ ⊗ₖ (rot q)ᵀ)) := by
  ext i j : 2
  rw [viaWave_apply]
  simp only [RingHom.mapMatrix_apply, map_apply, Complex.ofRealHom_eq_coe,
    kroneckerMap_apply, transpose_apply, one_apply]
  split <;> simp only [one_mul, zero_mul]

lemma viaWave_Swap (q : S3) (i j) :
    viaWave q (Swap.rev i) (Swap.rev j) = viaWave q i j := by
  change viaWave q (-i.1,i.2) (-j.1,j.2) = _
  have nh : Function.Involutive (fun s : Sense => -s) := Sense.neg_neg
  simp only [viaWave_apply, nh.injective.eq_iff]

lemma viaWave_swing [ReflectionAPI] : Swing viaWave 4 := by
  have hr (q i j) : (viaWave q i j).im = 0 := by rw [viaWave_apply, Complex.ofReal_im]
  have hd (i j) : SpherePoly 4 (fun q => (viaWave q i j).re) := by
    simp only [viaWave_apply, Complex.ofReal_re]
    split
    · exact (ReflectionAPI.rot_degree _ _).mul (ReflectionAPI.rot_degree _ _)
    · exact (SpherePoly.const 0).mono (Nat.zero_le _)
  refine ⟨fun r q => ?_, fun r q => ?_, hr, ?_, hd⟩
  · rw [factor, factor, ← map_mul, ← mul_kronecker_mul,
      ← mul_kronecker_mul, ReflectionAPI.rot_space, transpose_transpose,
      ReflectionAPI.rot_orth, one_mul, one_kronecker_one, one_kronecker_one, map_one]
  · ext i j : 2
    simp only [conjTranspose_apply, viaWave_apply, Complex.star_def,
      Complex.conj_ofReal, ReflectionAPI.rot_space, transpose_apply]
    simp only [eq_comm (a := j.1)]
  · change Cm S3 ∞ (fun q i j => viaWave q i j)
    refine cm_pi.mpr fun i => cm_pi.mpr fun j => ?_
    rw [← real_fn (h := fun q => hr q i j)]
    exact (ReflectionAPI.spherePoly_smooth (hd i j)).postcomp Complex.ofRealCLM.contDiff

end tensor

/-! ### Single reflection -/

open MeasureTheory Micro

def spullOp {J : Type} (r : Reflection) (M : S3 → Matrix J J ℂ) :=
  smatrixOp M ⊚ sreflectOp r

lemma pullOp_eq_fiberOp {J : Type} (r : Reflection) (M : S3 → Matrix J J ℂ) :
    pullOp r M = fiberOp (fun _ => spullOp r M) := rfl

lemma sreflectWave_eq (r : Reflection) : sreflectWave r = spullOp r viaWave := by
  unfold sreflectWave spullOp
  rfl

lemma reflectWave_eq (r : Reflection) : reflectWave r = pullOp r viaWave := by
  simp only [reflectWave, sreflectWave_eq, pullOp_eq_fiberOp]

lemma area_mp_space (r : Reflection) : MeasurePreserving r.space area3 area3 := by
  cases r
  · exact S3.area_mp_mirror
  · exact S3.area_mp_inv

section

variable {J : Type} [BaseAPI]

lemma dag_sreflectOp (r : Reflection) : (sreflectOp (I := J) r)† = sreflectOp r := by
  cases r
  · exact dag_smirrorOp
  · rw [sreflectOp, MatOp.dag_mul, dag_smirrorOp, dag_soppositeOp, smirrorOp_soppositeOp]

lemma rowFin_sreflectOp (r : Reflection) : (sreflectOp (I := J) r).RowFin := by
  cases r
  · exact rowFin_smirrorOp
  · exact (MatOp.RowFin.diag _).mul rowFin_smirrorOp

lemma colFin_sreflectOp (r : Reflection) : (sreflectOp (I := J) r).ColFin := by
  rw [← dag_sreflectOp]
  exact (rowFin_sreflectOp r).dag

lemma sbarMat_sreflectOp (r : Reflection) :
    sbarMat (sreflectOp (I := J) r) = sreflectOp r := by
  cases r
  · exact sbarMat_smirrorOp
  · rw [sreflectOp, sbarMat_mul (.of_colFin colFin_smirrorOp),
      sbarMat_soppositeOp, sbarMat_smirrorOp]

lemma sreflectOp_sq (r : Reflection) :
    sreflectOp (I := J) r ⊚ sreflectOp r = 1 := by
  cases r
  · exact smirrorOp_mul_self
  · simp only [sreflectOp]
    nth_rw 1 [← smirrorOp_soppositeOp]
    rw [rowFin_smirrorOp.mul_assoc, ← colFin_smirrorOp.mul_assoc, soppositeOp_mul_self,
      MatOp.one_mul, smirrorOp_mul_self]

lemma sreflectOp_comm (r s : Reflection) :
    sreflectOp (I := J) r ⊚ sreflectOp s = sreflectOp s ⊚ sreflectOp r := by
  suffices smirrorOp (I := J) ⊚ (soppositeOp ⊚ smirrorOp) =
      (soppositeOp ⊚ smirrorOp) ⊚ smirrorOp by
    cases r <;> cases s
    · rfl
    · exact this
    · exact this.symm
    · rfl
  rw [← rowFin_smirrorOp.mul_assoc, smirrorOp_soppositeOp]

omit [BaseAPI] in
private lemma inversion_fn (q : S3) :
    -(S3.mirror q) = Reflection.inversion.space q :=
  Subtype.ext (neg_neg _)

lemma sreflectOp_smatrixOp [Fintype J] {K : Type} [Fintype K] (r : Reflection)
    {F : S3 → Matrix K J ℂ} (h : Integrable F area3) :
    sreflectOp r ⊚ smatrixOp F = smatrixOp (fun x => F (r.space x)) ⊚ sreflectOp r := by
  cases r
  · exact smirrorOp_smatrixOp h
  · have ho : Integrable (fun x => F (-x)) area3 :=
      memLp_one_iff_integrable.mp <|
        (memLp_one_iff_integrable.mpr h).comp_measurePreserving S3.area_mp_neg
    have co : (soppositeOp (I := J)).ColFin := .diag _
    rw [sreflectOp, ← smirrorOp_soppositeOp, rowFin_smirrorOp.mul_assoc,
      soppositeOp_smatrixOp h, ← rowFin_smirrorOp.mul_assoc,
      smirrorOp_smatrixOp ho, co.mul_assoc]
    rw [← funext inversion_fn]
    simp only [sreflectOp, smirrorOp_soppositeOp]

lemma sreflectOp_rep [Fintype J] (r : Reflection) {u : SField J} {f} (h : SRep u f) :
    SRep (sreflectOp r u) (fun x => f (r.space x)) := by
  cases r
  · exact h.mirror
  · rw [sreflectOp, ← smirrorOp_soppositeOp, rowFin_smirrorOp.mul_ap]
    rw [← funext inversion_fn]
    exact h.opposite.mirror

end

/-! ### Polynomial pullback -/

variable [BaseAPI]

lemma Swing.memLp (h : Swing M d) {p} : MemLp M p area3 :=
  memLp_area3 h.smooth.continuous

lemma Swing.integrable (h : Swing M d) : Integrable M area3 :=
  memLp_one_iff_integrable.mp h.memLp

namespace Swing

lemma rowFin_smatrixOp (h : Swing M d) : (smatrixOp M).RowFin :=
  .of_row fun q =>
    ((finite_deg_le (S3.deg q.1 + d)).prod (Set.finite_univ (α := I))).subset
      (fun _ hqp => ⟨(smatrixOp_band h.spoly hqp).2, trivial⟩)

lemma colFin_smatrixOp (h : Swing M d) : (smatrixOp M).ColFin :=
  fun p =>
    ((finite_deg_le (S3.deg p.1 + d)).prod (Set.finite_univ (α := I))).subset
      (fun _ hqp => ⟨(smatrixOp_band h.spoly hqp).1, trivial⟩)

lemma rowFin (h : Swing M d) (r : Reflection) : (spullOp r M).RowFin :=
  h.rowFin_smatrixOp.mul (rowFin_sreflectOp _)

lemma colFin (h : Swing M d) (r : Reflection) : (spullOp r M).ColFin :=
  h.colFin_smatrixOp.mul (colFin_sreflectOp _)

lemma dag (h : Swing M d) (r : Reflection) : (spullOp r M)† = spullOp r M := by
  have h1 := sreflectOp_smatrixOp r h.integrable
  rw [spullOp, MatOp.dag_mul, dag_sreflectOp, dag_smatrixOp]
  simp only [h.adjoint r]
  rw [← MatOp.mul_one (sreflectOp r ⊚ _), ← sreflectOp_sq r,
      (rowFin_sreflectOp _).mul_assoc, ← (colFin_sreflectOp _).mul_assoc _ (sreflectOp r),
      ← h1, (rowFin_sreflectOp _).mul_assoc, ← (rowFin_sreflectOp _).mul_assoc (sreflectOp r),
      sreflectOp_sq, MatOp.one_mul]

omit [Fintype I] [DecidableEq I] [BaseAPI] in
private lemma ne_in (r : Reflection) (u : SField I) (q) (hne : sreflectOp r u q ≠ 0) :
    u (smirrorIdx q.1,q.2) ≠ 0 := by
  intro he
  apply hne
  cases r
  · rw [sreflectOp, smirrorOp_apply, he, mul_zero]
  · have ho : (soppositeOp (I := I)).RowFin := .diag _
    rw [sreflectOp, ho.mul_ap, soppositeOp_apply, smirrorOp_apply, he, mul_zero, mul_zero]

lemma band (h : Swing M d) (r : Reflection) {q p} (hne : (spullOp r M).get q p ≠ 0) :
    S3.deg q.1 ≤ S3.deg p.1 + d ∧ S3.deg p.1 ≤ S3.deg q.1 + d := by
  rw [← h.dag r, spullOp, MatOp.dag_mul, dag_sreflectOp, MatOp.mul_get] at hne
  have hb := ne_in r _ q hne
  rw [MatOp.col_apply, MatOp.dag_get, map_ne_zero_iff _ (starRingEnd ℂ).injective] at hb
  exact (smatrixOp_band h.spoly hb).symm

lemma mul {e} {N : S3 → Matrix I I ℂ} (h : Swing M d) (k : Swing N e)
    (r s : Reflection) :
    spullOp r M ⊚ spullOp s N =
    smatrixOp (fun x => M x * N (r.space x)) ⊚ (sreflectOp r ⊚ sreflectOp s) := by
  have hk : MemLp (fun x => N (r.space x)) 2 area3 :=
    k.memLp.comp_measurePreserving (area_mp_space r)
  rw [spullOp, spullOp, h.rowFin_smatrixOp.mul_assoc,
    ← (rowFin_sreflectOp _).mul_assoc, sreflectOp_smatrixOp r k.integrable,
    (colFin_sreflectOp _).mul_assoc, ← h.rowFin_smatrixOp.mul_assoc,
    smatrixOp_mul_smatrixOp h.memLp hk]

lemma sq (h : Swing M d) (r : Reflection) : spullOp r M ⊚ spullOp r M = 1 := by
  rw [mul h h, funext (h.inv r), smatrixOp_one, MatOp.one_mul, sreflectOp_sq]

lemma mul_comm {e} {N : S3 → Matrix I I ℂ} (h : Swing M d) (k : Swing N e)
    (r s : Reflection)
    (hk : ∀ x, M x * N (r.space x) = N x * M (s.space x)) :
    spullOp r M ⊚ spullOp s N = spullOp s N ⊚ spullOp r M := by
  simp only [mul h k, mul k h, hk]
  rw [sreflectOp_comm]

lemma sbar (h : Swing M d) (r : Reflection) : sbarMat (spullOp r M) = spullOp r M := by
  have hm (x) : (M x).map (starRingEnd ℂ) = M x := Matrix.ext fun _ _ => h.star ..
  rw [spullOp, sbarMat_mul (.of_colFin (colFin_sreflectOp r))]
  rw [sbarMat_smatrixOp, funext hm, sbarMat_sreflectOp]

lemma both (h : Swing M d) :
    spullOp .wall M ⊚ spullOp .inversion M = soppositeOp := by
  rw [mul h h, funext (h.inv .wall), smatrixOp_one, MatOp.one_mul, sreflectOp, sreflectOp]
  rw [← smirrorOp_soppositeOp, ← rowFin_smirrorOp.mul_assoc,
    smirrorOp_mul_self, MatOp.one_mul]

lemma opposite_comm (h : Swing M d) (r : Reflection) :
    soppositeOp ⊚ spullOp r M = spullOp r M ⊚ soppositeOp := by
  rw [← h.both, (h.rowFin _).mul_assoc, mul_comm h h .inversion r (h.comm _ _),
    ← (h.rowFin _).mul_assoc, mul_comm h h .wall r (h.comm _ _),
    (h.rowFin _).mul_assoc]

lemma parity (h : Swing M d) (r : Reflection) {q p} (hne : (spullOp r M).get q p ≠ 0) :
    (-1 : ℂ) ^ S3.deg q.1 = (-1 : ℂ) ^ S3.deg p.1 := by
  have hq := congrArg (fun X => X.get q p) (opposite_comm h r)
  simp only [soppositeOp, MatOp.diag_mul_get, MatOp.mul_diag_get] at hq
  exact mul_right_cancel₀ hne (hq.trans (_root_.mul_comm ..))

lemma rep (h : Swing M d) (r : Reflection) {u f} (hf : SRep u f) :
    SRep (spullOp r M u) (fun x => M x *ᵥ f (r.space x)) := by
  rw [spullOp, h.rowFin_smatrixOp.mul_ap]
  exact (sreflectOp_rep r hf).mat h.memLp

end Swing

omit [BaseAPI] in
lemma mbd_isometry {J K : Type} {X : MatOp J K} (c : X.ColFin) (h : X† ⊚ X = 1) :
    MBd 1 1 X 1 := by
  apply MBd.of_test
  intro x hx xb
  rw [((c.ap hx).fits 1).ball_iff_wpair, wpair_one, MatOp.pair_finSupp hx,
    ← MatOp.mul_ap_finSupp hx, h, MatOp.one_ap, ← wpair_one, ← (hx.fits 1).ball_iff_wpair]
  exact xb

namespace Swing

lemma mbd (h : Swing M d) (r : Reflection) : MBd 1 1 (spullOp r M) 1 :=
  mbd_isometry (h.colFin r) (by rw [h.dag, h.sq])

/-! ### Lift to cylinder -/

lemma rowFin_pullOp (h : Swing M d) (r : Reflection) : (pullOp r M).RowFin :=
  rowFin_fiberOp.mpr (fun _ => h.rowFin _)

lemma colFin_pullOp (h : Swing M d) (r : Reflection) : (pullOp r M).ColFin :=
  colFin_fiberOp.mpr (fun _ => h.colFin _)

lemma dag_pullOp (h : Swing M d) (r : Reflection) : (pullOp r M)† = pullOp r M := by
  simp only [pullOp_eq_fiberOp, dag_fiberOp, h.dag]

lemma band_pullOp (h : Swing M d) (r : Reflection)
    {q p} (hne : (pullOp r M).get q p ≠ 0) :
    q.1.1 = p.1.1 ∧ S3.deg q.1.2 ≤ S3.deg p.1.2 + d ∧
      S3.deg p.1.2 ≤ S3.deg q.1.2 + d := by
  rw [pullOp_eq_fiberOp, fiberOp_get] at hne
  split at hne
  · exact ⟨by assumption, h.band r hne⟩
  · exact (hne rfl).elim

lemma sq_pullOp (h : Swing M d) (r : Reflection) :
    pullOp r M ⊚ pullOp r M = 1 := by
  rw [pullOp_eq_fiberOp, fiberOp_mul_fiberOp (fun _ => .of_colFin (h.colFin _))]
  simp only [h.sq, fiberOp_one]

lemma bar_pullOp (h : Swing M d) (r : Reflection) : barMat (pullOp r M) = pullOp r M := by
  simp only [pullOp_eq_fiberOp, barMat_fiberOp, h.sbar]

lemma mbd_pullOp (h : Swing M d) (r : Reflection) : MBd 1 1 (pullOp r M) 1 :=
  mbd_isometry (h.colFin_pullOp _) (by rw [h.dag_pullOp, h.sq_pullOp])

lemma comm_pullOp {e} {N : S3 → Matrix I I ℂ} (h : Swing M d) (k : Swing N e)
    (r s : Reflection) (hk : ∀ x, M x * N (r.space x) = N x * M (s.space x)) :
    pullOp r M ⊚ pullOp s N = pullOp s N ⊚ pullOp r M := by
  rw [pullOp_eq_fiberOp, pullOp_eq_fiberOp,
      fiberOp_mul_fiberOp (fun _ => .of_colFin (k.colFin _)),
      fiberOp_mul_fiberOp (fun _ => .of_colFin (h.colFin _))]
  simp only [h.mul_comm k r s hk]

end Swing

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action
