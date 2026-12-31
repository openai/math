module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSpectralWaveTT
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSpectralCasimir
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsErgoWeight
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APISwingMirror
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.TT.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.S3.CommonEmptyPeterFourier

/-!
# The joint degree calculus; Casimir differential identity

Use the physical representation on smooth waves to write a formula
for the left Laplace operator, which preserves right degree. The
difference of the two Casimirs lowers to first order. Commuting the two degrees gives an exact
spectral algebra (including weighted bounds and the action of the
two reflections on joint modes). We lift these results to spacetime.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.JSpectrum

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open scoped Extensions.Matrix

open Micro
open S3 (deg)
open Action
open scoped ContDiff Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

local notation "V" => S3.Freq × WaveIx
local notation "X" => SOp WaveIx WaveIx
local notation "R" => sreflectWave Reflection.wall

def diag (f : Sense → ℕ → ℂ) : X := MatOp.diag fun p => f p.2.1 (deg p.1)

/-- Laplacian eigenvalue. -/
def eigen (m : ℕ) : ℂ := 1 - ((m : ℂ) + 1)^2

def rightLap : X := diag fun _ m => eigen m

def crossOp (i : Fin 3) : X := MatOp.mmul fun _ => waveCross i

def halfSpin : X := ∑ i, crossOp i ⊚ (sframeOp i - crossOp i)

section

open Matrix

theorem gen (i j k : Fin 3) :
    (eps3 i k j : ℂ) = WCart.xGen i j k ∧
    (eps3 i k j : ℂ) = -WCart.xGen i k j := by
  fin_cases i <;> fin_cases k <;> fin_cases j <;>
    simp [eps3, cross3, WCart.xGen]

theorem gen_mul (s i) (A : CM 3) :
    waveCross i *ᵥ lightIn s A = lightIn s (TT.crossAction i A) := by
  ext ⟨t, j, k⟩
  simp [mulVec, dotProduct, Fintype.sum_prod_type, lightIn_apply, waveCross, add_mul,
    Finset.sum_add_distrib, TT.crossAction, Matrix.mul_apply]
  simp only [eq_comm (a := s)]
  split
  · rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro x _
    · rw [(gen ..).1]
    · rw [(gen ..).2, neg_mul, mul_comm]
  · rfl

theorem via_mul (s q) (A : CM 3) :
    viaWave q *ᵥ lightIn s A = lightIn s (TT.mirrorPoint q A) := by
  ext ⟨t, j, k⟩
  simp [mulVec, dotProduct, Fintype.sum_prod_type, lightIn_apply, viaWave_apply, TT.mirrorPoint,
    Matrix.mul_apply, Finset.sum_mul]
  simp only [eq_comm (a := s)]
  split
  · simp only [Complex.ofReal_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intros
    apply Finset.sum_congr rfl
    intros
    ring
  · simp

end

section

variable {f : S3 → CM 3}

theorem cl (hc : Continuous f) (s) : Continuous (fun q => lightIn s (f q)) :=
  (lightIn s).continuous_of_finiteDimensional.comp hc

variable [BaseAPI]

theorem ext {g : S3 → CM 3} (hf : Continuous f) (hg : Continuous g) (s)
    (e : lightCoeff s f = lightCoeff s g) : f = g := by
  rw [lightCoeff_apply, lightCoeff_apply] at e
  have e' := congrArg stoFn e
  rw [stoFn_scoeff (cl hf s), stoFn_scoeff (cl hg s)] at e'
  funext q
  ext i j : 2
  simpa [lightIn_apply] using congrFun (congrFun e' q) (s, i, j)

theorem slot (hf : Continuous f) (s) {q} (h : lightCoeff s f q ≠ 0) : q.2.1 = s := by
  contrapose! h
  rw [lightCoeff_apply, scoeff_apply
    (MeasureTheory.memLp_one_iff_integrable.mp (memLp_area3 (cl hf s)))]
  simp [lightIn_apply, Ne.symm h]

theorem reflection [ReflectionAPI] (s) (hf : Continuous f) :
    R (lightCoeff s f) = lightCoeff s (TT.mirror f) := by
  rw [lightCoeff_apply, lightCoeff_apply, sreflectWave_eq]
  have h := viaWave_swing.rep .wall (SRep.of_continuous (cl hf s))
  simp only [via_mul] at h
  exact h.coeff_eq.symm

theorem cross (s) (hf : Continuous f) (i) :
    crossOp i (lightCoeff s f) = lightCoeff s (fun q => TT.crossAction i (f q)) := by
  rw [crossOp, lightCoeff_apply, lightCoeff_apply, ← smatrixOp_const,
    smatrixOp_scoeff (memLp_area3 continuous_const) (memLp_area3 (cl hf s))]
  simp only [gen_mul]

theorem frame (s) (hf : Cm S3 ∞ f) (i) :
    sframeOp i (lightCoeff s f) = lightCoeff s (Qderiv i f) := by
  let L := ((lightIn s).restrictScalars ℝ).toContinuousLinearMap
  have hc : Cm S3 1 (fun q => L (f q)) := (hf.of_le (by simp)).postcomp L.contDiff
  have e := scoeff_Qderiv hc i
  rw [S3.Qderiv_clm (hf.of_le (by simp))] at e
  exact e.symm

theorem rightLap_def : rightLap = ∑ i, sframeOp i ⊚ sframeOp i := by
  have hlam : (1 : X) - MatOp.weight (spat 2) = rightLap := by
    rw [MatOp.weight_eq, ← MatOp.diag_one]
    ext q p
    simp [rightLap, eigen, diag, MatOp.sub_get, MatOp.diag_get, sub_mul]
    left
    change Complex.ofReal (((deg q.1 : ℝ)+1)^(2:ℝ)) = _
    norm_num
  rw [← hlam, ← sframeOp_lap, sub_sub_cancel]

theorem lap (s) (hf : Cm S3 ∞ f) :
    rightLap (lightCoeff s f) = lightCoeff s (S3.lap f) := by
  rw [rightLap_def, MatOp.sum_ap, S3.lap, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [(rowFin_sframeOp _).mul_ap, frame s hf, frame s (hf.Qderiv i)]

theorem column (p : V) :
    ∃ f : S3 → CM 3, Cm S3 ∞ f ∧ lightCoeff p.2.1 f = unit p := by
  let read : Arr WaveIx →ₗ[ℝ] CM 3 :=
    ⟨⟨fun v => Matrix.of fun i j => v (p.2.1, i, j), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  refine ⟨fun q => read (sWave p q),
    (cm_sWave p).postcomp read.toContinuousLinearMap.contDiff, ?_⟩
  have e : (fun q => lightIn p.2.1 (read (sWave p q))) = sWave p := by
    ext q ⟨s, i, j⟩
    simp only [lightIn_apply]; split
    · subst s; rfl
    · simp [sWave, show (s, i, j) ≠ p.2 from fun e => by
        exact ‹¬ _› (congrArg Prod.fst e.symm)]
  rw [lightCoeff_apply, e, scoeff_sWave]

theorem realize (s) {x : SField WaveIx} (hx : FinSupp x)
    (h : ∀ p, x p ≠ 0 → p.2.1 = s) :
    ∃ f : S3 → CM 3, Cm S3 ∞ f ∧ lightCoeff s f = x := by
  choose f hf ef using column
  refine ⟨∑ p ∈ hx.finset, x p • f p, ?_, ?_⟩
  · simp only [show (∑ p ∈ hx.finset, x p • f p) = fun q => ∑ p ∈ hx.finset, x p • f p q
       from funext fun q => Finset.sum_apply ..]
    exact Cm.sum fun _ _ => cm_const.smul (hf _)
  · rw [map_sum]
    refine Eq.trans (Finset.sum_congr rfl ?_) hx.sum_unit
    intro p hp
    rw [map_smul, ← h p (by simpa [FinSupp.finset] using hp), ef]

omit [BaseAPI] in
theorem cont_lap (hf : Cm S3 ∞ f) : Continuous (S3.lap f) := by
  rw [S3.lap]
  rw [show (∑ i, Qderiv i (Qderiv i f)) = fun q => ∑ i, Qderiv i (Qderiv i f) q from
    funext fun _ => Finset.sum_apply ..]
  exact continuous_finsetSum _ fun i _ => ((hf.Qderiv i).Qderiv i).continuous

omit [BaseAPI] in
theorem eigen_inj : Function.Injective eigen := by
  intro m n h
  have e : (m+1:ℂ)^2 = (n+1:ℂ)^2 := sub_right_injective h
  have e' : (m+1)^2 = (n+1)^2 := by exact_mod_cast e
  exact Nat.succ.inj (Nat.pow_left_injective (by decide) e')

theorem pure (hf : Cm S3 ∞ f) (s m) :
    S3.HasDegree m f ↔ ∀ p, lightCoeff s f p ≠ 0 → deg p.1 = m := by
  have hf' : Cm S3 2 f := hf.of_le (by decide)
  rw [S3.deg_iff, and_iff_right hf',
    show (-(m:ℝ)*(m+2)) • f = eigen m • f by
      rw [← Complex.coe_smul, eigen]; push_cast; ring_nf]
  have he : S3.lap f = eigen m • f ↔
      lightCoeff s (S3.lap f) = lightCoeff s (eigen m • f) :=
    ⟨congrArg _, ext (cont_lap hf) (continuous_const.smul hf.continuous) s⟩
  rw [he, map_smul, ← lap s hf, funext_iff]
  apply forall_congr'; intro p
  rw [rightLap, diag, MatOp.diag_ap, Pi.smul_apply, smul_eq_mul]
  exact ⟨fun e h => eigen_inj (mul_right_cancel₀ h e), fun h => by
    by_cases e : lightCoeff s f p = 0
    · rw [e, mul_zero, mul_zero]
    · rw [h e]⟩

theorem halfSpin_ap (hf : Cm S3 ∞ f) (s) :
    halfSpin (lightCoeff s f) =
    lightCoeff s (∑ i, fun q => TT.crossAction i (Qderiv i f q - TT.crossAction i (f q))) := by
  rw [map_sum, halfSpin, MatOp.sum_ap]
  apply Finset.sum_congr rfl; intro i _
  have hc : Continuous (fun q => TT.crossAction i (f q)) := by
    exact (continuous_const.mul hf.continuous).sub (hf.continuous.mul continuous_const)
  have row : (crossOp i).RowFin := MatOp.RowFin.mmul _
  rw [row.mul_ap, MatOp.sub_ap, frame _ hf, cross _ hf.continuous, ← map_sub,
    cross _ ((hf.Qderiv i).continuous.sub hc)]
  rfl

variable [ReflectionAPI]

theorem row (r) : (sreflectWave r).RowFin := by
  rw [sreflectWave_eq]
  exact viaWave_swing.rowFin _

theorem col (r) : (sreflectWave r).ColFin := by
  rw [sreflectWave_eq]
  exact viaWave_swing.colFin _

theorem square (r) : sreflectWave r ⊚ sreflectWave r = 1 := by
  rw [sreflectWave_eq]; exact viaWave_swing.sq _

theorem dag (r) : (sreflectWave r)† = sreflectWave r := by
  rw [sreflectWave_eq]; exact viaWave_swing.dag _

theorem rev : sreflectWave .inversion ⊚ R = soppositeOp := by
  rw [sreflectWave_eq, sreflectWave_eq, viaWave_swing.mul_comm viaWave_swing _ _
    (viaWave_swing.comm _ _), viaWave_swing.both]

theorem inversion : sreflectWave .inversion = soppositeOp ⊚ R := by
  rw [← rev, (row _).mul_assoc, square, MatOp.mul_one]

variable [TT.Theory]

theorem support (r) {q p} (h : (sreflectWave r).get q p ≠ 0) :
    q.2.1 = p.2.1 ∧ degreeOK (deg p.1) (deg q.1) := by
  constructor
  · have hz : (R).get q p ≠ 0 := by
      cases r
      · exact h
      · rw [inversion, soppositeOp, MatOp.diag_mul_get] at h
        exact right_ne_zero_of_mul h
    obtain ⟨g, hg, eg⟩ := column p
    apply slot (TT.Theory.continuous_mirror hg.continuous)
    rw [← reflection _ hg.continuous, eg, MatOp.ap_unit]
    exact hz
  · rw [sreflectWave_eq] at h
    obtain ⟨a, b⟩ := viaWave_swing.band _ h
    refine ⟨a, b, ?_⟩
    have e := viaWave_swing.parity _ h
    have hp := iff_of_eq (congrArg (fun z => z = 1) e)
    simp only [neg_one_pow_eq_one_iff_even (by norm_num : (-1:ℂ) ≠ 1), Nat.even_iff] at hp
    omega

theorem left_lap :
    leftDegree (fun _ m => eigen m) = rightLap - (4:ℂ) • halfSpin := by
  apply MatOp.ext_col
  intro p
  obtain ⟨g, hg, eg⟩ := column p
  rw [← MatOp.ap_unit, ← MatOp.ap_unit, ← eg, leftDegree,
    (row _).mul_ap, MatOp.diag_mul_ap, reflection _ hg.continuous]
  change R (rightLap _) = _
  have hk := TT.Theory.cm_mirror hg
  rw [lap _ hk, reflection _ (cont_lap hk), MatOp.sub_ap,
    lap _ hg, MatOp.smul_ap, halfSpin_ap hg, ← map_smul, ← map_sub]
  congr 1
  ext1 q
  rw [TT.Theory.left_lap hg, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply]

end

/-- A witness contributing to a nonzero entry. -/
theorem exists_index {I J : Type} {T : MatOp I J} {x : Arr I} {j}
    (h : T x j ≠ 0) : ∃ i, T.get j i ≠ 0 ∧ x i ≠ 0 := by
  contrapose! h
  apply T.produces
  convert hasSum_zero with i
  exact mul_eq_zero.mpr (or_iff_not_imp_left.mpr (h i))

theorem via {I J K : Type} {T : MatOp J K} {S : MatOp I J} {q p}
    (h : (T ⊚ S).get q p ≠ 0) : ∃ i, T.get q i ≠ 0 ∧ S.get i p ≠ 0 :=
  exists_index (MatOp.mul_get .. ▸ h)

/-! ## Commuting blocks -/

/-- Shell and sign. -/
def label (p : V) := (p.2.1, deg p.1)

def Block (T : X) : Prop := ∀ ⦃q p⦄, T.get q p ≠ 0 → label q = label p

namespace Block

variable {T U : X}

theorem mul (h : Block T) (k : Block U) : Block (T ⊚ U) := by
  intro q p he
  obtain ⟨_, h1, h2⟩ := via he
  exact (h h1).trans (k h2)

theorem van (h : Block T) {q p} (he : label q ≠ label p) : T.get q p = 0 := by
  contrapose! he
  exact h he

theorem sub (h : Block T) (k : Block U) : Block (T - U) := by
  intro q p he
  contrapose! he
  rw [MatOp.sub_get, h.van he, k.van he, sub_self]

theorem smul (h : Block T) (c : ℂ) : Block (c • T) :=
  fun _ _ he => h (fun hz => he (by rw [MatOp.smul_get, hz, smul_zero]))

theorem cross (i) : Block (crossOp i) := by
  rintro ⟨k, j⟩ ⟨l, h⟩
  contrapose!
  rw [crossOp, MatOp.mmul_get, unit_apply]
  split
  · subst l
    simp [label, waveCross]
    exact fun h1 h2 => (h1 h2).elim
  · simp

theorem comm (h : Block T) (f) : T ⊚ diag f = diag f ⊚ T := by
  ext q p
  rw [diag, MatOp.diag_mul_get, MatOp.mul_diag_get, mul_comm]
  by_cases he : T.get q p = 0
  · simp [he]
  obtain ⟨h1, h2⟩ := Prod.mk.inj (h he)
  rw [h1, h2]

end Block

theorem frame_block [BaseAPI] (i) : Block (sframeOp i) := by
  intro q p he
  obtain ⟨h1, h2⟩ := Prod.mk.inj (sframeOp_support _ he)
  rw [label, label, h1, h2]

theorem left_def (f) : leftDegree f = R ⊚ (diag f ⊚ R) := rfl

section
variable [BaseAPI] [ReflectionAPI]

theorem RL (f) : R ⊚ leftDegree f = diag f ⊚ R := by
  rw [left_def, ← (row _).mul_assoc, square, MatOp.one_mul]

theorem LR (f) : leftDegree f ⊚ R = R ⊚ diag f := by
  rw [left_def, (row _).mul_assoc, (col _).mul_assoc, square, MatOp.mul_one]

theorem injR {A B : X} (e : R ⊚ A = R ⊚ B) : A = B := by
  rw [← MatOp.one_mul A, ← square .wall, (row _).mul_assoc, e,
    ← (row _).mul_assoc, square, MatOp.one_mul]

variable [TT.Theory]

theorem eigen_block : Block (leftDegree (fun _ m => eigen m)) := by
  rw [left_lap]
  refine Block.sub ?_ (Block.smul ?_ _)
  · intro q p he
    rw [rightLap, diag, MatOp.diag_get, unit_apply] at he
    split at he
    · congr
    · exact (he (mul_zero _)).elim
  · intro q p he
    contrapose! he
    rw [halfSpin, MatOp.sum_get]
    exact Finset.sum_eq_zero fun i _ =>
      ((Block.cross _).mul ((frame_block i).sub (Block.cross i))).van he

theorem left_block (f) : Block (leftDegree f) := by
  intro q p he
  apply Prod.ext
  · rw [left_def] at he
    obtain ⟨_, h1, h2⟩ := via he
    rw [diag, MatOp.diag_mul_get] at h2
    exact (support _ h1).1.trans (support _ (right_ne_zero_of_mul h2)).1
  · have rf : (diag f).RowFin := MatOp.RowFin.diag _
    have e : rightLap ⊚ leftDegree f = leftDegree f ⊚ rightLap := by
      apply injR
      rw [← (row _).mul_assoc, rightLap, ← LR,
          ← (row _).mul_assoc, RL, rf.mul_assoc, ← LR, ← (col _).mul_assoc,
          ← eigen_block.comm, (col _).mul_assoc, ← RL]
      have hr : (leftDegree fun _ m => eigen m).RowFin := by
        rw [left_def]
        exact (row _).mul ((MatOp.RowFin.diag _).mul (row _))
      rw [hr.mul_assoc]
    have ee := congrArg (fun z => z.get q p) e
    simp only [rightLap, diag, MatOp.diag_mul_get, MatOp.mul_diag_get] at ee
    exact eigen_inj (mul_right_cancel₀ he (ee.trans (mul_comm ..)))

end

/-! ## Two-sided spectrum

The key to concise operator algebra is `RJ`: after multiplication by
the wall reflection, a spectral multiplier has a particularly simple
matrix in terms of the reflection itself. This directly covers additivity
and continuity; together with right block support it also gives product,
adjoint and reflection identities.
-/

theorem Jget (f q p) :
    (jointDegree f).get q p =
      (leftDegree (fun s => f s (deg p.1))).get q p := by
  unfold jointDegree; rfl

theorem Jleft (f : Sense → ℕ → ℂ) : (jointDegree fun s _ => f s) = leftDegree f :=
  MatOp.ext fun _ _ => Jget ..

variable [BaseAPI] [ReflectionAPI]

theorem RJ (f q p) :
    (R ⊚ jointDegree f).get q p = f q.2.1 (deg p.1) (deg q.1) * (R).get q p := by
  have hc : (jointDegree f).col p = (leftDegree (fun s => f s (deg p.1))).col p :=
    funext fun q => Jget ..
  rw [MatOp.mul_get, hc, ← MatOp.mul_get, RL, diag, MatOp.diag_mul_get]

theorem Jzero : (jointDegree fun _ _ _ => 0) = 0 := by
  apply injR; ext; simp [RJ, MatOp.zero_get]

theorem Jadd (f g) :
    jointDegree f + jointDegree g = jointDegree fun s m k => f s m k + g s m k := by
  apply injR; ext; rw [MatOp.mul_add, MatOp.add_get, RJ, RJ, RJ, add_mul]

theorem Jsub (f g) :
    jointDegree f - jointDegree g = jointDegree fun s m k => f s m k - g s m k := by
  apply injR; ext; rw [MatOp.mul_sub, MatOp.sub_get, RJ, RJ, RJ, sub_mul]

theorem Jneg (f) : -jointDegree f = jointDegree fun s m k => -f s m k := by
  apply injR; ext; rw [MatOp.mul_neg, MatOp.neg_get, RJ, RJ, neg_mul]

theorem Jsmul (z : ℂ) (f) :
    z • jointDegree f = jointDegree fun s m k => z * f s m k := by
  apply injR; ext; rw [MatOp.mul_smul, MatOp.smul_get, RJ, RJ, smul_eq_mul, mul_assoc]

theorem Jsum {α : Type} (s' : Finset α) (f : α → Sense → ℕ → ℕ → ℂ) :
    ∑ i ∈ s', jointDegree (f i) = jointDegree fun s m k => ∑ i ∈ s', f i s m k := by
  apply injR; ext; simp only [MatOp.mul_sum, MatOp.sum_get, RJ, Finset.sum_mul]

theorem dag_left (f) :
    (leftDegree f)† = leftDegree fun s k => conj (f s k) := by
  rw [left_def, MatOp.dag_mul, MatOp.dag_mul, dag, (row _).mul_assoc,
    left_def, diag, MatOp.dag_diag]
  rfl

variable [TT.Theory]

theorem Jcongr {f g : Sense → ℕ → ℕ → ℂ}
    (h : ∀ s m k, degreeOK m k → f s m k = g s m k) : jointDegree f = jointDegree g := by
  apply injR
  ext q p
  rw [RJ, RJ]
  by_cases he : (R).get q p = 0
  · simp [he]
  · rw [h _ _ _ (support _ he).2]

theorem Jright (f : Sense → ℕ → ℂ) : (jointDegree fun s m _ => f s m) = diag f := by
  apply injR
  ext q p; rw [RJ, diag, MatOp.mul_diag_get, mul_comm]
  by_cases he : (R).get q p = 0
  · simp [he]
  · rw [(support _ he).1]

theorem Jone : (jointDegree fun _ _ _ => 1) = 1 :=
  (Jright (fun _ _ => 1)).trans MatOp.diag_one

theorem Jblock (f) : Block (jointDegree f) := fun _ _ h =>
  left_block _ (Jget .. ▸ h)

theorem Jsupport (f) {q p} (h : (jointDegree f).get q p ≠ 0) :
    q.2.1 = p.2.1 ∧ deg q.1 = deg p.1 ∧
    ∃ k, degreeOK (deg p.1) k ∧ f p.2.1 (deg p.1) k ≠ 0 := by
  obtain ⟨hs, hd⟩ := Prod.mk.inj (Jblock _ h)
  rw [← MatOp.one_mul (jointDegree _), ← square .wall, (row _).mul_assoc] at h
  obtain ⟨r, _, hr⟩ := via h
  rw [RJ] at hr
  obtain ⟨hs', hdeg⟩ := support _ (right_ne_zero_of_mul hr)
  exact ⟨hs, hd, _, hdeg, hs' ▸ left_ne_zero_of_mul hr⟩

theorem Jdag (f) :
    (jointDegree f)† = jointDegree fun s m k => conj (f s m k) := by
  ext q p
  rw [MatOp.dag_get]
  by_cases h : label q = label p
  · rw [Jget, Jget, (Prod.mk.inj h).2, ← MatOp.dag_get, dag_left]
  · rw [(Jblock _).van h, (Jblock _).van (Ne.symm h), map_zero]

theorem Jmul (f g) :
    jointDegree f ⊚ jointDegree g = jointDegree fun s m k => f s m k * g s m k := by
  apply injR; ext q p
  rw [← (row _).mul_assoc, RJ, mul_assoc, ← RJ]
  let z := f q.2.1 (deg p.1) (deg q.1)
  have hz : (((R ⊚ jointDegree f) - z • R) ⊚ jointDegree g).get q p = 0 := by
    by_contra h
    obtain ⟨i, h1, h2⟩ := via h
    rw [MatOp.sub_get, RJ, MatOp.smul_get, smul_eq_mul, (Prod.mk.inj (Jblock _ h2)).2] at h1
    exact h1 (sub_self _)
  rw [MatOp.sub_mul, MatOp.smul_mul, MatOp.sub_get] at hz
  exact sub_eq_zero.mp hz

omit [ReflectionAPI] [TT.Theory] in
theorem finite_slot (m) : Set.Finite {p : V | deg p.1 = m} :=
  ((finite_deg_le m).prod Set.finite_univ).subset fun _ (h : _ = m) => ⟨h.le, trivial⟩

theorem colJ (f) : (jointDegree f).ColFin := fun _ =>
  (finite_slot _).subset fun _ h => (Prod.mk.inj (Jblock _ h)).2

theorem rowJ (f) : (jointDegree f).RowFin := by
  rw [MatOp.RowFin, Jdag]; exact colJ _

theorem JR (f q p) :
    (jointDegree f ⊚ R).get q p = f p.2.1 (deg q.1) (deg p.1) * (R).get q p := by
  apply (starRingEnd ℂ).injective
  rw [map_mul, ← MatOp.dag_get, ← MatOp.dag_get, MatOp.dag_mul, dag, Jdag, RJ]

theorem swap (r f) :
    sreflectWave r ⊚ jointDegree f =
      (jointDegree fun s m k => f s k m) ⊚ sreflectWave r := by
  have e : R ⊚ jointDegree f = (jointDegree fun s m k => f s k m) ⊚ R := by
    ext q p; rw [RJ, JR]
    by_cases h : (R).get q p = 0
    · simp [h]
    · rw [(support _ h).1]
  cases r
  · exact e
  · rw [inversion, soppositeOp, MatOp.diag_mul_assoc, e, ← (col _).mul_assoc, ← (col _).mul_assoc]
    congr 1
    exact ((Jblock _).comm (fun _ k => (-1:ℂ)^k)).symm

def options (m : ℕ) : Finset ℕ := by
  classical exact (Finset.range (m+5)).filter (degreeOK m)

omit [BaseAPI] [ReflectionAPI] [TT.Theory] in
theorem mem_options {m k} : k ∈ options m ↔ degreeOK m k := by
  classical
  rw [options, Finset.mem_filter, Finset.mem_range]
  exact and_iff_right_of_imp fun h => Nat.lt_succ_of_le h.1

def mask (s : Sense) (m : ℕ) : X :=
  diag fun t n => if (t, n) = (s, m) then 1 else 0

theorem splitJ (s m f) :
    mask s m ⊚ jointDegree f =
    ∑ k ∈ options m, f s m k • jointProj s m k := by
  simp only [mask, ← Jright, Jmul, jointProj, Jsmul, Jsum]
  apply Jcongr
  intro t n k h
  by_cases ht : t = s
  · subst t
    by_cases hn : n = m
    · subst n; simp [mem_options.mpr h]
    · simp [hn]
  · simp [ht]

theorem Jext {x y : SField WaveIx}
    (h : ∀ s m k, degreeOK m k → jointProj s m k x = jointProj s m k y) : x = y := by
  have e (s m) : mask s m x = mask s m y := by
    rw [← MatOp.mul_one (mask s m), ← Jone, splitJ]
    simp only [one_smul, MatOp.sum_ap]
    exact Finset.sum_congr rfl fun k hk => h s m k (mem_options.mp hk)
  ext p
  simpa only [mask, diag, MatOp.diag_ap, ↓reduceIte, one_mul] using congrFun (e p.2.1 (deg p.1)) p

theorem contJ (f : ℝ → Sense → ℕ → ℕ → ℂ)
    (hf : ∀ s m k, degreeOK m k → Continuous (fun t => f t s m k)) (q p) :
    Continuous fun t => (jointDegree (f t)).get q p := by
  suffices Continuous fun t => (mask q.2.1 (deg q.1) ⊚ jointDegree (f t)).get q p by
    simpa only [mask, diag, MatOp.diag_mul_get, ↓reduceIte, one_mul] using this
  simp only [splitJ, MatOp.sum_get, MatOp.smul_get]
  exact continuous_finsetSum _ fun k hk => (hf _ _ _ (mem_options.mp hk)).smul continuous_const

/-! ## Joint modes in physical variables -/

theorem proj_span {s m k x} (h : jointProj s m k x = x)
    (p) (hp : x p ≠ 0) : p.2.1 = s ∧ deg p.1 = m := by
  rw [← h] at hp
  obtain ⟨q, hq, _⟩ := exists_index hp
  obtain ⟨h1, h2, d, _, e⟩ := Jsupport _ hq
  split at e
  next he =>
    obtain ⟨he1, he'⟩ := Prod.mk.inj he
    exact ⟨h1.trans he1, h2.trans (Prod.mk.inj he').1⟩
  · exact (e rfl).elim

theorem reflect_proj {s m k x} (h : jointProj s m k x = x) :
    jointProj s k m (R x) = R x := by
  have e : R ⊚ jointProj s m k = jointProj s k m ⊚ R := by
    rw [jointProj, swap, jointProj]; congr 1
    exact Jcongr (by simp [and_comm])
  have row' : (jointProj s k m).RowFin := rowJ _
  rw [← row'.mul_ap, ← e, (row _).mul_ap, h]

omit [ReflectionAPI] [TT.Theory] in
theorem mask_light {m : ℕ} {f : S3 → CM 3} (hf : Cm S3 ∞ f)
    (hm : S3.HasDegree m f) (s) : mask s m (lightCoeff s f) = lightCoeff s f := by
  ext p; rw [mask, diag, MatOp.diag_ap]
  by_cases hp : lightCoeff s f p = 0
  · rw [hp, mul_zero]
  · rw [slot hf.continuous _ hp, (pure hf s m).mp hm _ hp, ite_eq_left rfl, one_mul]

theorem proj_bridge (s m k) (x : SField WaveIx) :
    jointProj s m k x = x ↔ ∃ f, TT.Both m k f ∧ lightCoeff s f = x := by
  constructor
  · intro h
    have fin : FinSupp x :=
      (finite_slot m).subset (fun p hp => (proj_span h p hp).2)
    obtain ⟨f, hf, rfl⟩ := realize s fin fun p hp => (proj_span h p hp).1
    refine ⟨f, ⟨(pure hf s _).mpr fun _ hp => (proj_span h _ hp).2,
      (pure (TT.Theory.cm_mirror hf) s _).mpr ?_⟩, rfl⟩
    rw [← reflection _ hf.continuous]
    exact fun _ hp => (proj_span (reflect_proj h) _ hp).2
  · rintro ⟨f, hb, rfl⟩
    have e : jointProj s m k = mask s m ⊚ (R ⊚ (mask s k ⊚ R)) := by
      rw [mask, mask, ← left_def, ← Jright, ← Jleft, Jmul]
      exact Jcongr (by simp [← ite_and, and_assoc, and_left_comm, and_comm])
    have rowM (n) : (mask s n).RowFin := MatOp.RowFin.diag _
    have hf := TT.Theory.both_cm hb
    rw [e, (rowM _).mul_ap, (row _).mul_ap, (rowM _).mul_ap,
      reflection _ hf.continuous, mask_light (TT.Theory.cm_mirror hf) hb.2,
      ← reflection _ hf.continuous, ← (row _).mul_ap, square, MatOp.one_ap,
      mask_light hf hb.1]

theorem parity {s m k x} (h : jointProj s m k x = x) :
    sreflectWave .inversion x = ((-1 : ℂ)^m) • R x := by
  have op : soppositeOp x = ((-1 : ℂ)^m) • x := by
    ext p
    rw [soppositeOp_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hz : x p = 0
    · simp [hz]
    · rw [(proj_span h _ hz).2]
  have sw := congrArg MatOp.dag inversion
  rw [MatOp.dag_mul, dag, dag, dag_soppositeOp] at sw
  rw [sw, (row _).mul_ap, op, MatOp.ap_smul]

theorem waveTT : WaveTTAPI where
  jointProj_fixed := proj_bridge
  sreflectWave_lightCoeff s _ h := reflection s h
  sreflectWave_inversion := parity

theorem casimir :
    (jointDegree fun _ m k => (((k : ℂ)+1)^2 - ((m : ℂ)+1)^2) / 4) =
    halfSpin := by
  calc
    _ = (4:ℂ)⁻¹ • (rightLap - leftDegree fun _ k => eigen k) := by
      rw [rightLap, ← Jleft, ← Jright, Jsub, Jsmul]
      apply Jcongr
      intros; unfold eigen; ring
    _ = _ := by rw [left_lap, sub_sub_cancel, inv_smul_smul₀ (by norm_num)]

/-! ## Weighted ℓ² bounds -/

theorem contraction (f : Sense → ℕ → ℕ → ℂ)
    (h : ∀ s m k, degreeOK m k → ‖f s m k‖ ≤ 1) :
    MBd 1 1 (jointDegree f) 1 := by
  let g s m k : ℂ := Real.sqrt (1 - ‖f s m k‖^2)
  have e : (jointDegree f)† ⊚ jointDegree f + (jointDegree g)† ⊚ jointDegree g = 1 := by
    rw [Jdag, Jdag, Jmul, Jmul, Jadd, ← Jone]
    apply Jcongr
    intro s m k hd
    have hr : 0 ≤ 1 - ‖f s m k‖^2 := by nlinarith [h s m k hd, norm_nonneg (f s m k)]
    rw [Complex.conj_mul', show conj (g s m k) = g s m k from Complex.conj_ofReal _, ← sq]
    dsimp [g]
    rw [← Complex.ofReal_pow (Real.sqrt _), Real.sq_sqrt hr]
    push_cast; ring
  apply MBd.of_test
  intro x hx xb
  rw [(hx.fits _).ball_iff_wpair, wpair_one] at xb
  rw [(((colJ f).ap hx).fits _).ball_iff_wpair, wpair_one]
  refine ⟨xb.1, le_trans ?_ xb.2⟩
  calc
    _ ≤ (pair (jointDegree f x) (jointDegree f x) + pair (jointDegree g x) (jointDegree g x)).re := by
      rw [Complex.add_re, le_add_iff_nonneg_right, (((colJ g).ap hx).fits _).pair_self]
      simp [-Complex.ofReal_pow, sq_nonneg]
    _ = _ := by
      rw [MatOp.pair_finSupp hx, MatOp.pair_finSupp hx, ← pair_add_right,
        ← MatOp.mul_ap_finSupp hx, ← MatOp.mul_ap_finSupp hx, ← MatOp.add_ap, e, MatOp.one_ap]

variable {w v : Wt (V)} {A : ℝ}

theorem mbdJ (f : Sense → ℕ → ℕ → ℂ) (hA : 0 ≤ A)
    (h : ∀ (q p : V) k, q.2.1 = p.2.1 → deg q.1 = deg p.1 → degreeOK (deg p.1) k →
      v q * ‖f p.2.1 (deg p.1) k‖ ≤ A * w p) :
    MBd w v (jointDegree f) A := by
  have hn (m) : (options m).Nonempty :=
    ⟨m, mem_options.mpr ⟨by omega, by omega, rfl⟩⟩
  choose j hj hmax using fun s m =>
    Finset.exists_max_image _ (fun k => ‖f s m k‖) (hn m)
  let c s m := if f s m (j s m) = 0 then 1 else ‖f s m (j s m)‖
  have pc (s m) : 0 < c s m := by
    dsimp [c]; split
    · exact zero_lt_one
    · exact norm_pos_iff.mpr ‹_›
  let g s m k := f s m k / c s m
  have e : jointDegree f = jointDegree g ⊚ diag (fun s m => c s m) := by
    rw [← Jright, Jmul]
    exact Jcongr fun s m _ _ =>
      (div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (pc s m).ne')).symm
  have hc := contraction g (by
    intro s m k hd
    rw [norm_div (f s m k) (c s m),
      Complex.norm_real, Real.norm_of_nonneg (pc _ _).le, div_le_one (pc _ _)]
    refine (hmax _ _ _ (mem_options.mpr hd)).trans ?_
    by_cases hz : f s m (j s m) = 0 <;> simp [c, hz])
  let u : Wt (V) := ⟨fun p => w p / c p.2.1 (deg p.1), fun p => div_pos (w.pos p) (pc _ _)⟩
  rw [e, ← show 1 * A * 1 = A by ring]
  refine MBd.mul (z := u) (hc.change hA ?_) (MBd.diag zero_le_one ?_)
  · intro q p hqp
    obtain ⟨hs, hm, k, hk, hg⟩ := Jsupport _ hqp
    have hp : f p.2.1 (deg p.1) k ≠ 0 := by
      intro e'; exact hg (by dsimp [g]; rw [e', zero_div])
    have hjp := (norm_pos_iff.mpr hp).trans_le (hmax _ _ _ (mem_options.mpr hk))
    change _ / 1 ≤ _ * (w p / c p.2.1 (deg p.1) / 1)
    rw [div_one, div_one, ← mul_div_assoc, le_div_iff₀ (pc _ _)]
    unfold c
    rw [ite_eq_right (norm_pos_iff.mp hjp)]
    exact h q p _ hs hm (mem_options.mp (hj _ _))
  · intro p
    rw [Complex.norm_real, Real.norm_of_nonneg (pc _ _).le, one_mul]
    exact (div_mul_cancel₀ _ (pc _ _).ne').le

theorem mbdR (r) (hA : 0 ≤ A)
    (h : ∀ (q p : V), q.2.1 = p.2.1 → degreeOK (deg p.1) (deg q.1) → v q ≤ A * w p) :
    MBd w v (sreflectWave r) A := by
  have hb : MBd 1 1 (sreflectWave r) 1 := by rw [sreflectWave_eq]; exact viaWave_swing.mbd _
  rw [← one_mul A]
  refine hb.change hA fun q p hqp => ?_
  change _ / 1 ≤ _ * (_ / 1)
  rw [div_one, div_one]
  exact h _ _ (support _ hqp).1 (support _ hqp).2

/-! ## Involutions -/

omit [TT.Theory] in
theorem realR (r) : sbarMat (sreflectWave r) = sreflectWave r := by
  rw [sreflectWave_eq]
  exact viaWave_swing.sbar _

theorem realJ (f) :
    sbarMat (jointDegree f) = jointDegree fun s m k => conj (f s m k) := by
  apply injR
  conv_lhs => lhs; rw [← realR]
  rw [← sbarMat_mul (.of_colFin (colJ f))]
  ext q p
  rw [RJ, sbarMat, Signed.bars_get, RJ]
  conv_rhs => rw [← realR, sbarMat, Signed.bars_get]
  rw [map_mul, mul_left_comm]
  simp only [sbarSigned, deg_sbarIdx]

omit [BaseAPI] [ReflectionAPI] [TT.Theory] in
def flip : (V) ≃ (V) := (show Function.Involutive (fun p : V => (p.1, Swap.rev p.2)) from
    fun p => by simp).toPerm

omit [ReflectionAPI] [TT.Theory] in
theorem flip_light (s) {f : S3 → CM 3} (hf : Continuous f) (q) :
    lightCoeff (-s) f (flip q) = lightCoeff s f q := by
  have hi t := MeasureTheory.memLp_one_iff_integrable.mp (memLp_area3 (cl hf t))
  have hs : Function.Involutive (fun t : Sense => -t) := Sense.neg_neg
  change lightCoeff (-s) f (q.1, -q.2.1, q.2.2) = _
  rw [lightCoeff_apply, lightCoeff_apply, scoeff_apply (hi _), scoeff_apply (hi _)]
  simp only [lightIn_apply, hs.injective.eq_iff]

theorem flipR (r q p) :
    (sreflectWave r).get (flip q) (flip p) = (sreflectWave r).get q p := by
  obtain ⟨f, hf, ef⟩ := column p
  have ef' : lightCoeff (-p.2.1) f = unit (flip p) := by
    ext i; obtain ⟨i, rfl⟩ := flip.surjective i
    rw [flip_light _ hf.continuous, ef]
    simp only [unit_apply, EmbeddingLike.apply_eq_iff_eq]
  have wall := flip_light p.2.1 (TT.Theory.continuous_mirror hf.continuous) q
  rw [← reflection _ hf.continuous, ← reflection _ hf.continuous, ef, ef',
    MatOp.ap_unit, MatOp.ap_unit, MatOp.col_apply, MatOp.col_apply] at wall
  cases r
  · exact wall
  · rw [inversion, soppositeOp, MatOp.diag_mul_get, MatOp.diag_mul_get, wall]; rfl

theorem flipJ (f q p) :
    (jointDegree f).get (flip q) (flip p) =
      (jointDegree fun s => f (-s)).get q p := by
  have e (g i j) : (jointDegree g).get i j =
      ∑' k, (R).get i k * (g k.2.1 (deg j.1) (deg k.1) * (R).get k j) := by
    rw [← MatOp.one_mul (jointDegree _), ← square .wall, (row _).mul_assoc, MatOp.mul_get,
      ← ((row _).hasSum _ _).tsum_eq]
    simp only [MatOp.col_apply, RJ]
  rw [e, e, ← flip.tsum_eq]
  apply tsum_congr; intro k
  rw [flipR, flipR]
  rfl

/-! ## Lift to the cylinder -/

theorem casimir_api : CasimirAPI where
  joint_casimir := casimir
  cjoint_casimir := by
    intro _
    have c (i) : (MatOp.mmul (fun _ : CIdx => waveCross i)) = fiberOp (fun _ => crossOp i) := by
      apply MatOp.ext
      rintro ⟨⟨k, q⟩, j⟩ ⟨⟨l, p⟩, a⟩
      simp only [fiberOp_get, crossOp, MatOp.mmul_get, unit_apply, Prod.mk.injEq, ite_and]
      split <;> simp
    have p (i : Fin 3) :
        MatOp.mmul (fun _ => waveCross i) ⊚
          (frameOp i.succ - MatOp.mmul (fun _ => waveCross i)) =
        fiberOp (fun _ => crossOp i ⊚ (sframeOp i - crossOp i)) := by
      rw [c, frameOp_succ, ← map_sub,
        fiberOp_mul_fiberOp (T := fun _ => crossOp i) (fun _ => .of_rowFin (MatOp.RowFin.mmul _))]
      rfl
    simp_rw [p]
    rw [cjoint_def, casimir, ← map_sum]
    apply congrArg fiberOp
    ext1; rw [halfSpin, Finset.sum_apply]

theorem cJext {x y : CField WaveIx}
    (h : ∀ s l m k, degreeOK m k → cjointProj s l m k x = cjointProj s l m k y) : x = y := by
  apply fiber_ext
  intro l
  apply Jext
  intro s m k hd
  have e := congrArg (fiber l) (h s l m k hd)
  rw [cjointProj, cjoint_def, fiber_fiberOp (.of_rowFin (rowJ _)),
    fiber_fiberOp (.of_rowFin (rowJ _))] at e
  simpa [jointProj] using e

theorem barJ (f) :
    barMat (cjoint f) = cjoint (fun s l m k => conj (f s (-l) m k)) := by
  simp only [cjoint_def, barMat_fiberOp, realJ]

omit [TT.Theory] in
theorem barR (r) : barMat (reflectWave r) = reflectWave r := by
  simp only [reflectWave, barMat_fiberOp, realR]

theorem joint_api : JointAPI where
  continuous_jointDegree := contJ
  jointDegree_left := Jleft
  jointDegree_congr := Jcongr
  jointDegree_right := Jright
  jointDegree_zero := Jzero
  jointDegree_one := Jone
  jointDegree_add := Jadd
  jointDegree_sub := Jsub
  jointDegree_neg := Jneg
  jointDegree_smul := Jsmul
  jointDegree_sum := Jsum
  jointDegree_mul := Jmul
  dag_jointDegree := Jdag
  sbarMat_jointDegree := realJ
  rowFin_jointDegree := rowJ
  colFin_jointDegree := colJ
  jointDegree_support := Jsupport
  jointProj_ext := Jext
  mbd_jointDegree := mbdJ
  sreflectWave_sq := square
  dag_sreflectWave := dag
  sbarMat_sreflectWave := realR
  sreflectWave_cross := rev
  rowFin_sreflectWave := row
  colFin_sreflectWave := col
  sreflectWave_mul_jointDegree := swap
  sreflectWave_support := support
  mbd_sreflectWave := mbdR
  cjointProj_ext := cJext
  barMat_reflectWave := barR
  barMat_cjoint := barJ
  cjoint_congr h := by
    unfold cjoint
    exact congrArg fiberOp (funext fun _ => Jcongr fun _ _ _ => h _ _ _ _)
  cjoint_right f := by
    simp only [cjoint_def, Jright, diag, fiberOp_diag]
  cjoint_zero := by rw [cjoint_def, Jzero]; exact fiberOp.map_zero
  cjoint_one := by rw [cjoint_def, Jone, fiberOp_one]
  cjoint_add f g := by
    unfold cjoint; rw [← map_add]; exact congrArg fiberOp (funext fun _ => Jadd ..)
  cjoint_sub f g := by
    unfold cjoint; rw [← map_sub]; exact congrArg fiberOp (funext fun _ => Jsub ..)
  cjoint_neg f := by
    unfold cjoint; rw [← map_neg]; exact congrArg fiberOp (funext fun _ => Jneg ..)
  cjoint_smul z f := by
    unfold cjoint; rw [← map_smul]; exact congrArg fiberOp (funext fun _ => Jsmul ..)
  cjoint_sum a f := by
    unfold cjoint; rw [← map_sum]
    apply congrArg fiberOp; funext; rw [Finset.sum_apply, Jsum]
  cjoint_mul f g := by
    unfold cjoint
    rw [fiberOp_mul_fiberOp (fun _ => .of_rowFin (rowJ _))]
    simp only [Jmul]
  dag_cjoint f := by simp only [cjoint_def, dag_fiberOp, Jdag]
  rowFin_cjoint f := by rw [cjoint_def, rowFin_fiberOp]; exact fun _ => rowJ _
  colFin_cjoint f := by rw [cjoint_def, colFin_fiberOp]; exact fun _ => colJ _
  cjoint_support f := by
    rintro ⟨⟨l, q⟩, i⟩ ⟨⟨k, p⟩, j⟩ h
    rw [cjoint_def, fiberOp_get] at h
    by_cases e : l = k
    · subst k; rw [ite_eq_left rfl] at h
      exact ⟨rfl, Jsupport _ h⟩
    · exact (h (ite_eq_right e)).elim
  mbd_cjoint f hA h := by
    rw [cjoint_def, mbd_fiberOp_iff]
    exact fun l => mbdJ _ hA fun q p k =>
      h ((l, q.1), q.2) ((l, p.1), p.2) k rfl
  reflectWave_sq r := by
    rw [reflectWave, fiberOp_mul_fiberOp (fun _ => .of_rowFin (row _)), square, fiberOp_one]
  dag_reflectWave r := by rw [reflectWave, dag_fiberOp, dag]
  reflectWave_cross := by
    unfold reflectWave
    rw [fiberOp_mul_fiberOp (fun _ => .of_rowFin (row _)), rev, oppositeOp]
  rowFin_reflectWave r := rowFin_fiberOp.mpr fun _ => row _
  colFin_reflectWave r := colFin_fiberOp.mpr fun _ => col _
  reflectWave_mul_cjoint r f := by
    unfold reflectWave cjoint
    rw [fiberOp_mul_fiberOp (fun _ => .of_rowFin (row _)),
      fiberOp_mul_fiberOp (fun _ => .of_rowFin (rowJ _))]
    simp only [swap]
  reflectWave_support r _ _ h := by
    rw [reflectWave, fiberOp_get] at h
    split at h
    · exact ⟨‹_›, support _ h⟩
    · exact (h rfl).elim
  mbd_reflectWave r hA h := by
    rw [reflectWave, mbd_fiberOp_iff]
    exact fun l => mbdR _ hA fun q p =>
      h ((l, q.1), q.2) ((l, p.1), p.2) rfl
  cbarMat_reflectWave r := by
    ext q p
    simp only [cbarMat_get, barR]
    simp only [reflectWave, fiberOp_get]
    split
    · exact flipR _ (q.1.2, q.2) (p.1.2, p.2)
    · rfl
  cbarMat_cjoint f := by
    ext q p
    rw [cbarMat_get, barJ]
    simp only [cjoint_def, fiberOp_get]
    split
    · exact flipJ _ (q.1.2, q.2) (p.1.2, p.2)
    · rfl

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.RM.JSpectrum.waveTT SmoothBranching.ADS.RM.JSpectrum.joint_api SmoothBranching.ADS.RM.JSpectrum.casimir_api

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.JSpectrum
